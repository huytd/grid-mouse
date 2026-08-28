#import <Cocoa/Cocoa.h>
#import <Carbon/Carbon.h>
#import <ApplicationServices/ApplicationServices.h>
#import <math.h>
#import <ctype.h>
#import <string.h>
#import <stdlib.h>
#import <mach/mach_time.h>

// ── Config ────────────────────────────────────────────────────────────────────
#define DEFAULT_ROWS   40
#define STEP_PX        4.0
#define MIN_CELL_PX    10.0
#define MAX_CELL_PX    160.0
#define FONT_RATIO     0.38
#define BG_ALPHA       0.22
#define LABEL_ALPHA    0.88

// Link-hint mode
#define HINT_ALPHABET  "asdfghjklqwertyuiopzxcvbnm"
#define MAX_HINTS      2000
#define HINT_FONT_PX   13.0

// ── Mouse action ──────────────────────────────────────────────────────────────
typedef enum {
    ACTION_LEFT_CLICK,
    ACTION_RIGHT_CLICK,
    ACTION_DOUBLE_CLICK,
    ACTION_DRAG_START,
} MouseAction;

// ── Overlay mode ──────────────────────────────────────────────────────────────
typedef enum { MODE_GRID, MODE_LINKS, MODE_SCROLL } OverlayMode;
static OverlayMode gMode = MODE_GRID;

typedef enum {
    SCROLL_DIRECTION_NEGATIVE = -1,
    SCROLL_DIRECTION_NONE,
    SCROLL_DIRECTION_POSITIVE,
} ScrollDirection;

static const int32_t kScrollFrameDeltas[] = {3, 7, 12, 16, 12, 7, 3};
static const size_t kScrollFrameCount =
    sizeof(kScrollFrameDeltas) / sizeof(kScrollFrameDeltas[0]);
static const NSTimeInterval kScrollFrameInterval = 1.0 / 120.0;
static const NSTimeInterval kScrollEndDelay = 0.04;
static const int64_t kContinuousScrollEvent = 1;
static const uint32_t kScrollWheelCount = 2;

// A discovered clickable element in link-hint mode.
typedef struct {
    CGPoint center;     // CG (top-left origin) screen coords of click target
    NSRect  frame;      // overlay-view coords (bottom-left origin) for drawing
    char    label[4];   // hint chars, e.g. "fj"
} Hint;

// ── State ─────────────────────────────────────────────────────────────────────
static NSWindow *overlayWindow = nil;
static id        globalMonitor = nil;
static id        localMonitor  = nil;
static NSTimer  *resetTimer    = nil;

static double    gCellSize = 0;
static int       gCols     = 0;
static int       gRows     = 0;

// The single display we operate on, captured once at launch (see
// captureTargetScreen). Recomputing the screen per-call is what broke external
// monitors: grid sizing, window placement, the click target, and the CG flip
// could each resolve a different screen and disagree.
static NSRect    gScreenFrame   = {0};   // target screen, Cocoa global coords
static double    gPrimaryHeight = 0;     // screens[0] height, for Cocoa↔CG flip

static BOOL      gDragging  = NO;
static CGPoint   gDragStart = {0};
static BOOL      gScrollGestureActive = NO;
static uint64_t  gScrollGestureToken  = 0;

typedef enum { PHASE_COL, PHASE_ROW } InputPhase;
static InputPhase phase     = PHASE_COL;
static char       colBuf[4] = {0};
static int        colLen    = 0;
static char       rowBuf[5] = {0};
static int        rowLen    = 0;

// Link-hint state
static Hint      gHints[MAX_HINTS];
static int       gHintCount  = 0;
static int       gHintLabelLen = 0;       // uniform label length for this set
static char      gHintBuf[4] = {0};       // chars typed so far
static int       gHintBufLen = 0;
static pid_t     gTargetPID  = 0;         // app to scan, captured before we steal focus

static void dismissOverlay(void);
static void commitWithAction(MouseAction action);
static void resetInput(void);
static void handleKey(NSEvent *event);
static void performMouseAction(MouseAction action, CGPoint pt);
static void collectHints(void);
static BOOL axFrame(AXUIElementRef el, CGRect *out);

// ── Base-26 helpers ───────────────────────────────────────────────────────────
static int colLabelToIndex(const char *s, int len) {
    int v = 0;
    for (int i = 0; i < len; i++) {
        char c = (char)toupper((unsigned char)s[i]);
        if (c < 'A' || c > 'Z') return -1;
        v = v * 26 + (c - 'A' + 1);
    }
    return v - 1;
}

static void colIndexToLabel(int idx, char *out) {
    char tmp[8]; int n = 0, v = idx + 1;
    while (v > 0) { tmp[n++] = (char)('A' + (v - 1) % 26); v = (v - 1) / 26; }
    for (int i = 0; i < n; i++) out[i] = tmp[n - 1 - i];
    out[n] = '\0';
}

// ── Screen capture ──────────────────────────────────────────────────────────
// Find the NSScreen whose frame contains `cocoaPt` (Cocoa global coords), or nil.
static NSScreen *screenContaining(NSPoint cocoaPt) {
    for (NSScreen *s in [NSScreen screens])
        if (NSPointInRect(cocoaPt, s.frame)) return s;
    return nil;
}

// Resolve the display the active window lives on by asking the frontmost app for
// its focused window's frame (AX coords are CG/top-left) and taking the center.
// Returns nil if there's no frontmost app, no focused window, or its center
// doesn't land on any screen — callers then fall back to the mouse cursor.
static NSScreen *screenOfActiveWindow(void) {
    NSRunningApplication *front = [[NSWorkspace sharedWorkspace] frontmostApplication];
    if (!front) return nil;
    AXUIElementRef app = AXUIElementCreateApplication(front.processIdentifier);
    if (!app) return nil;

    NSScreen *target = nil;
    CFTypeRef focused = NULL;
    if (AXUIElementCopyAttributeValue(app, kAXFocusedWindowAttribute, &focused)
            == kAXErrorSuccess && focused) {
        CGRect f;
        if (axFrame((AXUIElementRef)focused, &f)) {
            // Window center in CG coords → Cocoa coords (flip y about primary).
            NSPoint center = NSMakePoint(f.origin.x + f.size.width  / 2.0,
                                         gPrimaryHeight -
                                             (f.origin.y + f.size.height / 2.0));
            target = screenContaining(center);
        }
        CFRelease(focused);
    }
    CFRelease(app);
    return target;
}

// Resolve the display we'll operate on ONCE and cache it. We prefer the screen
// holding the active window (where the user's attention is), falling back to the
// screen under the mouse cursor — that's what makes the overlay land on whichever
// monitor you're working on. gPrimaryHeight anchors the Cocoa(bottom-left)↔CG
// (top-left) flip and must always come from screens[0], the primary display.
static void captureTargetScreen(void) {
    gPrimaryHeight = [NSScreen screens][0].frame.size.height;

    NSScreen *target = screenOfActiveWindow();
    const char *source = "active-window";
    if (!target) {
        NSPoint mouse = [NSEvent mouseLocation];   // Cocoa global coords
        target = screenContaining(mouse);
        source = "mouse";
    }
    if (!target) { target = [NSScreen mainScreen]; source = "main"; }
    gScreenFrame = target.frame;
    NSLog(@"[grid_mouse] target screen (%s) origin=(%.0f,%.0f) size=%.0fx%.0f primaryH=%.0f",
          source, gScreenFrame.origin.x, gScreenFrame.origin.y,
          gScreenFrame.size.width, gScreenFrame.size.height, gPrimaryHeight);
}

// ── CG coordinate helpers ────────────────────────────────────────────────────
// Convert a Cocoa global point (bottom-left origin, y grows up) to a CG/Quartz
// global point (top-left origin, y grows down), used by all the mouse-event APIs.
static CGPoint cocoaToCG(double x, double yCocoa) {
    return CGPointMake(x, gPrimaryHeight - yCocoa);
}

static CGPoint cellCenter(int col, int row) {
    NSRect sf = gScreenFrame;
    double cx     = sf.origin.x + (col + 0.5) * gCellSize;
    double cyCocoa = sf.origin.y + sf.size.height - (row + 0.5) * gCellSize;
    return cocoaToCG(cx, cyCocoa);
}

// ── Link-hint label generation ─────────────────────────────────────────────────
// Generate `count` uniform-length labels from HINT_ALPHABET, vimium-style.
// Uniform length keeps prefix matching unambiguous (no label is a prefix of
// another), so typing the full label is a definite selection.
static int hintLabelLength(int count) {
    int base = (int)strlen(HINT_ALPHABET);
    int len = 1; long cap = base;
    while (cap < count) { cap *= base; len++; }
    return len;
}

static void hintLabelForIndex(int idx, int len, char *out) {
    int base = (int)strlen(HINT_ALPHABET);
    for (int i = len - 1; i >= 0; i--) {
        out[i] = HINT_ALPHABET[idx % base];
        idx /= base;
    }
    out[len] = '\0';
}

// ── Accessibility traversal ─────────────────────────────────────────────────────
static BOOL axIsClickable(AXUIElementRef el) {
    // An element is a hint target if it advertises the Press action, OR it's a
    // role users routinely click/type into even when Press isn't exposed.
    CFArrayRef actions = NULL;
    if (AXUIElementCopyActionNames(el, &actions) == kAXErrorSuccess && actions) {
        BOOL pressable = CFArrayContainsValue(
            actions, CFRangeMake(0, CFArrayGetCount(actions)), kAXPressAction);
        CFRelease(actions);
        if (pressable) return YES;
    }

    CFTypeRef roleRef = NULL;
    if (AXUIElementCopyAttributeValue(el, kAXRoleAttribute, &roleRef) != kAXErrorSuccess
        || !roleRef)
        return NO;

    // Not all AX role names are exported as linkable symbols, so compare by
    // their documented string values.
    static const CFStringRef clickableRoles[] = {
        CFSTR("AXButton"), CFSTR("AXLink"), CFSTR("AXMenuItem"),
        CFSTR("AXMenuButton"), CFSTR("AXCheckBox"), CFSTR("AXRadioButton"),
        CFSTR("AXPopUpButton"), CFSTR("AXTextField"), CFSTR("AXTextArea"),
        CFSTR("AXComboBox"), CFSTR("AXTabButton"), CFSTR("AXDisclosureTriangle"),
        CFSTR("AXIncrementor"), CFSTR("AXSlider"),
    };
    BOOL match = NO;
    for (size_t i = 0; i < sizeof(clickableRoles)/sizeof(clickableRoles[0]); i++) {
        if (CFEqual(roleRef, clickableRoles[i])) { match = YES; break; }
    }
    CFRelease(roleRef);
    return match;
}

static BOOL axFrame(AXUIElementRef el, CGRect *out) {
    CFTypeRef posRef = NULL, sizeRef = NULL;
    CGPoint pos; CGSize sz;
    BOOL ok = NO;
    if (AXUIElementCopyAttributeValue(el, kAXPositionAttribute, &posRef) == kAXErrorSuccess
        && posRef && AXValueGetValue(posRef, kAXValueCGPointType, &pos) &&
        AXUIElementCopyAttributeValue(el, kAXSizeAttribute, &sizeRef) == kAXErrorSuccess
        && sizeRef && AXValueGetValue(sizeRef, kAXValueCGSizeType, &sz)) {
        out->origin = pos; out->size = sz; ok = YES;
    }
    if (posRef)  CFRelease(posRef);
    if (sizeRef) CFRelease(sizeRef);
    return ok && sz.width >= 4 && sz.height >= 4;
}

// Recursively walk the AX tree, recording clickable elements that fall within
// `screen` (CG/top-left coords). Bounded by MAX_HINTS and a depth guard.
static void axWalk(AXUIElementRef el, CGRect screen, int depth) {
    if (!el || gHintCount >= MAX_HINTS || depth > 60) return;

    if (axIsClickable(el)) {
        CGRect f;
        if (axFrame(el, &f)) {
            CGPoint c = CGPointMake(f.origin.x + f.size.width / 2.0,
                                    f.origin.y + f.size.height / 2.0);
            if (CGRectContainsPoint(screen, c)) {
                Hint *h = &gHints[gHintCount++];
                h->center = c;
                h->frame  = f;  // store CG frame; converted to view coords at draw
                h->label[0] = '\0';
            }
        }
    }

    CFTypeRef childrenRef = NULL;
    if (AXUIElementCopyAttributeValue(el, kAXChildrenAttribute, &childrenRef)
            == kAXErrorSuccess && childrenRef) {
        CFArrayRef children = (CFArrayRef)childrenRef;
        CFIndex n = CFArrayGetCount(children);
        for (CFIndex i = 0; i < n && gHintCount < MAX_HINTS; i++) {
            axWalk((AXUIElementRef)CFArrayGetValueAtIndex(children, i), screen, depth + 1);
        }
        CFRelease(childrenRef);
    }
}

static void collectHints(void) {
    gHintCount = 0;
    if (!gTargetPID) return;

    NSRect sf = gScreenFrame;

    // Target-screen bounds in CG coords for the containment test. Using the
    // primary screen here is what made link-hint mode find zero elements on an
    // external display — everything fell outside the primary's rectangle.
    CGRect cgScreen = CGRectMake(sf.origin.x,
                                 gPrimaryHeight - (sf.origin.y + sf.size.height),
                                 sf.size.width, sf.size.height);

    AXUIElementRef app = AXUIElementCreateApplication(gTargetPID);
    if (!app) return;

    // Chromium/Electron apps (Chrome, Slack, VS Code, …) build their AX tree
    // lazily and only expose it to clients that opt in via this attribute.
    AXUIElementSetAttributeValue(app, CFSTR("AXManualAccessibility"), kCFBooleanTrue);

    // Prefer the focused window; fall back to all windows.
    CFTypeRef focused = NULL;
    if (AXUIElementCopyAttributeValue(app, kAXFocusedWindowAttribute, &focused)
            == kAXErrorSuccess && focused) {
        axWalk((AXUIElementRef)focused, cgScreen, 0);
        CFRelease(focused);
    } else {
        CFTypeRef windows = NULL;
        if (AXUIElementCopyAttributeValue(app, kAXWindowsAttribute, &windows)
                == kAXErrorSuccess && windows) {
            CFArrayRef arr = (CFArrayRef)windows;
            for (CFIndex i = 0; i < CFArrayGetCount(arr); i++)
                axWalk((AXUIElementRef)CFArrayGetValueAtIndex(arr, i), cgScreen, 0);
            CFRelease(windows);
        }
    }
    CFRelease(app);

    // Assign labels now that we know the count.
    gHintLabelLen = hintLabelLength(gHintCount > 0 ? gHintCount : 1);
    for (int i = 0; i < gHintCount; i++)
        hintLabelForIndex(i, gHintLabelLen, gHints[i].label);

    // Convert CG frames (global, top-left origin) to overlay-view coords. The
    // view fills the target screen, so coordinates are relative to that screen's
    // origin: subtract the screen's x, and flip y within the screen's height.
    for (int i = 0; i < gHintCount; i++) {
        CGRect f = gHints[i].frame;
        double cgScreenTop = gPrimaryHeight - (sf.origin.y + sf.size.height);
        gHints[i].frame = NSMakeRect(f.origin.x - sf.origin.x,
                                     sf.size.height - (f.origin.y - cgScreenTop) - f.size.height,
                                     f.size.width, f.size.height);
    }

    NSLog(@"[grid_mouse] collected %d hints (label len %d)", gHintCount, gHintLabelLen);
}

// ── Mouse posting ─────────────────────────────────────────────────────────────
// One persistent event source whose local-events suppression interval is zeroed.
// CGWarpMouseCursorPosition opens a ~0.25s window during which synthetic mouse
// events are silently dropped; that window is a property of the *source*, so the
// warp AND the clicks must both ride this same source for the clicks to land.
static CGEventSourceRef gEventSource(void) {
    static CGEventSourceRef src = NULL;
    if (!src) {
        src = CGEventSourceCreate(kCGEventSourceStateCombinedSessionState);
        if (src) CGEventSourceSetLocalEventsSuppressionInterval(src, 0.0);
    }
    return src;
}

static void warpTo(CGPoint pt) {
    CGWarpMouseCursorPosition(pt);
    CGAssociateMouseAndMouseCursorPosition(true);
}

static void postMouseEventClick(CGEventType cgType, CGPoint pt, CGMouseButton btn,
                                int64_t clickState) {
    CGEventRef e = CGEventCreateMouseEvent(gEventSource(), cgType, pt, btn);
    if (!e) return;

    // A timestamp of 0 (the default) is treated as stale and dropped on
    // Ventura+; stamp it with the current mach absolute time so it's accepted.
    CGEventSetTimestamp(e, mach_absolute_time());

    // clickState is how apps tell single from double click (2 = second click).
    CGEventSetIntegerValueField(e, kCGMouseEventClickState, clickState);

    CGEventPost(kCGHIDEventTap, e);
    CFRelease(e);
    NSLog(@"[grid_mouse] posted cgType=%d clickState=%lld at CG(%.1f,%.1f)",
          (int)cgType, clickState, pt.x, pt.y);
}

static void postMouseEvent(CGEventType cgType, CGPoint pt, CGMouseButton btn) {
    postMouseEventClick(cgType, pt, btn, 1);
}

static void postScrollEvent(int32_t deltaX, int32_t deltaY, CGScrollPhase phase) {
    CGEventRef e = CGEventCreateScrollWheelEvent(gEventSource(),
                                                 kCGScrollEventUnitPixel,
                                                 kScrollWheelCount,
                                                 deltaY, deltaX);
    if (!e) return;

    CGEventSetTimestamp(e, mach_absolute_time());
    CGEventSetIntegerValueField(e, kCGScrollWheelEventIsContinuous,
                                kContinuousScrollEvent);
    CGEventSetIntegerValueField(e, kCGScrollWheelEventScrollPhase, phase);
    CGEventRef current = CGEventCreate(NULL);
    if (current) {
        CGEventSetLocation(e, CGEventGetLocation(current));
        CFRelease(current);
    }
    CGEventPost(kCGHIDEventTap, e);
    CFRelease(e);
    NSLog(@"[grid_mouse] posted scroll dx=%d dy=%d", deltaX, deltaY);
}

static void performSmoothScroll(ScrollDirection directionX,
                                ScrollDirection directionY) {
    uint64_t gestureToken = ++gScrollGestureToken;

    for (size_t i = 0; i < kScrollFrameCount; i++) {
        int32_t delta = kScrollFrameDeltas[i];
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW,
                                     (int64_t)(i * kScrollFrameInterval * NSEC_PER_SEC)),
                       dispatch_get_main_queue(), ^{
            if (!overlayWindow) return;
            CGScrollPhase phase = gScrollGestureActive
                ? kCGScrollPhaseChanged
                : kCGScrollPhaseBegan;
            gScrollGestureActive = YES;
            postScrollEvent(directionX * delta, directionY * delta, phase);
        });
    }

    NSTimeInterval endTime = kScrollFrameCount * kScrollFrameInterval
                           + kScrollEndDelay;
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW,
                                 (int64_t)(endTime * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        if (!overlayWindow || gestureToken != gScrollGestureToken) return;
        postScrollEvent(0, 0, kCGScrollPhaseEnded);
        gScrollGestureActive = NO;
    });
}

// ── Action dispatch ───────────────────────────────────────────────────────────
// Hide the overlay and post the requested click at pt, then quit. Shared by
// grid mode and link-hint mode.
//
// 1. Hide the whole app (not just the window) so the previously-active app
//    regains *active* status. Merely ordering the window out leaves grid_mouse
//    frontmost, so the synthetic click only re-activates the target window and
//    the control swallows it (first-mouse semantics).
// 2. Wait for the compositor/app to restore focus.
// 3. Warp, post a move so the target tracks the cursor, then click.
static void performMouseAction(MouseAction action, CGPoint pt) {
    BOOL wasDragging = gDragging;
    gDragging = NO;
    resetInput();
    [overlayWindow orderOut:nil];
    [NSApp hide:nil];

    MouseAction capturedAction = action;
    CGPoint     capturedPt     = pt;

    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.12 * NSEC_PER_SEC)),
                   dispatch_get_main_queue(), ^{
        warpTo(capturedPt);
        // A move event makes the target app update hover/tracking state before
        // the button goes down — many controls ignore a down with no prior move.
        postMouseEvent(kCGEventMouseMoved, capturedPt, kCGMouseButtonLeft);

        if (capturedAction == ACTION_RIGHT_CLICK) {
            postMouseEvent(kCGEventRightMouseDown, capturedPt, kCGMouseButtonRight);
            postMouseEvent(kCGEventRightMouseUp,   capturedPt, kCGMouseButtonRight);
        } else if (capturedAction == ACTION_DOUBLE_CLICK) {
            // First click (clickState 1), then a second click marked clickState 2
            // so the target recognizes the pair as a double-click.
            postMouseEventClick(kCGEventLeftMouseDown, capturedPt, kCGMouseButtonLeft, 1);
            postMouseEventClick(kCGEventLeftMouseUp,   capturedPt, kCGMouseButtonLeft, 1);
            postMouseEventClick(kCGEventLeftMouseDown, capturedPt, kCGMouseButtonLeft, 2);
            postMouseEventClick(kCGEventLeftMouseUp,   capturedPt, kCGMouseButtonLeft, 2);
        } else if (wasDragging) {
            postMouseEvent(kCGEventLeftMouseDragged, capturedPt, kCGMouseButtonLeft);
            postMouseEvent(kCGEventLeftMouseUp,      capturedPt, kCGMouseButtonLeft);
        } else {
            postMouseEvent(kCGEventLeftMouseDown, capturedPt, kCGMouseButtonLeft);
            postMouseEvent(kCGEventLeftMouseUp,   capturedPt, kCGMouseButtonLeft);
        }

        dismissOverlay();
    });
}

static void commitWithAction(MouseAction action) {
    [resetTimer invalidate]; resetTimer = nil;
    if (colLen == 0 || rowLen == 0) { resetInput(); return; }

    int     col = colLabelToIndex(colBuf, colLen);
    int     row = atoi(rowBuf) - 1;
    CGPoint pt  = cellCenter(col, row);

    char lbl[8]; colIndexToLabel(col, lbl);
    NSLog(@"[grid_mouse] action=%d → %s%d  CG(%.1f,%.1f)", action, lbl, row+1, pt.x, pt.y);

    if (action == ACTION_DRAG_START) {
        warpTo(pt);
        postMouseEvent(kCGEventLeftMouseDown, pt, kCGMouseButtonLeft);
        gDragging  = YES;
        gDragStart = pt;
        resetInput();
        [overlayWindow.contentView setNeedsDisplay:YES];
        return;
    }

    performMouseAction(action, pt);
}

// ── Grid view ─────────────────────────────────────────────────────────────────
@interface GridView : NSView
@end

@implementation GridView

- (BOOL)acceptsFirstResponder { return YES; }

- (void)drawScroll:(NSRect)bounds {
    (void)bounds;
    NSString *hud = @"SCROLL  j↓  k↑  h←  l→  esc=quit";
    NSDictionary *attrs = @{
        NSFontAttributeName:            [NSFont monospacedSystemFontOfSize:14
                                                                   weight:NSFontWeightMedium],
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedWhite:1.0 alpha:0.85],
    };
    NSSize size = [hud sizeWithAttributes:attrs];
    NSRect background = NSMakeRect(8, 6, size.width + 14, size.height + 8);
    [[NSColor colorWithCalibratedRed:0.04 green:0.04 blue:0.14 alpha:0.85] setFill];
    [[NSBezierPath bezierPathWithRoundedRect:background xRadius:4 yRadius:4] fill];
    [hud drawAtPoint:NSMakePoint(15, 10) withAttributes:attrs];
}

- (void)drawLinks:(NSRect)bounds {
    [[NSColor colorWithCalibratedRed:0.0 green:0.0 blue:0.0 alpha:0.18] setFill];
    NSRectFill(bounds);

    NSFont *font = [NSFont monospacedSystemFontOfSize:HINT_FONT_PX weight:NSFontWeightBold];

    for (int i = 0; i < gHintCount; i++) {
        Hint *h = &gHints[i];
        int len = (int)strlen(h->label);

        // Filter: skip hints whose label doesn't start with what's typed.
        BOOL active = YES;
        for (int k = 0; k < gHintBufLen; k++) {
            if (k >= len || tolower((unsigned char)h->label[k]) != gHintBuf[k]) {
                active = NO; break;
            }
        }
        if (!active) continue;

        // Highlight the matched element's footprint.
        [[NSColor colorWithCalibratedRed:0.15 green:0.55 blue:1.0 alpha:0.18] setFill];
        NSRectFill(NSInsetRect(h->frame, 0.5, 0.5));
        [[NSColor colorWithCalibratedRed:0.3 green:0.7 blue:1.0 alpha:0.6] setStroke];
        NSBezierPath *b = [NSBezierPath bezierPathWithRect:NSInsetRect(h->frame, 0.5, 0.5)];
        b.lineWidth = 1.0;
        [b stroke];

        // Build the label as an attributed string: typed prefix dimmed, rest bright.
        NSMutableAttributedString *as = [[NSMutableAttributedString alloc] init];
        for (int k = 0; k < len; k++) {
            BOOL typed = (k < gHintBufLen);
            NSColor *col = typed
                ? [NSColor colorWithCalibratedWhite:0.55 alpha:1.0]
                : [NSColor colorWithCalibratedRed:0.10 green:0.10 blue:0.10 alpha:1.0];
            NSString *ch = [NSString stringWithFormat:@"%c", toupper((unsigned char)h->label[k])];
            [as appendAttributedString:[[NSAttributedString alloc]
                initWithString:ch attributes:@{ NSFontAttributeName: font,
                                                NSForegroundColorAttributeName: col }]];
        }

        NSSize sz   = [as size];
        double padX = 4, padY = 2;
        double bw   = sz.width + padX * 2;
        double bh   = sz.height + padY * 2;
        // Badge anchored to the element's top-left, nudged inside the screen.
        double bx = h->frame.origin.x;
        double by = NSMaxY(h->frame) - bh;
        if (bx + bw > NSMaxX(bounds)) bx = NSMaxX(bounds) - bw;
        if (bx < 0) bx = 0;
        if (by < 0) by = 0;
        if (by + bh > NSMaxY(bounds)) by = NSMaxY(bounds) - bh;
        NSRect badge = NSMakeRect(bx, by, bw, bh);

        [[NSColor colorWithCalibratedRed:1.0 green:0.93 blue:0.4 alpha:0.96] setFill];
        NSBezierPath *bg = [NSBezierPath bezierPathWithRoundedRect:badge xRadius:3 yRadius:3];
        [bg fill];
        [[NSColor colorWithCalibratedWhite:0.0 alpha:0.35] setStroke];
        bg.lineWidth = 0.5;
        [bg stroke];

        [as drawAtPoint:NSMakePoint(bx + padX, by + padY)];
    }

    // HUD
    NSString *hud = gHintCount == 0
        ? @"no clickable elements found  ·  esc=quit"
        : [NSString stringWithFormat:@"LINKS (%d)  type hint  ↵=click  ⇧↵=double  ⌃↵=right  space=drag  esc=quit",
                                     gHintCount];
    NSDictionary *hudAttrs = @{
        NSFontAttributeName:            [NSFont monospacedSystemFontOfSize:13 weight:NSFontWeightMedium],
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedWhite:1.0 alpha:0.85],
    };
    NSSize hsz = [hud sizeWithAttributes:hudAttrs];
    NSRect hbg = NSMakeRect(8, 6, hsz.width + 14, hsz.height + 8);
    [[NSColor colorWithCalibratedRed:0.04 green:0.04 blue:0.14 alpha:0.85] setFill];
    [[NSBezierPath bezierPathWithRoundedRect:hbg xRadius:4 yRadius:4] fill];
    [hud drawAtPoint:NSMakePoint(15, 10) withAttributes:hudAttrs];
}

- (void)drawRect:(NSRect)dirtyRect {
    (void)dirtyRect;
    NSRect bounds   = self.bounds;

    if (gMode == MODE_LINKS) { [self drawLinks:bounds]; return; }
    if (gMode == MODE_SCROLL) { [self drawScroll:bounds]; return; }

    double cs       = gCellSize;
    double fontSize = MAX(10.0, cs * FONT_RATIO);

    if (gDragging)
        [[NSColor colorWithCalibratedRed:0.10 green:0.04 blue:0.04 alpha:BG_ALPHA + 0.06] setFill];
    else
        [[NSColor colorWithCalibratedRed:0.04 green:0.04 blue:0.14 alpha:BG_ALPHA] setFill];
    NSRectFill(bounds);

    NSFont *font   = [NSFont monospacedSystemFontOfSize:fontSize weight:NSFontWeightMedium];
    NSFont *fontSm = [NSFont monospacedSystemFontOfSize:MAX(9.0, fontSize * 0.82) weight:NSFontWeightLight];

    NSDictionary *normalAttrs = @{
        NSFontAttributeName:            font,
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedWhite:1.0 alpha:LABEL_ALPHA],
    };
    NSDictionary *colMatchAttrs = @{
        NSFontAttributeName:            font,
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedRed:0.3 green:1.0 blue:0.5 alpha:1.0],
    };
    NSDictionary *fullMatchAttrs = @{
        NSFontAttributeName:            [NSFont monospacedSystemFontOfSize:fontSize weight:NSFontWeightBold],
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedRed:0.2 green:0.9 blue:1.0 alpha:1.0],
    };

    int pendingColIdx = (colLen > 0) ? colLabelToIndex(colBuf, colLen) : -1;
    int pendingRowIdx = (rowLen > 0) ? (atoi(rowBuf) - 1) : -1;

    char colLabel[8];
    for (int row = 0; row < gRows; row++) {
        for (int col = 0; col < gCols; col++) {
            double x = col * cs;
            double y = bounds.size.height - (row + 1) * cs;
            NSRect cell = NSMakeRect(x, y, cs, cs);

            BOOL colMatch  = (col == pendingColIdx);
            BOOL fullMatch = colMatch && (row == pendingRowIdx);

            if (fullMatch) {
                [[NSColor colorWithCalibratedRed:0.15 green:0.55 blue:1.0 alpha:0.38] setFill];
                NSRectFill(cell);
            } else if (colMatch) {
                [[NSColor colorWithCalibratedRed:0.08 green:0.25 blue:0.45 alpha:0.32] setFill];
                NSRectFill(cell);
            }

            [[NSColor colorWithCalibratedWhite:1.0 alpha:0.15] setStroke];
            NSBezierPath *b = [NSBezierPath bezierPathWithRect:NSInsetRect(cell, 0.5, 0.5)];
            b.lineWidth = 0.5;
            [b stroke];

            colIndexToLabel(col, colLabel);
            NSString *colStr = [NSString stringWithUTF8String:colLabel];
            NSString *rowStr = [NSString stringWithFormat:@"%d", row + 1];
            NSDictionary *attrs = fullMatch ? fullMatchAttrs : (colMatch ? colMatchAttrs : normalAttrs);

            if (cs >= 22.0) {
                NSSize cSz = [colStr sizeWithAttributes:attrs];
                NSDictionary *rowAttrs = @{
                    NSFontAttributeName:            fontSm,
                    NSForegroundColorAttributeName: attrs[NSForegroundColorAttributeName],
                };
                NSSize rSz    = [rowStr sizeWithAttributes:rowAttrs];
                double totalH = cSz.height + rSz.height - 2;
                [colStr drawAtPoint:NSMakePoint(x + (cs - cSz.width) / 2.0,
                                               y + (cs - totalH) / 2.0 + rSz.height - 2)
                     withAttributes:attrs];
                [rowStr drawAtPoint:NSMakePoint(x + (cs - rSz.width) / 2.0,
                                               y + (cs - totalH) / 2.0 - 1)
                     withAttributes:rowAttrs];
            } else {
                NSSize sz = [colStr sizeWithAttributes:attrs];
                [colStr drawAtPoint:NSMakePoint(x + (cs - sz.width) / 2.0,
                                               y + (cs - sz.height) / 2.0)
                     withAttributes:attrs];
            }
        }
    }

    // HUD
    double hudFs = MAX(11.0, cs * 0.40);
    NSString *hud;
    if (gDragging) {
        if (colLen > 0 && rowLen > 0)
            hud = [NSString stringWithFormat:@"🖱 DRAG → %s%s  (↵=drop  esc=cancel)", colBuf, rowBuf];
        else if (colLen > 0)
            hud = [NSString stringWithFormat:@"🖱 DRAG → %s_  (type destination, ↵=drop)", colBuf];
        else
            hud = @"🖱 DRAGGING — type destination cell, ↵ to drop, esc to cancel+release";
    } else {
        if (colLen > 0 && rowLen > 0)
            hud = [NSString stringWithFormat:@"→ %s%s  (↵=click  ⇧↵=double  ⌃↵=right  space=drag)", colBuf, rowBuf];
        else if (colLen > 0)
            hud = [NSString stringWithFormat:@"→ %s_", colBuf];
        else
            hud = @"[col][row]  ↵=click  ⇧↵=double  ⌃↵=right  space=drag  ±=resize  esc=quit";
    }

    NSDictionary *hudAttrs = @{
        NSFontAttributeName:            [NSFont monospacedSystemFontOfSize:hudFs weight:NSFontWeightMedium],
        NSForegroundColorAttributeName: gDragging
            ? [NSColor colorWithCalibratedRed:1.0 green:0.6 blue:0.2 alpha:0.95]
            : [NSColor colorWithCalibratedWhite:1.0 alpha:0.75],
    };
    [hud drawAtPoint:NSMakePoint(10, 7) withAttributes:hudAttrs];

    NSString *info = [NSString stringWithFormat:@"%d×%d  %.0fpx", gCols, gRows, gCellSize];
    NSDictionary *infoAttrs = @{
        NSFontAttributeName:            [NSFont monospacedSystemFontOfSize:MAX(9.0, hudFs * 0.75) weight:NSFontWeightLight],
        NSForegroundColorAttributeName: [NSColor colorWithCalibratedWhite:1.0 alpha:0.38],
    };
    NSSize infoSz = [info sizeWithAttributes:infoAttrs];
    [info drawAtPoint:NSMakePoint(bounds.size.width - infoSz.width - 8,
                                  bounds.size.height - infoSz.height - 5)
       withAttributes:infoAttrs];
}

@end

// ── Input handling ─────────────────────────────────────────────────────────────
static void resetInput(void) {
    [resetTimer invalidate]; resetTimer = nil;
    phase = PHASE_COL;
    memset(colBuf, 0, sizeof(colBuf)); colLen = 0;
    memset(rowBuf, 0, sizeof(rowBuf)); rowLen = 0;
}

static void resizeCells(double delta) {
    gCellSize = fmax(MIN_CELL_PX, fmin(MAX_CELL_PX, gCellSize + delta));
    gCols = MAX(1, (int)(gScreenFrame.size.width  / gCellSize));
    gRows = MAX(1, (int)(gScreenFrame.size.height / gCellSize));
    [overlayWindow.contentView setNeedsDisplay:YES];
}

static MouseAction resolveAction(BOOL ctrlDown, BOOL shiftDown) {
    if (ctrlDown)  return ACTION_RIGHT_CLICK;
    if (shiftDown) return ACTION_DOUBLE_CLICK;
    return ACTION_LEFT_CLICK;
}

// Returns the index of the hint whose label exactly equals gHintBuf, or -1.
static int hintExactMatch(void) {
    if (gHintBufLen != gHintLabelLen) return -1;
    for (int i = 0; i < gHintCount; i++) {
        BOOL eq = YES;
        for (int k = 0; k < gHintLabelLen; k++) {
            if (tolower((unsigned char)gHints[i].label[k]) != gHintBuf[k]) { eq = NO; break; }
        }
        if (eq) return i;
    }
    return -1;
}

// Count hints still matching the typed prefix; returns the single survivor's
// index via *only when exactly one remains.
static int hintPrefixSurvivors(int *only) {
    int n = 0; *only = -1;
    for (int i = 0; i < gHintCount; i++) {
        int len = (int)strlen(gHints[i].label);
        BOOL ok = (gHintBufLen <= len);
        for (int k = 0; ok && k < gHintBufLen; k++)
            if (tolower((unsigned char)gHints[i].label[k]) != gHintBuf[k]) ok = NO;
        if (ok) { n++; *only = i; }
    }
    return n;
}

static void handleScrollKey(unichar cBase) {
    switch (cBase) {
        case 'j':
            performSmoothScroll(SCROLL_DIRECTION_NONE, SCROLL_DIRECTION_NEGATIVE);
            break;
        case 'k':
            performSmoothScroll(SCROLL_DIRECTION_NONE, SCROLL_DIRECTION_POSITIVE);
            break;
        case 'h':
            performSmoothScroll(SCROLL_DIRECTION_NEGATIVE, SCROLL_DIRECTION_NONE);
            break;
        case 'l':
            performSmoothScroll(SCROLL_DIRECTION_POSITIVE, SCROLL_DIRECTION_NONE);
            break;
        default: break;
    }
}

static void handleLinksKey(unichar cBase, BOOL ctrlDown, BOOL shiftDown) {
    // Escape — back out of any typed prefix, else quit.
    if (cBase == 27) {
        if (gHintBufLen > 0) {
            gHintBufLen = 0; gHintBuf[0] = '\0';
            [overlayWindow.contentView setNeedsDisplay:YES];
        } else {
            dismissOverlay();
        }
        return;
    }

    // Backspace
    if (cBase == 127 || cBase == 8) {
        if (gHintBufLen > 0) {
            gHintBuf[--gHintBufLen] = '\0';
            [overlayWindow.contentView setNeedsDisplay:YES];
        }
        return;
    }

    // Enter / Space — act on the currently selected hint (exact or sole survivor).
    if (cBase == '\r' || cBase == '\n' || cBase == ' ') {
        int idx = hintExactMatch();
        if (idx < 0) { int only; if (hintPrefixSurvivors(&only) == 1) idx = only; }
        if (idx >= 0) {
            CGPoint pt = gHints[idx].center;
            if (cBase == ' ') {
                warpTo(pt);
                postMouseEvent(kCGEventLeftMouseDown, pt, kCGMouseButtonLeft);
                gDragging = YES; gDragStart = pt;
                // Switch to grid mode so the user can pick a drop target.
                gMode = MODE_GRID;
                gHintBufLen = 0; gHintBuf[0] = '\0';
                [overlayWindow.contentView setNeedsDisplay:YES];
            } else {
                performMouseAction(resolveAction(ctrlDown, shiftDown), pt);
            }
        }
        return;
    }

    // Hint letters
    if (isalpha(cBase) && gHintBufLen < gHintLabelLen) {
        gHintBuf[gHintBufLen++] = (char)tolower((unsigned char)cBase);
        gHintBuf[gHintBufLen]   = '\0';

        // Auto-fire as soon as the prefix uniquely identifies one hint.
        int only;
        if (hintPrefixSurvivors(&only) == 1) {
            performMouseAction(resolveAction(ctrlDown, shiftDown), gHints[only].center);
            return;
        }
        if (hintExactMatch() >= 0) {
            performMouseAction(resolveAction(ctrlDown, shiftDown), gHints[hintExactMatch()].center);
            return;
        }
        [overlayWindow.contentView setNeedsDisplay:YES];
    }
}

static void handleKey(NSEvent *event) {
    NSString *chars  = event.characters;
    NSString *charsI = event.charactersIgnoringModifiers;
    if (!chars.length && !charsI.length) return;

    unichar c     = chars.length  ? [chars  characterAtIndex:0] : 0;
    unichar cBase = charsI.length ? [charsI characterAtIndex:0] : c;

    NSEventModifierFlags mods = event.modifierFlags
        & (NSEventModifierFlagShift   | NSEventModifierFlagControl |
           NSEventModifierFlagOption  | NSEventModifierFlagCommand |
           NSEventModifierFlagCapsLock| NSEventModifierFlagFunction);
    BOOL ctrlDown  = (mods & NSEventModifierFlagControl) != 0;
    BOOL shiftDown = (mods & NSEventModifierFlagShift)   != 0;

    // Link-hint mode has its own key handling (unless mid-drag, where we've
    // switched to the grid to pick a drop target — fall through to grid keys).
    if (gMode == MODE_LINKS && !gDragging) {
        handleLinksKey(cBase, ctrlDown, shiftDown);
        return;
    }

    if (gMode == MODE_SCROLL) {
        if (cBase == 27) {
            dismissOverlay();
            return;
        }
        handleScrollKey(cBase);
        return;
    }

    if (cBase == '+' || cBase == '=') { resizeCells(+STEP_PX); return; }
    if (cBase == '-')                  { resizeCells(-STEP_PX); return; }

    // Escape
    if (cBase == 27) {
        if (gDragging) {
            CGEventRef cur = CGEventCreate(NULL);
            CGPoint curPt  = cur ? CGEventGetLocation(cur) : CGPointZero;
            if (cur) CFRelease(cur);
            postMouseEvent(kCGEventLeftMouseUp, curPt, kCGMouseButtonLeft);
            gDragging = NO;
        }
        dismissOverlay();
        return;
    }

    // Backspace
    if (cBase == 127 || c == 8) {
        if (phase == PHASE_ROW && rowLen > 0) {
            rowBuf[--rowLen] = 0;
            if (rowLen == 0) phase = PHASE_COL;
        } else if (colLen > 0) {
            phase = PHASE_COL;
            colBuf[--colLen] = 0;
        }
        [resetTimer invalidate]; resetTimer = nil;
        [overlayWindow.contentView setNeedsDisplay:YES];
        return;
    }

    // Enter
    if (cBase == '\r' || cBase == '\n') {
        if (colLen > 0 && rowLen > 0) {
            MouseAction action = ACTION_LEFT_CLICK;
            if (!gDragging) {
                if (ctrlDown)       action = ACTION_RIGHT_CLICK;
                else if (shiftDown) action = ACTION_DOUBLE_CLICK;
            }
            commitWithAction(action);
        }
        return;
    }

    // Space — initiate drag
    if (cBase == ' ') {
        if (colLen > 0 && rowLen > 0 && !gDragging)
            commitWithAction(ACTION_DRAG_START);
        return;
    }

    // Column phase: letters
    if (phase == PHASE_COL) {
        char upper = (char)toupper((unsigned char)cBase);
        if (upper >= 'A' && upper <= 'Z' && colLen < 3) {
            colBuf[colLen++] = upper;
            colBuf[colLen]   = 0;
            [overlayWindow.contentView setNeedsDisplay:YES];
            return;
        }
        if (cBase >= '0' && cBase <= '9' && colLen > 0) {
            phase = PHASE_ROW;
            // fall through
        } else { return; }
    }

    // Row phase: digits — wait for Enter/Space, no auto-commit
    if (phase == PHASE_ROW && cBase >= '0' && cBase <= '9' && rowLen < 4) {
        rowBuf[rowLen++] = (char)cBase;
        rowBuf[rowLen]   = 0;
        [overlayWindow.contentView setNeedsDisplay:YES];
        int rowNum = atoi(rowBuf);
        if (rowNum > gRows)
            rowBuf[--rowLen] = 0;
        return;
    }
}

// ── Overlay window ──────────────────────────────────────────────────────────
// macOS constrains ordinary windows so their frame stays within the primary
// screen's bounds (keeping a title bar reachable). For a full-screen borderless
// overlay on a monitor positioned above/left of the primary (non-zero, possibly
// negative global origin) that constraint clips us to a strip. Refuse it.
@interface OverlayWindow : NSWindow
@end
@implementation OverlayWindow
- (NSRect)constrainFrameRect:(NSRect)frameRect toScreen:(NSScreen *)screen {
    (void)screen;
    return frameRect;   // never clamp — we deliberately cover the whole display
}
- (BOOL)canBecomeKeyWindow  { return YES; }
- (BOOL)canBecomeMainWindow { return YES; }
@end

// ── Overlay lifecycle ─────────────────────────────────────────────────────────
static void setupOverlay(void) {
    // gScreenFrame was captured at launch (captureTargetScreen). Find the
    // matching NSScreen object so the window opens on the right display.
    NSRect    sf     = gScreenFrame;
    NSScreen *screen = [NSScreen mainScreen];
    for (NSScreen *s in [NSScreen screens]) {
        if (NSEqualRects(s.frame, sf)) { screen = s; break; }
    }

    // Always init grid dimensions — link-hint mode falls back to the grid to
    // pick a drag drop-target after space-grabbing a hint.
    if (gCellSize == 0)
        gCellSize = floor(sf.size.height / DEFAULT_ROWS);
    gCols = MAX(1, (int)(sf.size.width  / gCellSize));
    gRows = MAX(1, (int)(sf.size.height / gCellSize));
    NSLog(@"[grid_mouse] grid %dx%d  cellSize=%.0f", gCols, gRows, gCellSize);

    if (gMode == MODE_LINKS)
        collectHints();          // scan target app while it is still frontmost

    overlayWindow = [[OverlayWindow alloc]
        initWithContentRect: sf
        styleMask:           NSWindowStyleMaskBorderless
        backing:             NSBackingStoreBuffered
        defer:               NO
        screen:              screen];

    overlayWindow.backgroundColor    = [NSColor clearColor];
    overlayWindow.opaque             = NO;
    overlayWindow.hasShadow          = NO;
    overlayWindow.level              = NSScreenSaverWindowLevel;
    overlayWindow.ignoresMouseEvents = (gMode == MODE_SCROLL);
    overlayWindow.collectionBehavior = NSWindowCollectionBehaviorCanJoinAllSpaces
                                     | NSWindowCollectionBehaviorStationary
                                     | NSWindowCollectionBehaviorIgnoresCycle;

    // The content view's frame is window-LOCAL, so its origin must be (0,0) —
    // not the screen's global origin. Passing the global frame (with a non-zero
    // origin on a secondary display) pushed the view partly off-window, which is
    // why the overlay only covered a strip of an external monitor.
    GridView *view = [[GridView alloc] initWithFrame:NSMakeRect(0, 0, sf.size.width, sf.size.height)];
    overlayWindow.contentView = view;

    // Force the exact screen frame; OverlayWindow.constrainFrameRect keeps macOS
    // from clamping it back inside the primary display.
    [overlayWindow setFrame:sf display:YES];
    [overlayWindow makeKeyAndOrderFront:nil];
    NSLog(@"[grid_mouse] window actual frame=%@", NSStringFromRect(overlayWindow.frame));
    [NSApp activateIgnoringOtherApps:YES];
    [overlayWindow makeFirstResponder:view];

    // Chromium/Electron build their AX tree lazily after we opt in, so the
    // first scan can be incomplete. Re-scan shortly after launch (only while
    // the user hasn't started typing) to pick up the now-populated tree.
    if (gMode == MODE_LINKS) {
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.25 * NSEC_PER_SEC)),
                       dispatch_get_main_queue(), ^{
            if (gMode == MODE_LINKS && gHintBufLen == 0) {
                collectHints();
                [overlayWindow.contentView setNeedsDisplay:YES];
            }
        });
    }
}

static void dismissOverlay(void) {
    if (localMonitor)  { [NSEvent removeMonitor:localMonitor];  localMonitor  = nil; }
    if (globalMonitor) { [NSEvent removeMonitor:globalMonitor]; globalMonitor = nil; }
    [resetTimer invalidate]; resetTimer = nil;
    resetInput();
    [overlayWindow orderOut:nil];
    overlayWindow = nil;
    [NSApp terminate:nil];
}

// ── App delegate ──────────────────────────────────────────────────────────────
@interface AppDelegate : NSObject <NSApplicationDelegate>
@end

@implementation AppDelegate
- (void)applicationDidFinishLaunching:(NSNotification *)n {
    (void)n;
    captureTargetScreen();   // resolve the display under the cursor, once
    setupOverlay();

    void (^handler)(NSEvent *) = ^(NSEvent *event) {
        dispatch_async(dispatch_get_main_queue(), ^{ handleKey(event); });
    };

    localMonitor = [NSEvent addLocalMonitorForEventsMatchingMask:NSEventMaskKeyDown
        handler:^NSEvent *(NSEvent *event) { handler(event); return nil; }];

    BOOL trusted = AXIsProcessTrusted();
    NSLog(@"[grid_mouse] AXIsProcessTrusted=%d", (int)trusted);
    if (trusted)
        globalMonitor = [NSEvent addGlobalMonitorForEventsMatchingMask:NSEventMaskKeyDown
            handler:handler];
    else
        NSLog(@"[grid_mouse] Accessibility not granted — local monitor only. "
              @"Grant in System Settings → Privacy & Security → Accessibility.");
}
@end

// ── main ──────────────────────────────────────────────────────────────────────
int main(int argc, const char *argv[]) {
    @autoreleasepool {
        for (int i = 1; i < argc; i++) {
            if (strcmp(argv[i], "--links") == 0 || strcmp(argv[i], "-l") == 0)
                gMode = MODE_LINKS;
            else if (strcmp(argv[i], "--scroll") == 0)
                gMode = MODE_SCROLL;
        }

        // Capture the currently-frontmost app BEFORE we activate ourselves —
        // that's the app whose elements we scan in link-hint mode.
        if (gMode == MODE_LINKS) {
            NSRunningApplication *front = [[NSWorkspace sharedWorkspace] frontmostApplication];
            gTargetPID = front ? front.processIdentifier : 0;
            NSLog(@"[grid_mouse] --links target pid=%d (%@)",
                  gTargetPID, front.localizedName);
            // Opt into Chromium/Electron's lazy AX tree as early as possible so
            // it has time to build before we walk it in setupOverlay.
            if (gTargetPID) {
                AXUIElementRef tgt = AXUIElementCreateApplication(gTargetPID);
                if (tgt) {
                    AXUIElementSetAttributeValue(tgt, CFSTR("AXManualAccessibility"),
                                                 kCFBooleanTrue);
                    CFRelease(tgt);
                }
            }
        }

        NSApplication *app = [NSApplication sharedApplication];
        [app setActivationPolicy:NSApplicationActivationPolicyRegular];
        NSDictionary *opts = @{(__bridge id)kAXTrustedCheckOptionPrompt: @YES};
        AXIsProcessTrustedWithOptions((__bridge CFDictionaryRef)opts);
        AppDelegate *d = [[AppDelegate alloc] init];
        app.delegate = d;
        [app run];
    }
    return 0;
}
f
