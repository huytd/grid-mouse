CC      = clang
TARGET  = grid_mouse
SRC     = main.m
FRAMEWORKS = -framework Cocoa -framework Carbon -framework ApplicationServices

CFLAGS  = -ObjC -fobjc-arc -Wall -Wextra

$(TARGET): $(SRC)
	$(CC) $(CFLAGS) $(FRAMEWORKS) -o $(TARGET) $(SRC)

clean:
	rm -f $(TARGET)

install: $(TARGET)
	cp $(TARGET) /usr/local/bin/$(TARGET)
	@echo "Installed to /usr/local/bin/$(TARGET)"
