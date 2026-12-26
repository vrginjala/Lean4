CC      ?= cc
CFLAGS  ?= -std=c11 -O2 -g -Wall -Wextra -Wpedantic -Wconversion -Iinclude
LDLIBS  ?= -lpthread

.PHONY: all test tsan clean

all: build/test_mempool

build/test_mempool: src/mempool.c tests/test_mempool.c include/mempool.h
	@mkdir -p build
	$(CC) $(CFLAGS) src/mempool.c tests/test_mempool.c -o $@ $(LDLIBS)

test: build/test_mempool
	./build/test_mempool

# Thread sanitizer run of the same tests
tsan:
	@mkdir -p build
	$(CC) $(CFLAGS) -fsanitize=thread src/mempool.c tests/test_mempool.c -o build/test_tsan $(LDLIBS)
	./build/test_tsan

clean:
	rm -rf build
