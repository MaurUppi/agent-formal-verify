CFLAGS = -Wall -Wextra -Werror -pthread

test: tests/test_mailbox
	./tests/test_mailbox

tests/test_mailbox: tests/test_mailbox.c src/mailbox.c src/mailbox.h
	$(CC) $(CFLAGS) -o $@ tests/test_mailbox.c src/mailbox.c

clean:
	rm -f tests/test_mailbox

.PHONY: test clean
