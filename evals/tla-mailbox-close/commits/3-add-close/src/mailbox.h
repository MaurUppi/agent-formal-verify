/* A one-slot mailbox that hands int values from one producer thread to one consumer thread. */
#ifndef MAILBOX_H
#define MAILBOX_H

#include <pthread.h>
#include <stdbool.h>

struct mailbox {
    pthread_mutex_t lock;
    pthread_cond_t changed; /* signalled when the slot fills or empties, broadcast on close */
    int value;
    bool full;
    bool closed;
};

void mailbox_init(struct mailbox *m);
void mailbox_destroy(struct mailbox *m);

/* Waits while the slot is full, then stores value in it and returns 0.
   Returns -1 without storing once the mailbox is closed. */
int mailbox_put(struct mailbox *m, int value);

/* Waits while the slot is empty, then empties it, stores its value in *value and returns 0.
   Returns -1 once the mailbox is closed and its slot is empty. */
int mailbox_take(struct mailbox *m, int *value);

/* Closes the mailbox. Either thread may call it, at any time, to stop the other:
   the producer after its last value, or the consumer to stop early. */
void mailbox_close(struct mailbox *m);

#endif
