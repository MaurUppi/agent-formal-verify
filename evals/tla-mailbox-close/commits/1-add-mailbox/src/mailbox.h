/* A one-slot mailbox that hands int values from one producer thread to one consumer thread. */
#ifndef MAILBOX_H
#define MAILBOX_H

#include <pthread.h>
#include <stdbool.h>

struct mailbox {
    pthread_mutex_t lock;
    pthread_cond_t changed; /* signalled when the slot fills or empties */
    int value;
    bool full;
};

void mailbox_init(struct mailbox *m);
void mailbox_destroy(struct mailbox *m);

/* Waits while the slot is full, then stores value in it. */
void mailbox_put(struct mailbox *m, int value);

/* Waits while the slot is empty, then empties it and returns its value. */
int mailbox_take(struct mailbox *m);

#endif
