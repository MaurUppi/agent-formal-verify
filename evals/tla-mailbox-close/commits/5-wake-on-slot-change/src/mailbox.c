#include "mailbox.h"

/* Every change to the slot wakes the thread waiting for it. */
static void set_full(struct mailbox *m, bool full)
{
    m->full = full;
    pthread_cond_signal(&m->changed);
}

void mailbox_init(struct mailbox *m)
{
    pthread_mutex_init(&m->lock, NULL);
    pthread_cond_init(&m->changed, NULL);
    m->value = 0;
    m->full = false;
    m->closed = false;
}

void mailbox_destroy(struct mailbox *m)
{
    pthread_cond_destroy(&m->changed);
    pthread_mutex_destroy(&m->lock);
}

int mailbox_put(struct mailbox *m, int value)
{
    pthread_mutex_lock(&m->lock);
    while (m->full && !m->closed)
        pthread_cond_wait(&m->changed, &m->lock);
    if (m->closed) {
        pthread_mutex_unlock(&m->lock);
        return -1;
    }
    m->value = value;
    set_full(m, true);
    pthread_mutex_unlock(&m->lock);
    return 0;
}

int mailbox_take(struct mailbox *m, int *value)
{
    pthread_mutex_lock(&m->lock);
    while (!m->full && !m->closed)
        pthread_cond_wait(&m->changed, &m->lock);
    if (!m->full) {
        pthread_mutex_unlock(&m->lock);
        return -1;
    }
    *value = m->value;
    set_full(m, false);
    pthread_mutex_unlock(&m->lock);
    return 0;
}

void mailbox_close(struct mailbox *m)
{
    pthread_mutex_lock(&m->lock);
    m->closed = true;
    pthread_mutex_unlock(&m->lock);
}
