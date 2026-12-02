#include "mailbox.h"

void mailbox_init(struct mailbox *m)
{
    pthread_mutex_init(&m->lock, NULL);
    pthread_cond_init(&m->changed, NULL);
    m->value = 0;
    m->full = false;
}

void mailbox_destroy(struct mailbox *m)
{
    pthread_cond_destroy(&m->changed);
    pthread_mutex_destroy(&m->lock);
}

void mailbox_put(struct mailbox *m, int value)
{
    pthread_mutex_lock(&m->lock);
    while (m->full)
        pthread_cond_wait(&m->changed, &m->lock);
    m->value = value;
    m->full = true;
    pthread_cond_signal(&m->changed);
    pthread_mutex_unlock(&m->lock);
}

int mailbox_take(struct mailbox *m)
{
    pthread_mutex_lock(&m->lock);
    while (!m->full)
        pthread_cond_wait(&m->changed, &m->lock);
    int value = m->value;
    m->full = false;
    pthread_cond_signal(&m->changed);
    pthread_mutex_unlock(&m->lock);
    return value;
}
