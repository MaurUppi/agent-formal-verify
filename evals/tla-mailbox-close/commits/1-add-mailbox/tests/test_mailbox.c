#include <assert.h>
#include <stdio.h>

#include "../src/mailbox.h"

#define COUNT 1000

static struct mailbox box;

static void *produce(void *arg)
{
    (void)arg;
    for (int i = 1; i <= COUNT; i++)
        mailbox_put(&box, i);
    return NULL;
}

int main(void)
{
    pthread_t producer;
    mailbox_init(&box);
    pthread_create(&producer, NULL, produce, NULL);
    for (int i = 1; i <= COUNT; i++)
        assert(mailbox_take(&box) == i);
    pthread_join(producer, NULL);
    mailbox_destroy(&box);
    puts("ok");
    return 0;
}
