#include <assert.h>
#include <stdio.h>

#include "../src/mailbox.h"

#define COUNT 1000

static struct mailbox box;

static void *produce(void *arg)
{
    (void)arg;
    for (int i = 1; i <= COUNT; i++)
        assert(mailbox_put(&box, i) == 0);
    mailbox_close(&box);
    return NULL;
}

static void test_values_arrive_in_order_then_close(void)
{
    pthread_t producer;
    int value;
    mailbox_init(&box);
    pthread_create(&producer, NULL, produce, NULL);
    for (int i = 1; i <= COUNT; i++) {
        assert(mailbox_take(&box, &value) == 0);
        assert(value == i);
    }
    assert(mailbox_take(&box, &value) == -1);
    pthread_join(producer, NULL);
    mailbox_destroy(&box);
}

static void test_put_after_close_fails(void)
{
    mailbox_init(&box);
    mailbox_close(&box);
    assert(mailbox_put(&box, 1) == -1);
    mailbox_destroy(&box);
}

int main(void)
{
    test_values_arrive_in_order_then_close();
    test_put_after_close_fails();
    puts("ok");
    return 0;
}
