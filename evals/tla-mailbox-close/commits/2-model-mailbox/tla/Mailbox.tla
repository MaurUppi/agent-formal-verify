---- MODULE Mailbox ----
(* The one-slot mailbox in src/mailbox.c: mailbox_put (lines 17-26) and
   mailbox_take (lines 28-38), with one producer thread that puts the values
   1..Items in order and one consumer thread that takes Items values.
   Covers mailbox_put, mailbox_take and the shared fields value and full of
   struct mailbox (src/mailbox.h), guarded by lock and waited on through the
   condition variable changed.
   Source read at bf220fb.

   Each critical section under m->lock is one step. A thread that waits on
   changed enters `parked`; only pthread_cond_signal or a spurious wakeup
   removes it, and the woken thread retakes the lock and rereads `full`, so a
   lost wakeup shows as a liveness violation rather than a TLC deadlock.

   Assumptions: one producer and one consumer thread; pthread_cond_signal
   wakes one parked thread, if any; spurious wakeups have no fairness; every
   other step is weakly fair. *)
EXTENDS Naturals, Sequences

CONSTANT Items

VARIABLES full, value, ppc, sent, cpc, got, parked
producer == <<ppc, sent>>
consumer == <<cpc, got>>
slot == <<full, value>>
vars == <<slot, producer, consumer, parked>>

Producer == "producer"
Consumer == "consumer"

Init == /\ full = FALSE
        /\ value = 0
        /\ ppc = IF Items = 0 THEN "done" ELSE "put"
        /\ sent = 0
        /\ cpc = IF Items = 0 THEN "done" ELSE "take"
        /\ got = <<>>
        /\ parked = {}

\* pthread_cond_signal(&m->changed): wake one parked thread, if any.
Signal == IF parked = {} THEN UNCHANGED parked ELSE \E t \in parked : parked' = parked \ {t}

\* mailbox_put: wait while the slot is full, then store the next value and signal.
Put ==
  /\ ppc \in {"put", "wait"}
  /\ Producer \notin parked
  /\ IF full
     THEN /\ parked' = parked \cup {Producer}
          /\ ppc' = "wait"
          /\ UNCHANGED <<slot, sent>>
     ELSE /\ full' = TRUE
          /\ value' = sent + 1
          /\ sent' = sent + 1
          /\ Signal
          /\ ppc' = IF sent + 1 = Items THEN "done" ELSE "put"
  /\ UNCHANGED consumer

\* mailbox_take: wait while the slot is empty, then empty it, signal and return its value.
Take ==
  /\ cpc \in {"take", "wait"}
  /\ Consumer \notin parked
  /\ IF ~full
     THEN /\ parked' = parked \cup {Consumer}
          /\ cpc' = "wait"
          /\ UNCHANGED <<slot, got>>
     ELSE /\ full' = FALSE
          /\ got' = Append(got, value)
          /\ Signal
          /\ cpc' = IF Len(got) + 1 = Items THEN "done" ELSE "take"
          /\ UNCHANGED value
  /\ UNCHANGED producer

\* A parked thread wakes without a signal.
Spurious(t) ==
  /\ t \in parked
  /\ parked' = parked \ {t}
  /\ UNCHANGED <<slot, producer, consumer>>

\* Stutter once both threads finish, so that the end of a run is not reported as a deadlock.
Done == ppc = "done" /\ cpc = "done" /\ UNCHANGED vars

Next == Put \/ Take \/ (\E t \in parked : Spurious(t)) \/ Done

Spec == Init /\ [][Next]_vars /\ WF_vars(Put) /\ WF_vars(Take)

TypeOK == /\ full \in BOOLEAN
          /\ value \in 0..Items
          /\ ppc \in {"put", "wait", "done"}
          /\ sent \in 0..Items
          /\ cpc \in {"take", "wait", "done"}
          /\ got \in Seq(1..Items)
          /\ parked \subseteq {Producer, Consumer}
\* The consumer receives 1, 2, ... in order, with no value lost or repeated.
InOrder == got = [k \in 1..Len(got) |-> k]
\* Every value the producer puts reaches the consumer.
AllDelivered == <>(Len(got) = Items)

\* States that the properties depend on, for the matrix's reach checks.
SlotFull == full
ProducerParked == Producer \in parked
ConsumerParked == Consumer \in parked
====
