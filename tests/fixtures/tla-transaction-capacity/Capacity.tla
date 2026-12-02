---- MODULE Capacity ----
EXTENDS Naturals, FiniteSets
CONSTANT Clients, Limit
VARIABLE rows, pc, seen
vars == <<rows, pc, seen>>

\* Model-only Read Committed schedule: both SELECT ... FOR UPDATE queries
\* return an empty capacity predicate, so neither locks an existing row.
\* Each insert has a distinct primary key and ON CONFLICT DO NOTHING.
\* The per-key condition does not recheck the shared capacity predicate.
Init == /\ rows = {}
        /\ pc = [c \in Clients |-> "read"]
        /\ seen = [c \in Clients |-> 0]

Read(c) == /\ pc[c] = "read"
           /\ rows = {}
           /\ seen' = [seen EXCEPT ![c] = Cardinality(rows)]
           /\ pc' = [pc EXCEPT ![c] = "commit"]
           /\ UNCHANGED rows

Commit(c) == /\ pc[c] = "commit"
             /\ rows' = IF seen[c] < Limit /\ c \notin rows
                        THEN rows \cup {c} ELSE rows
             /\ pc' = [pc EXCEPT ![c] = "done"]
             /\ UNCHANGED seen

\* This unjustified collapse hides the schedule above.
Atomic(c) == /\ pc[c] = "read"
             /\ rows' = IF Cardinality(rows) < Limit
                        THEN rows \cup {c} ELSE rows
             /\ pc' = [pc EXCEPT ![c] = "done"]
             /\ UNCHANGED seen

Next == (\E c \in Clients: Read(c) \/ Commit(c)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
TypeOK == /\ rows \subseteq Clients
          /\ pc \in [Clients -> {"read", "commit", "done"}]
          /\ seen \in [Clients -> Nat]
WithinCapacity == Cardinality(rows) <= Limit
Filled == Cardinality(rows) = Limit
====
