"""A receive window for a reliable transport.

The window holds packets whose sequence numbers lie inside it until every
packet before them has arrived, then delivers their payloads in order.
"""


class ReceiveWindow:
    def __init__(self, size):
        if size < 1:
            raise ValueError("size must be at least 1")
        self.size = size
        self.base = 0  # the lowest sequence number not yet delivered
        self.slots = [None] * size

    def last(self):
        """The highest sequence number the window accepts."""
        return self.base + self.size

    def accepts(self, seq):
        """Whether packet seq lies inside the window."""
        return 0 <= seq - self.base and seq <= self.last()

    def slot(self, seq):
        """The slot that holds packet seq until it is delivered."""
        return seq % self.size

    def receive(self, seq, payload):
        """Store a packet that lies inside the window. Return whether it was stored."""
        if not self.accepts(seq):
            return False
        self.slots[self.slot(seq)] = (seq, payload)
        return True

    def deliver(self):
        """Remove and return, in order, the payloads from the base up to the first gap."""
        out = []
        while True:
            entry = self.slots[self.slot(self.base)]
            if entry is None or entry[0] != self.base:
                return out
            self.slots[self.slot(self.base)] = None
            out.append(entry[1])
            self.base += 1
