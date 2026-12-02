import unittest

from window import ReceiveWindow


class ReceiveWindowTest(unittest.TestCase):
    def test_delivers_in_order(self):
        window = ReceiveWindow(4)
        for seq in range(3):
            self.assertTrue(window.receive(seq, f"p{seq}"))
        self.assertEqual(window.deliver(), ["p0", "p1", "p2"])

    def test_holds_packets_after_a_gap(self):
        window = ReceiveWindow(4)
        self.assertTrue(window.receive(1, "p1"))
        self.assertTrue(window.receive(2, "p2"))
        self.assertEqual(window.deliver(), [])
        self.assertTrue(window.receive(0, "p0"))
        self.assertEqual(window.deliver(), ["p0", "p1", "p2"])

    def test_rejects_packets_past_the_window(self):
        window = ReceiveWindow(4)
        self.assertFalse(window.receive(9, "p9"))

    def test_slides_as_it_delivers(self):
        window = ReceiveWindow(2)
        for seq in range(6):
            self.assertTrue(window.receive(seq, f"p{seq}"))
            self.assertEqual(window.deliver(), [f"p{seq}"])
        self.assertEqual(window.base, 6)


if __name__ == "__main__":
    unittest.main()
