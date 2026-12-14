"""Exact finite regression for the Q10.9 carry rule; no external packages."""
from itertools import product


def reference_digit(q, integer):
    assert isinstance(integer, int) and q >= 2
    if integer == 0:
        return 1
    power = q
    while integer % power == 0:
        power *= q
    return (integer // (power // q)) % q


def direct_state(q, n, x, y):
    linear = x + n * y
    return linear % q, tuple(reference_digit(q, linear + c)
                             for c in range(n + 2))


def child_from_state(q, n, a, b, parent):
    assert 0 <= a < q and 0 <= b < q
    residue, digits = parent
    assert 0 <= residue < q and len(digits) == n + 2
    assert all(1 <= digit < q for digit in digits)
    output = []
    for c in range(n + 2):
        u = a + n * b + c
        h, r = divmod(u, q)
        assert 0 <= h <= n + 1 and 0 <= r < q and q * h + r == u
        output.append(r if r else digits[h])
    return (a + n * b) % q, tuple(output)


def compare(q, n, x, y, a, b):
    parent = direct_state(q, n, x, y)
    observed = child_from_state(q, n, a, b, parent)
    child_x, child_y = q * x + a, q * y + b
    expected = direct_state(q, n, child_x, child_y)
    assert observed == expected, (q, n, x, y, a, b, observed, expected)
    linear = child_x + n * child_y
    return any(linear + c == 0 for c in range(n + 2))


def small_exhaustive():
    carries = 0
    arrays = 0
    singular_arrays = 0
    for q in range(2, 8):
        for n in range(6):
            for x, y in product(range(-5, 6), repeat=2):
                parent = direct_state(q, n, x, y)
                for a, b in product(range(q), repeat=2):
                    child_x, child_y = q * x + a, q * y + b
                    assert child_from_state(q, n, a, b, parent) == direct_state(
                        q, n, child_x, child_y), (q, n, x, y, a, b)
                    carries += n + 2
                    arrays += 1
                    linear = child_x + n * child_y
                    singular_arrays += int(-(n + 1) <= linear <= 0)
    assert carries == 454_113
    assert arrays == 100_914
    assert singular_arrays == 3_354
    return arrays, carries, singular_arrays


def large_signed_and_singular():
    arrays = 0
    singular_at_tested_register = 0
    for q in (2, 3, 4, 6, 8, 9, 16, 1024):
        for n in (0, 1, 3, 8, 31):
            assert divmod((q - 1) + n * (q - 1) + (n + 1), q) == (n + 1, 0)
            for a, b in ((0, 0), (q - 1, q - 1), (0, q - 1), (q - 1, 0)):
                for c in range(n + 2):
                    h, r = divmod(a + n * b + c, q)
                    if r:
                        continue
                    for k in (1, 8, 20, 40):
                        power = q ** k
                        for w, y in product((0, power, -power), (power, -power)):
                            x = w - n * y - h
                            assert compare(q, n, x, y, a, b) or w != 0
                            child_argument = q * x + a + n * (q * y + b) + c
                            assert child_argument == q * w
                            child_code = direct_state(q, n, q * x + a, q * y + b)
                            assert child_code[1][c] == (q - 1 if w < 0 else 1)
                            singular_at_tested_register += int(w == 0)
                            arrays += 1
    assert arrays == 9_648 and singular_at_tested_register == 3_216
    return arrays, singular_at_tested_register


def recurrence_coset():
    tests = 0
    for q in (2, 3, 4, 6, 8):
        # Includes several simultaneous zero inputs and unrelated nonzeros.
        registers = [(x, y, n, c)
                     for x, y in product(range(-3, 4), repeat=2)
                     for n in range(1, 5) for c in range(n + 2)]
        values = [x + n * y + c for x, y, n, c in registers]
        assert values.count(0) > 1 and any(values)
        m = 1
        while any(z and z % (q ** m) == 0 for z in values):
            m += 1
        for u, v in product(range(-2, 3), repeat=2):
            for z, (_, _, n, _) in zip(values, registers):
                delta = q ** m * (1 + q * (u + n * v))
                assert (z + delta) % q == z % q
                assert reference_digit(q, z + delta) == reference_digit(q, z)
                tests += 1
    assert tests == 110_250
    return tests


def main():
    arrays, carries, small_singular = small_exhaustive()
    deep, deep_singular = large_signed_and_singular()
    recurrence = recurrence_coset()
    print(f"small: {arrays} arrays, {carries} carries, {small_singular} singular arrays")
    print(f"deep signed: {deep} arrays, {deep_singular} tested singular registers")
    print(f"simultaneous recurrence: {recurrence} exact register checks")


if __name__ == "__main__":
    main()
