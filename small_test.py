"""Cross-check the binary-splitting enclosure against direct exact division of each original term."""
from pathlib import Path
import subprocess
import tempfile


def run_test():
    exe = Path(__file__).with_name('certificate').resolve()
    for p, m, d, n, extra in [(2000, 7, 240, 40, 200),
                              (5000, 40, 680, 300, 330),
                              (8000, 163, 1000, 312, 600),
                              (12000, 13, 1440, 700, 800)]:
        precision = p - 36
        with tempfile.TemporaryDirectory(dir=exe.parent) as tmp:
            out = Path(tmp) / 'prefix'
            subprocess.run([exe, str(p), str(m), str(d), str(n), str(extra),
                            str(precision), out], check=True, capture_output=True)
            data = out.read_bytes()
        assert int.from_bytes(data[:4], 'big') == len(data) - 4
        got = int.from_bytes(data[4:], 'big')
        # For j! > 2^(p+3), the full remainder after j is < 2/j!.
        j = 2
        f = 2
        scale = 1 << (p+3)
        partial = scale
        while f <= 1 << (p + 3):
            j += 1
            f *= j
            partial += scale // (f-1)
        shift = p+3-precision
        # Each division loses < 1 unit and the tail costs < 2 units.
        assert (partial >> shift) == got == ((partial + j + 1) >> shift)
        print(f'PASS p={p}, m={m}, checked {precision} bits using {j-1} original terms')


if __name__ == '__main__':
    run_test()
