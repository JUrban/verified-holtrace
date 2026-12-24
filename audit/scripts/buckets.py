"""Force the launcher bucket width in a private benchmark build."""
from pathlib import Path
import sys


def specialize(root, width):
    if not 1 <= width <= 24:
        raise ValueError("the bucket width must be between 1 and 24")
    path = root / "src/unary_launch.c"
    source = path.read_text()
    default = "unsigned width=12;\n    while (width<24 && n>(16u<<width)) ++width;"
    if source.count(default) != 1:
        raise ValueError(f"{path}: missing or ambiguous width selection")
    path.write_text(source.replace(default, f"unsigned width={width};"))


if __name__ == "__main__":
    specialize(Path.cwd(), int(sys.argv[1]))
