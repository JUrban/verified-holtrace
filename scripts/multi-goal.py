"""Independent JORDAN_SCHOENFLIES_S2 statement from Multivariate/cauchy.ml.

The indices reflect this library's declarations, which start with 1,
prod and num. No theorem, term or type slots from multi.50 are read.
"""
from functools import reduce
from goal import term_tokens
from pins import array


def arrow(*args):
    return reduce(lambda y, x: ["Fun", x, y], reversed(args))


def operator(k, *args):
    stamp = arrow(*(["bool"] * (k+1)))
    return arrow("ind", stamp, arrow(*args, "bool"))


def prod(a, b):
    return operator(1, a, b)


real = operator(13)
one = operator(3)
point = operator(16, real, operator(21, one))  # real^3
path = arrow(operator(16, real, one), point)
mapping = arrow(point, point)
region = arrow(point, "bool")
types = {"z": point, "r": real, "g": path, "h": path, "x": point, "y": point,
         **{name: mapping for name in ("f", "f'", "k", "k'")}}


def var(name):
    return ["Var", "v"+name, types[name]]


def call(f, *args):
    return reduce(lambda t, a: ["Comb", t, a], args, f)


def symbol(name, ty, *args):
    return call(["Var", "c"+name, ty], *args)


def pair(a, b, x, y):
    return symbol(",", arrow(a, b, prod(a, b)), x, y)


def bind(q, names, body):
    for name in reversed(names.split()):
        ty = types[name]
        body = symbol(q, arrow(arrow(ty, "bool"), "bool"), ["Abs", "v"+name, ty, body])
    return body


def conjunction(*args):
    return reduce(lambda b, a: symbol("/\\", arrow("bool", "bool", "bool"), a, b), reversed(args))


def implies(a, b):
    return symbol("==>", arrow("bool", "bool", "bool"), a, b)


def homeo(a, b, f, g):
    return symbol("homeomorphism", arrow(prod(region, region), prod(mapping, mapping), "bool"),
                  pair(region, region, a, b), pair(mapping, mapping, var(f), var(g)))


def extends(x, a, k, f):
    eq = call(["Equal", point], call(var(k), var(x)), call(var(f), var(x)))
    return bind("!", x, implies(symbol("IN", arrow(point, region, "bool"), var(x), a), eq))


sphere = symbol("sphere", arrow(prod(point, real), region), pair(point, real, var("z"), var("r")))
s, t = [symbol("path_image", arrow(path, region), var(x)) for x in ("g", "h")]
premise = conjunction(symbol("simple_path", arrow(path, "bool"), var("g")),
                      symbol("simple_path", arrow(path, "bool"), var("h")),
                      symbol("SUBSET", arrow(region, region, "bool"), s, sphere),
                      symbol("SUBSET", arrow(region, region, "bool"), t, sphere),
                      homeo(s, t, "f", "f'"))
conclusion = bind("?", "k k'", conjunction(homeo(sphere, sphere, "k", "k'"),
                                           extends("x", s, "k", "f"),
                                           extends("y", t, "k'", "f'")))
goal = bind("!", "g h f f' z r", implies(premise, conclusion))
print(array("uint16_t", "ht_multi", term_tokens(goal)))
