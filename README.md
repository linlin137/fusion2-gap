# Fusion2 for GAP

Fusion2 computes the simple objects and fusion rules of the group-theoretical fusion 2-category $\mathcal{C}(G,H,\pi,\psi):=\mathrm{Bimod}_{2\mathrm{Vec}_G^\pi}(\mathrm{Vect}_H^\psi)$. This software was developed for the results in our paper [arXiv:2611.40806](http://arxiv.org/abs/2611.40806). Please cite this paper if you use Fusion2.

The input consists of a finite group $G$, a subgroup $H\leq G$, a 4-cocycle $\pi\in Z^4(G,\mathbb{C}^{\times})$, and a 3-cochain $\psi\in C^3(H,\mathbb C^{\times})$ satisfying $d \psi=\pi|_ H$. The output includes double-coset representatives, stabilizers, cochain labels, and fusion multiplicities. Fusion2 also tests whether $\mathcal{C}(G,H,\pi,\psi)$ is monoidally equivalent to $2\mathrm{Vec}_{\mathcal{G}}^{\pi'}$ or $2\mathrm{Rep}(\mathcal{G})$ for a finite 2-group $\mathcal{G}$ and returns the 2-group data for each model it finds.

The implementation uses GAP's finite-group and integer-matrix operations and represents cochain phases by exact rationals modulo $\mathbb{Z}$. It requires no additional GAP packages. The examples and tests have been run on GAP 4.11.0.

## Quick start

After downloading the project, start GAP in the `fusion2-gap` project directory, which contains `init.g`. Load `init.g` with this command.

~~~gap
Read("init.g");
~~~

The following code computes the fusion rules of $\mathcal{C}(S_3,\langle(1,2)\rangle,\mathrm{triv},\mathrm{triv})$.

~~~gap
G := SymmetricGroup(3);;
H := Subgroup(G, [(1,2)]);;
c := Fusion2Category(G, H);;

Length(c.simples);  # 3
Fusion2PrintTable(c);
~~~

The three simple objects are the unit $I$, the free bimodule $X$ in the neutral component, and the free bimodule $D$ in the other double coset. Their products are $X^2=2X$, $XD=DX=2D$, and $D^2=X+D$.

Run the examples and tests from the project root.

~~~sh
gap -q examples/s3.g
gap -q examples/c2-cubed.g
gap -q -b -T tests/testall.g
gap -q -b -T tests/affine.g
gap -q -b -T tests/recognition.g
~~~

<details>
<summary>Running a legacy Windows GAP installation outside PATH</summary>

Run these commands in PowerShell from the project root. This example assumes GAP 4.11.0 is installed at `D:/GAP/gap-4.11.0`. Adjust both the Windows installation path and the Cygwin path passed to `-l` for your installation.

~~~powershell
$gapRoot = 'D:/GAP/gap-4.11.0'
$runtime = Join-Path $gapRoot 'bin/x86_64-pc-cygwin-default64-kv7'
$env:Path = $runtime + ';' + $env:Path
$env:TERM = 'xterm'
& "$gapRoot/gap.exe" -q -b -A -E -T -l /proc/cygdrive/d/GAP/gap-4.11.0 tests/testall.g
~~~

</details>

## Entering cocycles

### Exact phases

A GAP rational $r$ represents the phase $e^{2\pi i r}$. Use `0` for $1$, `1/2` for $-1$, and `1/3` for a primitive cube root of unity. The program reduces rational values modulo $1$.

A callback takes a single list of GAP group elements. The list has length four for $\pi$ and length three for $\psi$. Callbacks should return the same rational value each time they receive a given tuple. The implementation uses normalized cochains and assigns the value `0`, which represents phase $1$, to tuples containing the group identity.

Solving coboundary equations may require larger denominators. For example, a 1-cochain whose coboundary takes values in $\{0,1/2\}$ may need to take the value $1/4$. The solver works over $\mathbb Q/\mathbb Z$ and allows these denominators to grow. For finite groups, positive-degree cohomology classes with $\mathbb C^\times$ coefficients have representatives taking values in roots of unity.

### Argument order

Callbacks use chronological arrow order by default. The list `[g1, g2, ..., gn]` composes to `gn * ... * g2 * g1`, so merging the adjacent arrows `gi, gi+1` in the bar differential produces `gi+1 * gi`.

Wrap a callback written in the standard inhomogeneous bar order with `Fusion2Inhomogeneous(f)`. The wrapper reverses the list before calling `f`. The stabilizer 2-cochains in the output use chronological order.

### Twisted example

Take $G=C_2^3$ with coordinate characters $a,b,c$ and let $H=\ker a$. For $\pi=(-1)^{a^2bc}$, the exponent in standard inhomogeneous order is $a(g_1)a(g_2)b(g_3)c(g_4)$. The callback below returns half that exponent.

~~~gap
Read("init.g");
aGen := (1,2);; bGen := (3,4);; cGen := (5,6);;
G := Group([aGen, bGen, cGen]);;
H := Subgroup(G, [bGen, cGen]);;

PointBit := function(g, p)
    if p ^ g = p then
        return 0;
    fi;
    return 1;
end;;

piStd := gs -> PointBit(gs[1], 1) * PointBit(gs[2], 1)
              * PointBit(gs[3], 3) * PointBit(gs[4], 5) / 2;;
c := Fusion2Category(G, H, Fusion2Inhomogeneous(piStd));;
Length(c.simples);  # 12
Fusion2PrintTable(c);
~~~

Each of the two grades in $G/H$ has six simple objects. Each odd-grade simple object with stabilizer $H$ squares to the non-unit invertible object in the neutral grade. The four equivalence classes of invertible objects form a group isomorphic to $C_4$. See `examples/c2-cubed.g` for additional twists on $C_2^3$.

## Fusion API

| Command | Result |
| --- | --- |
| `Fusion2Category(G, H)` | Computes the simple objects in the untwisted case. |
| `Fusion2Category(G, H, pi)` | Uses the supplied 4-cocycle and solves $d\psi=\pi\vert_H$. |
| `Fusion2Category(G, H, pi, psi)` | Uses and validates the supplied cochains. Pass `fail` for `pi` to use the trivial 4-cocycle, or for `psi` to compute a trivialization. |
| `Fusion2Inhomogeneous(f)` | Converts a standard inhomogeneous callback to chronological arrow order. |
| `Fusion2Product(c, i, j)` | Returns the sparse product decomposition of simple objects `i` and `j`. Each summand has the form `rec(id := k, multiplicity := n)`. |
| `Fusion2Table(c)` | Computes the full multiplication table, indexed by simple-object IDs. Use `table[i][j]` to read a product. |
| `Fusion2PrintTable(c)` | Prints the simple objects and their products. |

The constructor checks $d\pi=0$ by default. For a previously verified cocycle, `Fusion2Category(G, H, pi : checkCocycle := false)` skips that global check while retaining the restriction check $d\psi=\pi|_H$. A nontrivial restriction class obstructs the required subgroup algebra and produces an error. Pass `psi` explicitly to select a particular trivialization.

Each entry in `c.simples` has the following fields.

| Field | Meaning |
| --- | --- |
| `id` | A simple-object ID used to query tensor products. |
| `grade` | The chosen representative $g$ of a double coset in $H\backslash G/H$. |
| `stabilizer` | The subgroup $L\leq H\cap gHg^{-1}$ encoding the stabilizer $\{(a,g^{-1}ag):a\in L\}$ in $H\times H$. |
| `pairs` | The ordered pairs of nonidentity elements in $L$. |
| `cochain` | Exact phases of the stabilizer 2-cochain $\alpha\in C^2(L,\mathbb{Q}/\mathbb{Z})$, indexed in the same order as `pairs`. |
| `classKey` | Coordinates of $[\alpha-\alpha_0]\in H^2(L,\mathbb Q/\mathbb Z)$, where $\alpha_0$ is the chosen base cochain for this grade and stabilizer. Nonempty keys appear as `H2=[...]` in the printed output. |

For example, the result `[rec(id := k, multiplicity := 2)]` of `Fusion2Product(c, i, j)` means $M_i\boxtimes_A M_j\simeq M_k\oplus M_k$, where $A=\mathrm{Vect}_H^\psi$. IDs and cochain representatives depend on the choices made during enumeration.

## Recognizing finite 2-group models

`Fusion2Recognize` tests for a $2\mathrm{Vec}_{\mathcal{G}}^{\pi'}$ model and a $2\mathrm{Rep}(\mathcal{G})$ model independently. Pass a category record from `Fusion2Category` or use `Fusion2Recognize(G, H, pi, psi)`. The two-argument form tests the untwisted case, and the three-argument form computes a trivialization of the supplied cocycle's restriction when one exists.

Using `c` from the twisted example above, the two tests return
`[ "no", "yes" ]`.

~~~gap
r := Fusion2Recognize(c);;
[r.vec.status, r.rep.status];
Fusion2PrintRecognition(r);
~~~

Each result has a `vec` and a `rep` branch. A branch has status `"yes"` or `"no"`. A negative result provides a `reason`. A positive result provides one model in `data`.

| Field | Meaning |
| --- | --- |
| `pi1` | The GAP group representing $\Pi_0(\mathcal{G})$, the group of isomorphism classes of objects of $\mathcal{G}$. |
| `pi2` | The GAP group representing $\Pi_1(\mathcal{G})$, the automorphism group of the tensor unit of $\mathcal{G}$. The implementation identifies this character group with an isomorphic GAP group using a choice of cyclic coordinates. |
| `action(q, chi)` | The left action of $q\in\Pi_0(\mathcal{G})$ on $\chi\in\Pi_1(\mathcal{G})$. |
| `postnikov(q, r, s)` | The normalized twisted 3-cocycle $\beta(q,r,s)\in\Pi_1(\mathcal{G})$, in standard inhomogeneous order. |
| `evaluate(chi, n)` | Evaluates a character $\chi$ at an element $n$ of the original abelian group and returns a $\mathbb Q/\mathbb Z$ phase. |
| `normalComplement` | The abelian normal complement of $H$ used for a `rep` model. |
| `ambientGauge` and `ambientModelCocycle` | When available, these chronological-order callbacks give a 3-cochain $\xi$ and a model 4-cocycle $\pi_{\rm model}$. In additive phase notation, they satisfy $d\xi=\pi-\pi_{\rm model}$ and $\xi\vert_H=\psi$. |
| `twistStatus` and `twist` | If `twistStatus` is `"inflated"`, `twist([q,r,s,t])` is a 4-cocycle on $\Pi_0(\mathcal{G})$ in standard inhomogeneous order. Pulling it back along $\mathcal G\to\Pi_0(\mathcal{G})$ gives $\pi'$. If `twistStatus` is `"notComputed"`, the graded model has been identified and its 2-group data are available, while the 4-cocycle representative remains to be computed. |

For the graded model $2\mathrm{Vec}_{\mathcal{G}}^{\pi'}$, the program applies the Douglas–Reutter criterion. For the representation model $2\mathrm{Rep}(\mathcal{G})$, the program uses the Décoppet–Yu criterion.

### Enumerating twists for fixed G and H

~~~gap
Read("init.g");
g := Group((1,2), (3,4));;
h := Subgroup(g, [(1,2)]);;
all := Fusion2RecognizeAll(g, h);;
List(all, a -> [a.coordinates, a.vec.status, a.rep.status]);
~~~

This function enumerates $H^4(BG,BH;\mathbb Q/\mathbb Z)$, which parametrizes pairs $(\pi,\psi)$ up to cochain gauge for the fixed group–subgroup pair. Each entry contains `pi`, `psi`, the Smith coordinates in `coordinates`, their moduli in `orders`, and the recognition branches `vec` and `rep`. The function uses representatives with $\psi=0$ and $\pi|_H=0$ in additive phase notation. Automorphisms of $G$ preserving $H$ can identify distinct entries in this list.

The example has four relative gauge classes. Two admit a graded model and three admit a representation model, with one class common to both. Enumeration uses normalized bar chains through degree five and dense integer matrices, so it is best suited to very small groups. For larger groups, use `Fusion2Recognize` to test a supplied twist.

~~~text
.
├── init.g                   # Project loader
├── lib/
│   ├── cohomology.g         # Q/Z cochain linear algebra
│   ├── fusion.g             # Simple objects and fusion products
│   ├── recognition.g        # Model recognition, witnesses, and printing
│   ├── recognition-vec.g    # Douglas–Reutter criterion and Postnikov data
│   └── recognition-linear.g # Relative cohomology and phase equations
├── examples/
│   ├── s3.g
│   └── c2-cubed.g
├── tests/
│   ├── testall.g
│   ├── affine.g             # Affine basepoint change regression
│   └── recognition.g       # Model recognition and enumeration regressions
└── README.md
~~~

## References

1. Christopher L. Douglas and David J. Reutter. *Fusion 2-categories and a state-sum invariant for 4-manifolds*. [arXiv:1812.11933](https://arxiv.org/abs/1812.11933), 2018.
2. Thibault D. Décoppet and Matthew Yu. *Fiber 2-Functors and Tambara–Yamagami Fusion 2-Categories*. **Communications in Mathematical Physics** 406, Article 64 (2025). [DOI](https://doi.org/10.1007/s00220-025-05249-x) · [arXiv:2306.08117v2](https://arxiv.org/abs/2306.08117v2).
3. Thibault D. Décoppet. *The Morita Theory of Fusion 2-Categories*. **Higher Structures** 7(1), 234–292 (2023). [DOI](https://doi.org/10.21136/HS.2023.07) · [arXiv:2208.08722](https://arxiv.org/abs/2208.08722).
4. `junkicide`. *fusionrules*. GAP implementation for group-theoretical fusion 1-categories. [GitHub repository](https://github.com/junkicide/fusionrules).
