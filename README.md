# Formalization of `doi:10.1016/j.na.2024.113493`

> **Version formalized** · The [journal article](https://doi.org/10.1016/j.na.2024.113493) (2024), pp. 1–6. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *On the uniqueness of solutions to the isotropic L<sub>p</sub> dual Minkowski problem* by Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *On the uniqueness of solutions to the isotropic L<sub>p</sub> dual Minkowski problem*
- **Authors** · Yingxiang Hu and Mohammad N. Ivaki
- **Source** · *Nonlinear Analysis* **241** (2024), 113493 · [DOI 10.1016/j.na.2024.113493](https://doi.org/10.1016/j.na.2024.113493)
- **Copyright** · © 2024 The Authors.
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses the convex geometry and analysis developed in [cone-volume-stability](https://github.com/mohammadivaki/cone-volume-stability/tree/e7c36e7320b202a7af70021c4215a3cd4e34b837) and its dependencies.
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

[**Theorem 1.1**](IsotropicDual/Sphere.lean) yields uniqueness of the unit sphere in both parameter ranges. The [proof](IsotropicDual/Uniqueness.lean) treats the first case directly and the second by polarity.

## Source Correspondence

[IsotropicDual.lean](IsotropicDual.lean) imports the project. The declarations belong to the namespace `IsotropicDual`.

<details>
<summary>Statements and proofs</summary>

- **§2.1** · We recall the [support function identities](IsotropicDual/Geometry.lean) and prove the [polar identity (2.1)](IsotropicDual/Polar.lean). If $c$ denotes the constant in (1.1), the right-hand side of the [Monge–Ampère equation](IsotropicDual/Equation.lean) is $1/c$. In Theorem 1.1, $c=1$.
- **§2.2** · We derive the [Gauss equation (2.2)](IsotropicDual/Gauss.lean) and prove that the [volume form is parallel](IsotropicDual/Parallel.lean). We compute the [conormal and the conjugate connection](IsotropicDual/Dual.lean). Taking the [trace of the difference of the connections](IsotropicDual/Trace.lean) yields [(2.4)](IsotropicDual/Connection.lean).
- **Inequality (2.5)** · We prove the [local Brunn–Minkowski inequality](IsotropicDual/LocalBM.lean) for $C^1$ functions, its [equality case](IsotropicDual/LocalBMEquality.lean) and the [Laplacian estimate](IsotropicDual/Laplacian.lean) following it. The [trace and divergence formulas](IsotropicDual/LaplacianEquality.lean) yield the same operator.
- **Theorem 3.1** · We apply (2.2) to $\langle X,w\rangle$ and use (2.4) in the [principal frame](IsotropicDual/Frame.lean) to obtain [(3.1)](IsotropicDual/Connection.lean). [Integration](IsotropicDual/Integration.lean) yields the second identity.
- **Lemma 3.2** · With $f_k=f\langle X,E_k\rangle$, we sum the product rule over $k$ and integrate by parts against $f|X|^2$. We then use [(3.2) and (3.3)](IsotropicDual/Product.lean) and [apply (2.5)](IsotropicDual/SmoothTests.lean) to each $f_k$.
- **Lemma 3.3** · We differentiate $\log\varphi(r)$ in the [principal frame](IsotropicDual/Radial.lean). For $\varphi\in C^1$, we use the [integrated product rule](IsotropicDual/Tests.lean) in Lemma 3.2. For the power weight in Theorem 1.1 we use the $C^2$ calculation above.
- **Theorem 1.1** · Taking $\alpha=q-n-1$ and $\varphi(r)=r^\alpha$, we obtain [(3.4)](IsotropicDual/Power.lean) since $\alpha(\alpha+1)\leq 0$. We compute the [first moment](IsotropicDual/Moment.lean) by integration by parts and conclude that the [variance](IsotropicDual/Variance.lean) of $r^\alpha\bar\nabla h$ vanishes. The resulting constant vector is tangent to the sphere everywhere. Hence it vanishes. The second case follows by [polarity](IsotropicDual/Polar.lean).

</details>

## Formalization Notes

### 1. Equality in (2.5), p. 4

Since (2.5) is invariant under adding constants to $f$, [equality holds](IsotropicDual/LocalBMEquality.lean#L156-L201) if and only if

$$
f(x)=c+\left\langle \frac{x}{h(x)},w\right\rangle
$$

for some $c\in\mathbb R$ and $w\in\mathbb R^{n+1}$ (with $c=0$ when $\int f\thinspace dV=0$). The proof of Theorem 1.1 uses only the inequality (2.5), not its equality case.

### 2. Theorem 3.1, p. 4

In the [proof of (3.1)](IsotropicDual/Frame.lean#L59-L78), omit only the last $\sum_i$, immediately before the inner product with $hw$.

### 3. Lemma 3.3, p. 5

In the [proof](IsotropicDual/Radial.lean#L211-L228), omit only the last $\sum_i$, immediately before $(r(\log\varphi)')^2$.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks that the project imports all its source modules, rejects incomplete proofs and project axioms, and permits only `propext`, `Classical.choice` and `Quot.sound`. It also checks that the proof of Theorem 1.1 uses the Gauss equation, (2.4), the principal frame calculation, (3.2)–(3.4), the first moment, the variance argument and polarity.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import IsotropicDual
open IsotropicDual

#check theorem_1_1
#check theorem_3_1

#print axioms theorem_1_1
#print axioms theorem_3_1
```

</details>
