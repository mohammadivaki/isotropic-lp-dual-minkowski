# Formalization of `doi:10.1016/j.na.2024.113493`

> **Version formalized** · The [journal article](https://doi.org/10.1016/j.na.2024.113493) (2024), pp. 1–6. All references to the paper follow this edition.

Lean 4 (`v4.37.0`) formalization of *On the uniqueness of solutions to the isotropic $L_p$ dual Minkowski problem* by Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Authors** · Yingxiang Hu and Mohammad N. Ivaki
- **Source** · *Nonlinear Analysis* **241** (2024), 113493. [DOI 10.1016/j.na.2024.113493](https://doi.org/10.1016/j.na.2024.113493)
- **Copyright** · © 2024 The Authors. The article is published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization uses the convex geometry and analysis developed in [cone-volume-stability](https://github.com/mohammadivaki/cone-volume-stability/tree/e7c36e7320b202a7af70021c4215a3cd4e34b837) and its dependencies.
- **Formalization license** · The project has no repository-wide license. Dependencies retain their own licenses.

## Architecture

[**Theorem 1.1**](IsotropicDual/Sphere.lean) gives uniqueness of the unit sphere in both parameter ranges. The [proof](IsotropicDual/Uniqueness.lean) treats the first case directly and the second by polarity.

## Source Correspondence

[IsotropicDual.lean](IsotropicDual.lean) imports the project. The declarations belong to the namespace `IsotropicDual`.

<details open>
<summary>Statements and proofs</summary>

- **§2.1.** We recall the [support function identities](IsotropicDual/Geometry.lean) and prove the [polar identity (2.1)](IsotropicDual/Polar.lean). If $c$ denotes the constant in (1.1), the right-hand side of the [Monge–Ampère equation](IsotropicDual/Equation.lean) is $1/c$. In Theorem 1.1, $c=1$.
- **§2.2.** We derive the [Gauss equation (2.2)](IsotropicDual/Gauss.lean) and prove that the [volume form is parallel](IsotropicDual/Parallel.lean). We compute the [conormal and the conjugate connection](IsotropicDual/Dual.lean). Taking the [trace of the difference of the connections](IsotropicDual/Trace.lean) gives [(2.4)](IsotropicDual/Connection.lean).
- **Inequality (2.5).** We prove the [local Brunn–Minkowski inequality](IsotropicDual/LocalBM.lean) for $C^1$ functions, its [equality case](IsotropicDual/LocalBMEquality.lean) and the [Laplacian estimate](IsotropicDual/Laplacian.lean) following it. The [trace and divergence formulas](IsotropicDual/LaplacianEquality.lean) give the same operator.
- **Theorem 3.1.** We apply (2.2) to $\langle X,w\rangle$ and use (2.4) in the [principal frame](IsotropicDual/Frame.lean) to obtain [(3.1)](IsotropicDual/Connection.lean). [Integration](IsotropicDual/Integration.lean) gives the second identity.
- **Lemma 3.2.** With $f_k=f\langle X,E_k\rangle$, we sum the product rule over $k$ and integrate by parts against $f|X|^2$. We then use [(3.2) and (3.3)](IsotropicDual/Product.lean) and [apply (2.5) to each $f_k$](IsotropicDual/SmoothTests.lean).
- **Lemma 3.3.** We differentiate $\log\varphi(r)$ in the [principal frame](IsotropicDual/Radial.lean). For $\varphi\in C^1$, we use the [integrated product rule](IsotropicDual/Tests.lean) in Lemma 3.2. For the power weight in Theorem 1.1 we use the $C^2$ calculation above.
- **Theorem 1.1.** Taking $\alpha=q-n-1$ and $\varphi(r)=r^\alpha$, we obtain [(3.4)](IsotropicDual/Power.lean) since $\alpha(\alpha+1)\le 0$. We compute the [first moment](IsotropicDual/Moment.lean) by integration by parts and conclude that the [variance](IsotropicDual/Variance.lean) of $r^\alpha\bar\nabla h$ vanishes. The resulting constant vector is tangent to the sphere everywhere and hence vanishes. The second case follows by [polarity](IsotropicDual/Polar.lean).

</details>

## Formalization Notes

The equality case of (2.5) on p. 4 requires an additive constant since every constant function gives equality. The correct condition is

$$
f(x)=c+\left\langle\frac{x}{h(x)},w\right\rangle.
$$

The formula in the paper holds when $f$ has zero mean with respect to $dV$. This does not affect Theorem 1.1 since Lemma 3.2 uses only the inequality.

In the proof of Lemma 3.3 on p. 5, the last $\sum_i$ is superfluous since the inner product already includes the sum over $i$. The [correct identity](IsotropicDual/Radial.lean#L211-L228) is

$$
r^2|\nabla\log f|_g^2
= \bigl(r(\log\varphi)'(r)\bigr)^2
  \langle\bar\nabla\log r,hX\rangle.
$$

The statement of Lemma 3.3 and the proof of Theorem 1.1 are unchanged.

## Build and Verification

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

[Verify.lean](Verify.lean) checks that the project imports all its source modules, rejects incomplete proofs and project axioms, and permits only `propext`, `Classical.choice` and `Quot.sound`. It also checks that the proof of Theorem 1.1 uses the Gauss equation, (2.4), the principal frame calculation, (3.2)–(3.4), the first moment, the variance argument and polarity. [Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the imported libraries.
