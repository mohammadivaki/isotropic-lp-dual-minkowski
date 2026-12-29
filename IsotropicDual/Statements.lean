import IsotropicDual.SmoothTests
import IsotropicDual.LaplacianEquality

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

/-- The componentwise Laplacian of X in a fixed Euclidean orthonormal basis. -/
def lapX (K : ConvexBody (Euc n)) (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n))
    (x : Sph n) : Euc n :=
  ∑ i, lap K (position K (b i)) x • b i

theorem eq_3_1_vector (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n)) (x : Sph n) :
    lapX K b x + (n:ℝ) • X K x = support K x • barGrad (logRatio K) x := by
  have he (v : Euc n) : ∑ i, ⟪v,b i⟫_ℝ • b i = v := by
    refine Eq.trans ?_ (b.sum_repr v)
    exact Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply,real_inner_comm]
  unfold lapX
  conv_lhs => arg 2; arg 2; rw [← he (X K x)]
  conv_rhs => rw [← he (support K x • barGrad (logRatio K) x)]
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul,← add_smul,← eq_3_1 hn hK h0]
  rfl

theorem energy_metric (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) (x : Sph n) :
    energy K f f x =
      centroMetric K x (centroGrad K f x) (centroGrad K f x) * coneVolumeDensity K x := by
  rw [energy_eq hK h0,centroGrad_spec hK h0,← inner_mgradient,real_inner_comm]

/-- The local Brunn–Minkowski inequality (2.5) written in the metric g. -/
theorem eq_2_5 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    (n:ℝ) * (∫ x, f x ^ 2 * coneVolumeDensity K x ∂area n) ≤
      (∫ x, centroMetric K x (centroGrad K f x) (centroGrad K f x) * coneVolumeDensity K x ∂area n) +
      (n:ℝ) * (∫ x, f x * coneVolumeDensity K x ∂area n)^2 / coneVolumeTotal K := by
  simp_rw [← energy_metric hK h0,sq (f _)]
  exact sub_le_iff_le_add'.mp (local_bm hn hK h0 hf)

/-- The estimate immediately following (2.5), with the same operator as in (3.1). -/
theorem lap_bound (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (n:ℝ) * (∫ x, energy K f f x ∂area n) ≤
      ∫ x, lap K f x ^ 2 * coneVolumeDensity K x ∂area n := by
  rw [lap_eq_caLaplacian hn hK h0 hf]
  exact local_bm_laplacian hn hK h0 hf

/-- Lemma 3.2 in metric notation, with the density grouped as dV. -/
theorem lemma_3_2_metric (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hp : ∀ x, 0 < f x) :
    (∫ x, f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ -
         r K x ^ 2 * centroMetric K x (centroGrad K (Real.log ∘ f) x)
           (centroGrad K (Real.log ∘ f) x)) * coneVolumeDensity K x ∂area n) ≤
      (n:ℝ) * ‖∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n‖^2 / coneVolumeTotal K := by
  refine le_trans (le_of_eq ?_) (lemma_3_2 hn hK h0 hf hp)
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [energy_metric hK h0]
  ring

end IsotropicDual
