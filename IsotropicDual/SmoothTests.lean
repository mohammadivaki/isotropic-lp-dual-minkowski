import IsotropicDual.Product
import IsotropicDual.Tests

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

variable {f : Sph n → ℝ}

private def integrand (K : ConvexBody (Euc n)) (f : Sph n → ℝ) (x : Sph n) :=
  f x * (lap K f x + (n:ℝ) * f x) * coneVolumeDensity K x

private theorem cont_weighted (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    Continuous (fun x ↦ lap K f x * coneVolumeDensity K x) := by
  have hc := centroGrad_c1 hK h0 hf
  exact (continuous_divergence ((density_c1 hK).smul_section hc)).congr fun x ↦
    (weighted_divergence hK h0 hc x).trans (mul_comm _ _)

private theorem test_integral (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    Integrable (integrand K f) (area n) ∧ (∫ x, integrand K f x ∂area n) = shifted K f f := by
  have hi : Integrable (fun x ↦ (n:ℝ) * (f x * f x * coneVolumeDensity K x)) (area n) :=
    integrable_of_continuous_toSphere (continuous_const.mul
      ((hf.continuous.mul hf.continuous).mul (density_c1 hK).continuous))
  have hj : Integrable (fun x ↦ lap K f x * f x * coneVolumeDensity K x) (area n) := by
    refine integrable_of_continuous_toSphere
      (((cont_weighted hK h0 hf).mul hf.continuous).congr fun x ↦ ?_)
    exact mul_right_comm _ _ _
  have he : integrand K f = fun x ↦
      (n:ℝ) * (f x * f x * coneVolumeDensity K x) + lap K f x * f x * coneVolumeDensity K x := by
    funext x
    unfold integrand
    ring
  rw [he,integral_add hi hj,integral_const_mul,
    weighted_ibp hK h0 (centroGrad_c1 hK h0 hf) (hf.of_le one_le_two),shifted,sub_eq_add_neg]
  exact ⟨hi.add hj,rfl⟩

private theorem integrated_sum (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (hp : ∀ x, 0 < f x) (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n)) :
    (∫ x, f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
         r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) ∂area n) =
      ∑ i, shifted K (f * position K (b i)) (f * position K (b i)) := by
  let A := fun x ↦ f x ^ 2 * ⟪Z K x,X K x⟫_ℝ * coneVolumeDensity K x
  let B := fun x ↦ (r K x ^ 2 * f x * lap K f x + f x * pairing K f (fun y ↦ r K y ^ 2) x) *
    coneVolumeDensity K x
  let C := fun x ↦ r K x ^ 2 * energy K f f x
  have ht := hf.of_le one_le_two
  have hr := (radius_c2 hK h0).continuous.pow 2
  have ha : Integrable A (area n) := integrable_of_continuous_toSphere
    (((hf.continuous.pow 2).mul ((Z_cont hK h0).inner (X_cont hK))).mul (density_c1 hK).continuous)
  have hc : Integrable C (area n) := integrable_of_continuous_toSphere
    (hr.mul (continuous_energy hK.isC2Plus ht ht))
  have hs (x : Sph n) :
      ∑ i, integrand K (f * position K (b i)) x = A x + B x := by
    unfold integrand A B Z
    rw [← Finset.sum_mul,eq_3_2 hn hK h0 hf,real_inner_smul_left,real_inner_smul_right]
    ring
  have hi (i : Fin (n+1)) := test_integral hK h0 (hf.mul (position_c2 hK (b i)))
  have hb : Integrable B (area n) := by
    have hu : Integrable (fun x ↦ ∑ i, integrand K (f * position K (b i)) x) (area n) :=
      integrable_finsetSum _ fun i _ ↦ (hi i).1
    refine (hu.sub ha).congr (.of_forall fun x ↦ ?_)
    change (∑ i, integrand K (f * position K (b i)) x) - A x = B x
    rw [hs,add_sub_cancel_left]
  have hw (x : Sph n) : f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
         r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) = A x - C x := by
    unfold A C Z
    rw [energy_log ht hp,real_inner_smul_left,real_inner_smul_right]
    ring
  have he : (∫ x, B x ∂area n) = -∫ x, C x ∂area n := eq_3_3 hK h0 hf
  simp_rw [hw]
  rw [integral_sub ha hc,sub_eq_add_neg,← he,← integral_add ha hb]
  simp_rw [← hs]
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).1)]
  exact Finset.sum_congr rfl fun i _ ↦ (hi i).2

/-- Lemma 3.2 for C² weights. We use (3.2), (3.3) and apply (2.5) to each fₖ. -/
theorem lemma_3_2 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hp : ∀ x, 0 < f x) :
    (∫ x, f x ^ 2 *
        (⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ * coneVolumeDensity K x -
         r K x ^ 2 * energy K (Real.log ∘ f) (Real.log ∘ f) x) ∂area n) ≤
      (n:ℝ) * ‖∫ x, (f x * coneVolumeDensity K x) • X K x ∂area n‖^2 / coneVolumeTotal K := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  rw [integrated_sum hn hK h0 hf hp b,← parseval b,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← integral_X_inner hK hf.continuous]
  exact local_bm hn hK h0 ((hf.mul (position_c2 hK (b i))).of_le one_le_two)

end IsotropicDual
