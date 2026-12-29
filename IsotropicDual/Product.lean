import IsotropicDual.Integration
import IsotropicDual.Regularity
import IsotropicDual.Radial

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {p q : ℝ}

variable {f g : Sph n → ℝ}

theorem centroGrad_mul (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g) :
    centroGrad K (f*g) = f • centroGrad K g + g • centroGrad K f := by
  funext x
  change _ = f x • centroGrad K g x + g x • centroGrad K f x
  simp only [centroGrad,mgradient_mul (hf.mdifferentiable one_ne_zero)
    (hg.mdifferentiable one_ne_zero),map_add,map_smul,smul_add]
  rw [smul_comm _ (f x),smul_comm _ (g x)]

/-- The metric pairing of the two gradients in the product rule. -/
def pairing (K : ConvexBody (Euc n)) (f g : Sph n → ℝ) (x : Sph n) :=
  ⟪centroGrad K f x,mgradient (𝓡 n) g x⟫_ℝ

theorem pairing_comm (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f g : Sph n → ℝ) (x : Sph n) :
    pairing K f g x = pairing K g f x := by
  apply mul_right_cancel₀ (coneVolumeDensity_pos hK.isC2Plus h0 x).ne'
  rw [pairing,pairing,← energy_eq hK h0,← energy_eq hK h0,energy_comm hK.isC2Plus]

theorem lap_mul (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) (x : Sph n) :
    lap K (f*g) x = f x * lap K g x + g x * lap K f x + 2 * pairing K f g x := by
  have hf' := hf.of_le one_le_two
  have hg' := hg.of_le one_le_two
  have hu := centroGrad_c1 hK h0 hf
  have hv := centroGrad_c1 hK h0 hg
  have hc := pairing_comm hK h0 f g x
  unfold pairing at *
  unfold lap
  rw [centroGrad_mul hf' hg', divergence_add _ _ _ _
    ((hf'.smul_section hv).mdifferentiable one_ne_zero x)
    ((hg'.smul_section hu).mdifferentiable one_ne_zero x),
    divergence_smul_function _ _ _ _ (hf'.mdifferentiable one_ne_zero x)
      (hv.mdifferentiable one_ne_zero x),
    divergence_smul_function _ _ _ _ (hg'.mdifferentiable one_ne_zero x)
      (hu.mdifferentiable one_ne_zero x),← inner_mgradient,← inner_mgradient,
    real_inner_comm (centroGrad K g x) (mgradient (𝓡 n) f x),
    real_inner_comm (centroGrad K f x) (mgradient (𝓡 n) g x),← hc,Pi.add_apply,inner_add_right]
  have ha (u v : Sph n → ℝ) : (u • centroGrad K v) x = u x • centroGrad K v x := rfl
  rw [ha,ha,real_inner_smul_right,real_inner_smul_right]
  ring

theorem pairing_position (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) (w : Euc n) (x : Sph n) :
    pairing K f (position K w) x = ⟪support K x • barGrad f x,w⟫_ℝ := by
  rw [pairing_comm hK h0,pairing,position_grad hK h0]
  change ⟪support K x • mgradient (𝓡 n) (height w) x,_⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm,barGrad_inner]
  rfl

theorem pairing_radius_sq (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (f : Sph n → ℝ) (x : Sph n) :
    pairing K f (fun y ↦ r K y ^ 2) x = 2 * ⟪support K x • barGrad f x,X K x⟫_ℝ := by
  rw [pairing,radius_sq_gradient hK,real_inner_smul_right,← pairing_position hK h0]
  rfl

theorem lap_test (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (w : Euc n) (x : Sph n) :
    lap K (f * position K w) x + (n:ℝ)*(f * position K w) x =
      f x * ⟪Z K x,w⟫_ℝ + position K w x * lap K f x + 2 * pairing K f (position K w) x := by
  rw [lap_mul hK h0 hf (position_c2 hK w),Pi.mul_apply,Z,← eq_3_1 hn hK h0]
  ring

/-- Equation (3.2). The functions tested in (2.5) are f times each component of X. -/
theorem eq_3_2 (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (b : OrthonormalBasis (Fin (n+1)) ℝ (Euc n)) (x : Sph n) :
    ∑ i, (f * position K (b i)) x *
        (lap K (f * position K (b i)) x + (n:ℝ)*(f * position K (b i)) x) =
      f x ^ 2 * ⟪barGrad (logRatio K) x,support K x • X K x⟫_ℝ +
        f x * r K x ^ 2 * lap K f x + f x * pairing K f (fun y ↦ r K y ^ 2) x := by
  have he (i : Fin (n+1)) : (f * position K (b i)) x *
        (lap K (f * position K (b i)) x + (n:ℝ)*(f * position K (b i)) x) =
      f x ^ 2 * (⟪Z K x,b i⟫_ℝ * ⟪b i,X K x⟫_ℝ) +
      (f x * lap K f x) * ⟪X K x,b i⟫_ℝ ^ 2 +
      (2 * f x) * (⟪support K x • barGrad f x,b i⟫_ℝ * ⟪b i,X K x⟫_ℝ) := by
    have hu : position K (b i) x = ⟪X K x,b i⟫_ℝ := rfl
    rw [lap_test hn hK h0 hf,pairing_position hK h0,Pi.mul_apply,hu,real_inner_comm (X K x) (b i)]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,b.sum_inner_mul_inner,b.sum_inner_mul_inner,parseval,
    pairing_radius_sq hK h0,Z,real_inner_smul_left,real_inner_smul_right,r]
  ring

/-- Equation (3.3), integrating by parts against f |X|². -/
theorem eq_3_3 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (∫ x, (r K x ^ 2 * f x * lap K f x + f x * pairing K f (fun y ↦ r K y ^ 2) x) *
        coneVolumeDensity K x ∂area n) =
      -∫ x, r K x ^ 2 * energy K f f x ∂area n := by
  let R := fun x ↦ r K x ^ 2
  have hr : ContMDiff (𝓡 n) 𝓘(ℝ) 1 R := ((radius_c2 hK h0).of_le one_le_two).pow 2
  have ht := hf.of_le one_le_two
  have hy := centroGrad_c1 hK h0 hf
  have hv := (density_c1 hK).smul_section hy
  have hi : Integrable (fun x ↦ lap K f x * (f*R) x * coneVolumeDensity K x) (area n) := by
    refine integrable_of_continuous_toSphere
      (((continuous_divergence hv).mul (ht.mul hr).continuous).congr fun x ↦ ?_)
    simp only [Pi.mul_apply,weighted_divergence hK h0 hy]
    ring
  have hj : Integrable (fun x ↦ f x * energy K f R x) (area n) :=
    integrable_of_continuous_toSphere (ht.continuous.mul (continuous_energy hK.isC2Plus ht hr))
  have hk : Integrable (fun x ↦ R x * energy K f f x) (area n) :=
    integrable_of_continuous_toSphere (hr.continuous.mul (continuous_energy hK.isC2Plus ht ht))
  have he (x : Sph n) : energy K f (f*R) x = f x * energy K f R x + R x * energy K f f x := by
    unfold CentroAffine.energy
    rw [mgradient_mul (ht.mdifferentiable one_ne_zero) (hr.mdifferentiable one_ne_zero),
      map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have hb (x : Sph n) :
      (r K x ^ 2 * f x * lap K f x + f x * pairing K f R x) * coneVolumeDensity K x =
        lap K f x * (f*R) x * coneVolumeDensity K x + f x * energy K f R x := by
    rw [Pi.mul_apply,energy_eq hK h0,pairing]
    unfold R
    ring
  change (∫ x, (r K x ^ 2 * f x * lap K f x + f x * pairing K f R x) *
    coneVolumeDensity K x ∂area n) = -∫ x, R x * energy K f f x ∂area n
  simp_rw [hb,integral_add hi hj,weighted_ibp hK h0 hy (ht.mul hr),he,integral_add hj hk]
  ring

end IsotropicDual
