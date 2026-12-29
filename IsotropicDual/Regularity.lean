import IsotropicDual.Position
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)}

private theorem normal_ne_zero (x : Sph n) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

theorem ambient_hessian_c1 (hK : K.IsSmoothStrictlyConvex) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n) 1
      (fun x : Sph n => fderiv ℝ (gradient K.innerSupportFun) x.val) := by
  intro x
  have hh : ContDiffAt ℝ ∞ K.innerSupportFun x.val :=
    hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (normal_ne_zero x))
  have hd : ContDiffAt ℝ 2 (gradient K.innerSupportFun) x.val :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x.val (hh.fderiv_right (m := 2) (by simp))
  exact (hd.fderiv_right (m := 1) le_rfl).contMDiffAt.comp x (contMDiff_coe_sphere x)

theorem round_mgradient_c1 {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (mgradient (𝓡 n) f)) := by
  let _ : IsManifold (𝓡 n) ((1 : ℕ∞ω) + 1) (Sph n) := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 n) 2 (Sph n))
  exact contMDiff_mgradient (I := 𝓡 n) (n := 1) (f := f)
    (by simpa only [one_add_one_eq_two] using hf)

theorem barGrad_c1 {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) 1 (barGrad f) := by
  have g := contMDiff_coe_sphereTangentEquiv (n := n) (E := Euc n) (m := 1)
  have hc := g.comp (round_mgradient_c1 hf)
  exact hc

/-- Apply the Newton recurrence to the round gradient. In ambient coordinates,
the tangential Hessian acts by the ordinary Hessian of the support function. -/
theorem newton_gradient_c1 (hK : K.IsSmoothStrictlyConvex)
    {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (j : ℕ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) 1 (fun x : Sph n =>
      (LinearMap.newtonTensor j (tangentialHessian K.innerSupportFun x.val)
        (sphereTangentEquiv x (mgradient (𝓡 n) f x))).val) := by
  induction j with
  | zero =>
    simp only [LinearMap.newtonTensor_zero,LinearMap.zero_apply,Submodule.coe_zero]
    exact contMDiff_const
  | succ j ih =>
    have hd := contMDiff_principalRadiiSymm (K := K) (hK.contDiffOn_of_le (by simp)) j
    refine ((hd.smul (barGrad_c1 hf)).sub ((ambient_hessian_c1 hK).clm_apply ih)).congr ?_
    intro x
    rw [LinearMap.newtonTensor_succ,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,Submodule.coe_sub,Submodule.coe_smul,
      coe_tangentialHessian_eq (isC2Plus_iff.mp hK.isC2Plus).1
        (fun z _ h => K.innerSupportFun_smul_of_nonneg z h) (normal_ne_zero x),
      ← principalRadiiSymm_def]
    rfl

/-- The centro-affine gradient is a C¹ vector field for every C² function. -/
theorem centroGrad_c1 (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    ContMDiff (𝓡 n) (𝓡 n).tangent 1 (T% (centroGrad K f)) := by
  let W (x : Sph n) := (support K x ^ 2 / coneVolumeDensity K x) •
    LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val)
      (sphereTangentEquiv x (mgradient (𝓡 n) f x))
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) 1 (fun x => (W x).val) :=
    ((((support_c2 hK).of_le one_le_two).pow 2).div₀ (density_c1 hK)
      (fun x => (coneVolumeDensity_pos hK.isC2Plus h0 x).ne')).smul (newton_gradient_c1 hK hf n)
  exact contMDiff_sphereTangentEquiv_symm (n := n) (f := id) contMDiff_id hw
    (fun x => (W x).property)

end IsotropicDual
