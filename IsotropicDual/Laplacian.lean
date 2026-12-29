import IsotropicDual.LocalBM
import PaperLib.Geometry.Convex.MixedVolume.LocalAleksandrovFenchel

/-!
# The centro-affine Laplacian

We use the trace of the conormal Hessian in §2.2. The Newton tensor
formula identifies its pairing with the Dirichlet form. Applying (2.5)
to the centered function then gives the estimate following (2.5).
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise
open ConvexBody
open Papers.arxiv_2408_06172 Papers.arxiv_2408_06172.CentroAffine

namespace IsotropicDual

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K : ConvexBody (Euc n)} {f g : Sph n → ℝ}

/-- The contraction of A[h f] with the cofactor of A[h]. -/
def cofactorTrace (hK : K.IsC2Plus) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) : ℝ :=
  LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ
    (LinearMap.newtonTensor n (tangentialHessian K.innerSupportFun x.val) ∘ₗ
      tangentialHessian (liftH hK hf).val x.val)

/-- The formula Hess* f + f g = A[h f]/h gives Δ f by taking the trace
with respect to g = A[h]/h. -/
def caLaplacian (hK : K.IsC2Plus) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : Sph n) : ℝ :=
  K.gaussCurvature x * cofactorTrace hK hf x - (n:ℝ) * f x

theorem continuous_cofactorTrace (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : Continuous (cofactorTrace hK hf) := by
  let L : Fin n → homogC2Submodule (n+1) := fun j =>
    if j.val = 0 then liftH hK hf else
      ⟨K.innerSupportFun,hK.innerSupportFun_mem_homogC2Submodule⟩
  have hc := continuous_mixedDiscriminant_tangentialHessian
    (F := fun i => (L i).val) (Nat.le_add_left 1 n)
    (fun i => (mem_homogC2Submodule_iff.mp (L i).property).1)
    (fun i => (mem_homogC2Submodule_iff.mp (L i).property).2)
  refine ((continuous_const (y := (n:ℝ))).mul hc).congr fun x => ?_
  have hd : Module.finrank ℝ (ℝ ∙ x.val)ᗮ = n :=
    finrank_orth_span_sphere (Nat.le_add_left 1 n) x
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num)
  have hs := tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 hx
  rw [cofactorTrace,hs.trace_newtonTensor_comp (show 1 ≤ n by omega) hd.ge,
    show (Module.finrank ℝ (ℝ ∙ x.val)ᗮ).choose n = 1 by rw [hd,Nat.choose_self],
    Nat.cast_one,mul_one]
  refine congrArg ((n:ℝ) * ·) (congrArg LinearMap.mixedDiscriminant (funext fun j => ?_))
  have hj : j.val < n := j.isLt.trans_eq hd
  change tangentialHessian (L ⟨j.val,hj⟩).val x.val = _
  by_cases h : j.val = 0 <;> simp only [L,h,hj,ite_true,ite_false]

theorem continuous_caLaplacian (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) : Continuous (caLaplacian hK hf) :=
  ((continuous_gaussCurvature hK).mul (continuous_cofactorTrace hn hK hf)).sub
    (continuous_const.mul hf.continuous)

theorem shifted_add (hK : K.IsC2Plus) {u : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    shifted K (f + g) u = shifted K f u + shifted K g u := by
  have he (x : Sph n) :
      energy K (f + g) u x = energy K f u x + energy K g u x := by
    unfold Papers.arxiv_2408_06172.CentroAffine.energy
    rw [mgradient_add_apply (hf.mdifferentiable one_ne_zero x)
      (hg.mdifferentiable one_ne_zero x),map_add,map_add,inner_add_left,mul_add]
  have hw := continuous_coneVolumeDensity hK
  unfold shifted
  simp only [he,Pi.add_apply,add_mul]
  rw [integral_add
      (integrable_of_continuous_toSphere (f := fun x => f x * u x * coneVolumeDensity K x)
        ((hf.continuous.mul hu.continuous).mul hw))
      (integrable_of_continuous_toSphere (f := fun x => g x * u x * coneVolumeDensity K x)
        ((hg.continuous.mul hu.continuous).mul hw)),
    integral_add (integrable_of_continuous_toSphere (continuous_energy hK hf hu))
      (integrable_of_continuous_toSphere (continuous_energy hK hg hu))]
  ring

private theorem shifted_diag (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    shifted K f f = ∫ x, f x * K.innerSupportFun x.val * cofactorTrace hK hf x ∂area n := by
  have h : 1 ≤ n := by omega
  have hh := integral_mul_innerSupportFun_trace_newtonTensor_homogC2OfSphereMul h h
    le_rfl hK hf
  unfold shifted
  have he (x : Sph n) : f x * f x * coneVolumeDensity K x =
      f x ^ 2 * K.innerSupportFun x.val *
        LinearMap.elemSymm n (tangentialHessian K.innerSupportFun x.val) := by
    rw [coneVolumeDensity_eq_mul_principalRadiiSymm_top,principalRadiiSymm_def,sq,mul_assoc]
    ring
  simp only [he]
  exact hh.symm

private theorem mixed_pair (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    (((n+1 : ℕ) : ℝ) * (n:ℝ)) *
      mixedC2BilinForm (show 2 ≤ n+1 by omega) (localAFTuple n K)
        (liftH hK hg) (liftH hK hf) =
      ∫ x, g x * K.innerSupportFun x.val * cofactorTrace hK hf x ∂area n := by
  have hh := mixedC2BilinForm_localAFTuple_eq_trace
    (show 2 ≤ n+1 by omega) (show 1 ≤ n by omega) le_rfl hK (liftH hK hg) (liftH hK hf)
  simpa only [Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
    liftH,coe_homogC2OfSphereMul_sphere] using! hh

/-- Polarize the spherical integration by parts identity using the
symmetry of the mixed area form. -/
theorem shifted_as_trace (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    shifted K f g = ∫ x, g x * K.innerSupportFun x.val * cofactorTrace hK hf x ∂area n := by
  have ha : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (f + g) := hf.add hg
  have hL : liftH hK ha = liftH hK hf + liftH hK hg := by
    refine homogC2Submodule_ext_sphere ?_
    intro x
    simp [liftH,coe_homogC2OfSphereMul_sphere,add_mul]
  have hdiag {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :=
    (shifted_diag hn hK hu).trans (mixed_pair hn hK hu hu).symm
  have he := hdiag ha
  have hf' := hf.of_le one_le_two
  have hg' := hg.of_le one_le_two
  rw [shifted_add hK hf' hg' (ha.of_le one_le_two),shifted_comm hK f (f + g),
    shifted_comm hK g (f + g),shifted_add hK hf' hg' hf',shifted_add hK hf' hg' hg',
    shifted_comm hK g f,hdiag hf,hdiag hg,hL] at he
  simp only [map_add,LinearMap.add_apply] at he
  rw [(mixedC2BilinForm_isSymm (show 2 ≤ n+1 by omega) (localAFTuple n K)).eq
    (liftH hK hf) (liftH hK hg)] at he
  rw [← mixed_pair hn hK hf hg]
  linarith only [he]

/-- Integration by parts with respect to the parallel volume form dV. -/
theorem integral_caLaplacian_mul (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    (∫ x, caLaplacian hK hf x * g x * coneVolumeDensity K x ∂area n) =
      -(∫ x, energy K f g x ∂area n) := by
  have he (x : Sph n) : caLaplacian hK hf x * g x * coneVolumeDensity K x =
      g x * K.innerSupportFun x.val * cofactorTrace hK hf x -
        (n:ℝ) * (f x * g x * coneVolumeDensity K x) := by
    have hpos := hK.gaussCurvature_pos x
    rw [caLaplacian,coneVolumeDensity_def]
    field_simp
  have hi := integrable_of_continuous_toSphere
    (f := fun x => g x * K.innerSupportFun x.val * cofactorTrace hK hf x)
    ((hg.continuous.mul (contMDiff_innerSupportFun_sphere hK).continuous).mul
      (continuous_cofactorTrace hn hK hf))
  have hj := integrable_of_continuous_toSphere
    (f := fun x => f x * g x * coneVolumeDensity K x)
    ((hf.continuous.mul hg.continuous).mul
    (continuous_coneVolumeDensity hK))
  simp only [he]
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,← shifted_as_trace hn hK hf hg]
  unfold shifted
  ring

theorem integral_caLaplacian_eq_zero (hn : 2 ≤ n) (hK : K.IsC2Plus)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (∫ x, caLaplacian hK hf x * coneVolumeDensity K x ∂area n) = 0 := by
  have hh := integral_caLaplacian_mul hn hK hf
    (contMDiff_const (c := (1:ℝ)) : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun _ => (1:ℝ)))
  simpa [Papers.arxiv_2408_06172.CentroAffine.energy,mgradient_const] using hh

private theorem centered_sq {D w : Sph n → ℝ} (hd : Continuous D)
    (hw : Continuous w) (hf : Continuous f) (hp : ∀ x, 0 ≤ w x)
    (a c : ℝ) :
    0 ≤ (∫ x, D x ^ 2 * w x ∂area n) +
      (2*a) * (∫ x, D x * f x * w x ∂area n) + a^2 * (∫ x, f x * f x * w x ∂area n)
      - (2*c) * (∫ x, D x * w x ∂area n) - (2*c*a) * (∫ x, f x * w x ∂area n)
      + c^2 * (∫ x, w x ∂area n) := by
  have he (x : Sph n) : 0 ≤ D x ^ 2 * w x + (2*a) * (D x * f x * w x) +
      a^2 * (f x * f x * w x) - (2*c) * (D x * w x) - (2*c*a) * (f x * w x) +
      c^2 * w x := by
    convert mul_nonneg (sq_nonneg (D x + a * f x - c)) (hp x) using 1
    ring
  have h := integral_nonneg (μ := area n) he
  rw [integral_add,integral_sub,integral_sub,integral_add,integral_add,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  · exact h
  all_goals exact integrable_of_continuous_toSphere (by fun_prop)

/-- The L² estimate immediately following (2.5). Completing the square
with Δ f + n(f − avg f) gives the bound from the variance inequality. -/
theorem local_bm_laplacian (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    (n:ℝ) * (∫ x, energy K f f x ∂area n) ≤
      ∫ x, caLaplacian hK.isC2Plus hf x ^ 2 * coneVolumeDensity K x ∂area n := by
  let m := ∫ x, f x * coneVolumeDensity K x ∂area n
  let V := coneVolumeTotal K
  let c := (n:ℝ) * m / V
  have hc : 0 < V := coneVolumeTotal_pos hK.isC2Plus h0
  have he : c^2 * V = (2*c*n)*m - (n:ℝ)*(n*m^2 / V) := by
    unfold c
    field_simp
    ring
  have hs := centered_sq (continuous_caLaplacian hn hK.isC2Plus hf)
    (continuous_coneVolumeDensity hK.isC2Plus) hf.continuous
    (fun x => (coneVolumeDensity_pos hK.isC2Plus h0 x).le) n c
  rw [integral_caLaplacian_mul hn hK.isC2Plus hf hf,
    integral_caLaplacian_eq_zero hn hK.isC2Plus hf,
    show (∫ x, coneVolumeDensity K x ∂area n) = V from rfl,he] at hs
  have h := mul_le_mul_of_nonneg_left (local_bm hn hK h0 (hf.of_le one_le_two))
    (Nat.cast_nonneg (α := ℝ) n)
  unfold shifted at h
  unfold m V at hs
  linarith only [hs,h]

end IsotropicDual
