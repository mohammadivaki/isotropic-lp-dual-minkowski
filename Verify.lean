import IsotropicDual

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `IsotropicDual`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "IsotropicDual.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `IsotropicDual
  for path in (← System.FilePath.walkDir "IsotropicDual") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`IsotropicDual).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def routes : List (Name × List Name) := [
  (`IsotropicDual.unit_sphere, [
    `IsotropicDual.theorem_1_1,
    `IsotropicDual.case_one,
    `IsotropicDual.case_two_of_case_one,
    `IsotropicDual.polar_equation,
    `IsotropicDual.eq_2_1,
    `IsotropicDual.unit_of_polar,
    `IsotropicDual.unit_of_constant,
    `IsotropicDual.variance_rigidity,
    `IsotropicDual.cone_variance_zero,
    `IsotropicDual.cone_variance,
    `IsotropicDual.moment,
    `IsotropicDual.moment_support,
    `IsotropicDual.moment_parts,
    `IsotropicDual.moment_density,
    `IsotropicDual.eq_3_4,
    `IsotropicDual.eq_3_4_of_radial,
    `IsotropicDual.power_inequality,
    `IsotropicDual.power_inner,
    `IsotropicDual.radial_nonneg,
    `IsotropicDual.lemma_3_3_c2,
    `IsotropicDual.radial_energy,
    `IsotropicDual.radial_frame,
    `IsotropicDual.RadialFrame.derivative,
    `IsotropicDual.RadialFrame.radial_sum,
    `IsotropicDual.RadialFrame.energy_sum,
    `IsotropicDual.lemma_3_2,
    `IsotropicDual.local_bm,
    `IsotropicDual.eq_3_2,
    `IsotropicDual.eq_3_3,
    `IsotropicDual.lap_test,
    `IsotropicDual.lap_mul,
    `IsotropicDual.centroGrad_c1,
    `IsotropicDual.eq_3_1,
    `IsotropicDual.caStarLaplacian_position,
    `IsotropicDual.caHess_position,
    `IsotropicDual.eq_2_2,
    `IsotropicDual.gaussFrame_orthonormal,
    `IsotropicDual.frame_contraction,
    `IsotropicDual.metric_contraction,
    `IsotropicDual.frame_position,
    `IsotropicDual.eq_2_4,
    `IsotropicDual.trace_Q,
    `IsotropicDual.gaussGamma_trace,
    `IsotropicDual.dualGamma_trace,
    `IsotropicDual.Q_cubic,
    `IsotropicDual.dual_conjugacy,
    `IsotropicDual.eq_2_3,
    `IsotropicDual.gaussVolume_density,
    `IsotropicDual.lap_as_trace,
    `IsotropicDual.dual_hessian_trace,
    `IsotropicDual.dual_hessian,
    `IsotropicDual.lap_eq_caLaplacian,
    `IsotropicDual.weighted_ibp]),
  (`IsotropicDual.lemma_3_3, [
    `IsotropicDual.lemma_3_2_c1,
    `IsotropicDual.component_sum,
    `IsotropicDual.component_bound,
    `IsotropicDual.local_bm,
    `IsotropicDual.test_energy,
    `IsotropicDual.position_ibp,
    `IsotropicDual.eq_3_1,
    `IsotropicDual.radial_energy]),
  (`IsotropicDual.theorem_3_1, [
    `IsotropicDual.position_ibp,
    `IsotropicDual.eq_3_1]),
  (`IsotropicDual.local_bm_eq_iff, [
    `IsotropicDual.local_bm_approx,
    `IsotropicDual.local_bm_limit_linear]),
  (`IsotropicDual.lap_eq_caLaplacian, [
    `IsotropicDual.integral_caLaplacian_mul,
    `IsotropicDual.centroGrad_c1]),
  (`IsotropicDual.volume_parallel, [
    `IsotropicDual.eq_2_2_field]),
  (`IsotropicDual.lap_bound, [
    `IsotropicDual.local_bm_laplacian,
    `IsotropicDual.lap_eq_caLaplacian]),
  (`IsotropicDual.lapStar_as_trace, [
    `IsotropicDual.divergence_difference,
    `IsotropicDual.eq_2_4]),
  (`IsotropicDual.eq_3_1_vector, [
    `IsotropicDual.eq_3_1])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
      if used.contains step then logInfo m!"{result} uses {step}"

/- Check the hypotheses and conclusion independently of the shorter names used in the paper. -/
open ConvexBody Metric Set Papers.arxiv_2408_06172
open scoped Gradient
example {n : ℕ} (hn : 2 ≤ n) {K : ConvexBody (EuclideanSpace ℝ (Fin (n+1)))}
    (hK : K.IsSmoothStrictlyConvex) {p q : ℝ}
    (hh : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1, 0 < K.innerSupportFun x.val)
    (he : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      K.innerSupportFun x.val ^ (p-1) * ‖gradient K.innerSupportFun x.val‖ ^ ((n:ℝ)+1-q) *
        K.gaussCurvature x = 1)
    (hrange : (-(n+1 : ℝ) < p ∧ p ≤ -1) ∧ ((n:ℝ) ≤ q ∧ q ≤ n+1) ∨
      (-(n+1 : ℝ) ≤ p ∧ p ≤ -(n:ℝ)) ∧ (1 ≤ q ∧ q < n+1)) :
    frontier (K : Set (EuclideanSpace ℝ (Fin (n+1)))) = sphere 0 1 :=
  IsotropicDual.unit_sphere hn hK hh he hrange
