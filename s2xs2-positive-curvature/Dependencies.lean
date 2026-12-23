import Lean

/-!
# Dependencies of the rotation construction

Run `lake env lean -DwarningAsError=true --run Dependencies.lean` after
`lake build Hopf`. Follow the constants in types and bodies, starting
afresh at each conclusion. The audit runs outside the proof library.
-/

open Lean

namespace Dependencies

/-- Follow every constant once, including the body of each imported proof. -/
partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some info := env.checked.get.find? n
    | throw <| IO.userError s!"Missing declaration {n}"
  if let .axiomInfo _ := info then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  for dep in info.getUsedConstantsAsSet do
    visit env dep

def check (env : Environment) (root : Name) (required excluded : List Name)
    (excludedNamespaces : List Name := []) : IO Unit := do
  let (_, deps) ← (visit env root).run {}
  IO.println s!"{root} transitive constants {deps.toArray.size}"
  for n in required do
    unless deps.contains n do
      throw <| IO.userError s!"Expected dependency {n}"
    IO.println s!"  uses {n}"
  for n in excluded do
    unless env.contains n do
      throw <| IO.userError s!"Unknown comparison declaration {n}"
    if deps.contains n then
      throw <| IO.userError s!"Reached {n}"
    IO.println s!"  excludes {n}"
  for ns in excludedNamespaces do
    for name in deps do
      if ns.isPrefixOf name then
        throw <| IO.userError s!"{root} uses {name}"
    IO.println s!"  zero in {ns}"

end Dependencies

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hopf}] {}
  let tensors := [`Hopf.Ambient.gForm,
    `Hopf.Ambient.g,
    `Hopf.Ambient.deformed,
    `Hopf.Ambient.initial,
    `Hopf.Ambient.star,
    `Hopf.Ambient.hLabel,
    `Hopf.Ambient.kLabel,
    `Hopf.Ambient.psi,
    `Hopf.Ambient.pTerm,
    `Hopf.Ambient.lowerL,
    `Hopf.Ambient.correction,
    `Rotation.fourW,
    `Hopf.Ambient.qTerm]
  let geometric := [`Hopf.Ambient.Article.chart_frame,
    `Hopf.Ambient.Article.positive_of_planes,
    `Hopf.Ambient.Article.product_chart,
    `Hopf.Ambient.Article.sphere_chart,
    `Hopf.Ambient.Article.standardPullback_eq,
    `Hopf.Ambient.Article.PositiveMetric.standard,
    `Hopf.Ambient.Article.standardPullback,
    `Hopf.Ambient.Normal.gamma4,
    `Hopf.Ambient.Normal.gamma4_lower,
    `Hopf.Ambient.Normal.riemann,
    `Hopf.Ambient.metric_compatible,
    `Hopf.Ambient.curvature_formula,
    `Hopf.Ambient.Cheeger.Parametric.section_transition,
    `Hopf.Ambient.Cheeger.Parametric.chart_connection,
    `Hopf.Ambient.Cheeger.Parametric.chart_riemann,
    `Hopf.Ambient.Normal.gram,
    `Hopf.Ambient.Cheeger.Parametric.family_local,
    `Hopf.Ambient.Cheeger.Parametric.recenter_section,
    `Hopf.Ambient.Cheeger.Parametric.rotation_metric,
    `Hopf.Ambient.Cheeger.Parametric.localSection,
    `Hopf.Ambient.Cheeger.Parametric.familySection]
  let ingredients := [`Hopf.Ambient.Surface.rotation_identities,
    `Hopf.Ambient.Deformation.scaled_control_of_rotation_jets,
    `Hopf.Ambient.Deformation.global_height,
    `Hopf.Ambient.curvature_taylor,
    `Hopf.Ambient.axis_section,
    `Hopf.Ambient.sec_minimum]
  let direct := [`Hopf.Ambient.sharp_minimum,
    `Hopf.Ambient.Cheeger.Parametric.plane_theoremI,
    `Hopf.Ambient.Article.sharp_window,
    `Hopf.Ambient.Article.common_interval]
  let atlas := [`Hopf.Ambient.Article.positive_product,
    `Hopf.Ambient.Article.Interval.examples]
  let main := [`Hopf.Ambient.Article.SixDirections,
    `Hopf.Ambient.Article.first_stage,
    `Hopf.Ambient.Cheeger.Parametric.plane_theoremII,
    `Hopf.Ambient.Reduction.proposition31,
    `Hopf.Ambient.Reduction.theoremII_reduced,
    `Hopf.Ambient.Article.g_polynomial,
    `Hopf.Ambient.Article.equatorial_span,
    `Hopf.Ambient.Article.FirstStage.standard,
    `Hopf.Ambient.Article.Interval.uniform,
    `Hopf.Ambient.Article.Interval.examples,
    `Hopf.Ambient.Article.sectionValues_eq,
    `Hopf.Ambient.Article.Sharp.standard,
    `Hopf.Ambient.Article.regular_polynomial,
    `Hopf.Ambient.Article.denominator_power_lower_bound]
  let disk := [`Hopf.Ambient.Article.disk_jets,
    `Hopf.Ambient.Article.vertical_estimate,
    `Hopf.Ambient.Article.center_control,
    `Hopf.Ambient.Article.recentered_bounds,
    `Hopf.Ambient.Article.absorb_recentered,
    `Hopf.Ambient.Article.recentered_lower,
    `Hopf.Ambient.Article.near_equator,
    `Hopf.Ambient.Article.exterior_gap,
    `Hopf.Ambient.Article.recentered_global,
    `Hopf.Ambient.Article.tube_lower]
  let more := [`Hopf.Ambient.Reduction.proposition31,
    `Hopf.Ambient.Article.sectionValues_eq]
  let directConclusions := [`Hopf.Ambient.theoremI,
    `Hopf.Ambient.sharp_minimum,
    `Hopf.Ambient.Cheeger.Parametric.plane_theoremI,
    `Hopf.Ambient.Article.sharp_window,
    `Hopf.Ambient.Article.common_interval,
    `Hopf.Ambient.Article.positive_product,
    `Hopf.Ambient.Article.positive_sphere_product,
    `Hopf.Ambient.Article.rotation_commutator]
  let metric := `Hopf.Ambient.Article.positive_sphere_product
  let paper := `Hopf.Ambient.Article.rotation_commutator
  let recentered := `Hopf.Ambient.Article.theoremI_recentered
  let shared := tensors ++ geometric ++ ingredients
  let comparisons := [`Hopf.Ambient.Reduction.Auxiliary,
    `Hopf.Ambient.Cheeger.Parametric.Comparison]
  Dependencies.check env metric (shared ++ direct ++ atlas) disk comparisons
  Dependencies.check env paper (shared ++ direct ++ main) disk comparisons
  Dependencies.check env recentered (shared ++ disk ++ more) directConclusions comparisons

  -- Each interior calculation uses its own antipodal action and divisor.
  let commonJet := [`Hopf.Ambient.Reduction.Auxiliary.ray_minimum,
    `Hopf.Ambient.Reduction.Auxiliary.slopeBlock_min,
    `Hopf.Ambient.Reduction.Auxiliary.twoBlocks_least,
    `Hopf.Ambient.Reduction.Auxiliary.TorusPath.rayGauss,
    `Hopf.Ambient.Reduction.Auxiliary.ModeData.ray,
    `Hopf.Ambient.Reduction.Auxiliary.ModeData.bend_eq,
    `Hopf.Ambient.Reduction.Auxiliary.QuadPath.time_lower,
    `Hopf.Ambient.Reduction.Auxiliary.Regular.tilt_lower,
    `Hopf.Ambient.Reduction.Auxiliary.Regular.connection_lower,
    `Hopf.Ambient.Reduction.Auxiliary.ray_background,
    `Hopf.Ambient.Reduction.Auxiliary.jetCurl_eq,
    `Hopf.Ambient.Reduction.Auxiliary.jet_algebra,
    `Hopf.Ambient.Reduction.Auxiliary.mode_mixed,
    `Hopf.Ambient.Reduction.Auxiliary.mode_height,
    `Hopf.Ambient.Reduction.Auxiliary.half_mixed,
    `Hopf.Ambient.Reduction.Auxiliary.shape_from_rates,
    `Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_num,
    `Hopf.Ambient.Reduction.Auxiliary.RayGauss.second]
  let firstMode := [`Hopf.Ambient.Reduction.Auxiliary.wulle_modes,
    `Hopf.Ambient.Reduction.Auxiliary.wulle_ray,
    `Hopf.Ambient.Reduction.Auxiliary.TorusPath.ray_fixed]
  let directMode := [`Hopf.Ambient.Reduction.Auxiliary.direct_modes,
    `Hopf.Ambient.Reduction.Auxiliary.direct_ray,
    `Hopf.Ambient.Reduction.Auxiliary.ray_third,
    `Hopf.Ambient.Reduction.Auxiliary.divided_least]
  let fullCoeff := [`Hopf.Ambient.Reduction.Auxiliary.wulle_formula,
    `Hopf.Ambient.Reduction.Auxiliary.li_petersen_formula,
    `Hopf.Ambient.Reduction.Auxiliary.wulle_data,
    `Hopf.Ambient.Reduction.Auxiliary.direct_data,
    `Hopf.Ambient.Reduction.Auxiliary.extend_schur,
    `Hopf.Ambient.Reduction.Auxiliary.schur_window]
  let bothApps := [`Hopf.Ambient.Reduction.Auxiliary.remark,
    `Hopf.Ambient.Reduction.Auxiliary.Data.conclusion]
  let roots := [metric, paper, recentered]
  Dependencies.check env `Hopf.Ambient.Reduction.Auxiliary.wulle_formula
    (commonJet ++ firstMode) (roots ++ directMode)
  Dependencies.check env `Hopf.Ambient.Reduction.Auxiliary.li_petersen_formula
    (commonJet ++ directMode) (roots ++ firstMode)
  let both := commonJet ++ firstMode ++ directMode ++ fullCoeff
  Dependencies.check env `Hopf.Ambient.Reduction.Auxiliary.auxiliary_coefficients
    both (roots ++ bothApps)
  Dependencies.check env `Hopf.Ambient.Reduction.Auxiliary.remark32
    (both ++ bothApps) roots
  Dependencies.check env `Hopf.Ambient.Reduction.Auxiliary.collinear_gap
    (`Hopf.Ambient.Reduction.Auxiliary.auxiliary_coefficients :: both) roots

  -- The geometric comparison with other limits has its own proof.
  let comparison := [`Hopf.Ambient.Cheeger.Parametric.Comparison.separate,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.limiting_homothety,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.near_of_uniform,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.family_separation,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.isOpen_uniformBall,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.homothetic_iff_chart]
  Dependencies.check env `Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71_charts
    comparison roots [`Hopf.Ambient.Reduction.Auxiliary]

  -- This corollary joins strict positivity to the open comparison neighborhood.
  let witness := [`Hopf.Ambient.Article.ordinary_section,
    `Hopf.Ambient.Article.standard_gram_pos,
    `Hopf.Ambient.areaSq_pos,
    `Hopf.Ambient.Article.Interval.examples,
    `Hopf.Ambient.Article.readProduct_bijective,
    `Hopf.Ambient.Article.coordinates_exist,
    `Hopf.Ambient.Article.product_target,
    `Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71_charts]
  Dependencies.check env `Hopf.Ambient.Article.positive_separated
    (shared ++ direct ++ comparison ++ witness) roots [`Hopf.Ambient.Reduction.Auxiliary]
