import Lean
import CoreAudit

open Lean Elab Command

/-- The six core statements, including CategoriesGiveWeil for supplement analysis. -/
private def coreTargets : Array Name :=
  #[`GaussianFoundations.Statement.CategoriesGiveWeil,
    `GaussianFoundations.Points.PointsAreZeros,
    `GaussianFoundations.Points.ZerosArePoints,
    `GaussianFoundations.Points.HardExampleExists,
    `GaussianFoundations.Points.ScalarsExist,
    `MainClauses.ArithmeticGeometry.Zeros.PresentationsExist]

elab "#phase6_core_closure" : command => do
  let env ← getEnv
  for target in coreTargets do
    if (env.find? target).isNone then
      throwError "missing core target: {target}"
  let mut pending : List Name := coreTargets.toList
  let mut seen : NameSet := {}
  let mut records : List String := []
  while !pending.isEmpty do
    let declName := pending.head!
    pending := pending.tail!
    if seen.contains declName then
      continue
    seen := seen.insert declName
    let some info := env.find? declName
      | throwError "missing core dependency declaration: {declName}"
    let some moduleName := (env.getModuleIdxFor? declName).bind (env.header.moduleNames[·.toNat]?)
      | throwError "missing core dependency module: {declName}"
    unless (`GaussianModel).isPrefixOf moduleName || (`Results).isPrefixOf moduleName do
      continue
    records := s!"{moduleName}\t{declName}" :: records
    for used in info.type.getUsedConstants do
      pending := used :: pending
    unless info.isTheorem do
      if let some value := info.value? (allowOpaque := true) then
        for used in value.getUsedConstants do
          pending := used :: pending
    if let .inductInfo indInfo := info then
      for ctor in indInfo.ctors do
        pending := ctor :: pending
  let sorted := records.toArray.qsort (fun left right => left < right)
  for record in sorted do
    liftIO <| IO.println record

#phase6_core_closure
