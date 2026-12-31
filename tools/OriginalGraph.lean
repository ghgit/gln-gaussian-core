import Lean
import ChallengeOriginal

open Lean Elab Command

private def categoryPresenceNames : Array Name :=
  #[`GaussianFoundations.Statement.IsCode,
    `GaussianFoundations.Statement.IsLipschitz,
    `GaussianFoundations.Statement.IsFaithful,
    `GaussianFoundations.Statement.HasCode,
    `GaussianFoundations.Statement.CategoriesGiveWeil]

/-- Emit G/P/C TSV only. PHASE6_CORE_NAMES is one core declaration per line. -/
elab "#phase6_original_graph" : command => do
  let env ← getEnv
  let some originalIdx := env.header.moduleNames.findIdx? (· == `ChallengeOriginal)
    | throwError "ChallengeOriginal module not found"
  let some coreNamesPath ← liftIO <| IO.getEnv "PHASE6_CORE_NAMES"
    | throwError "PHASE6_CORE_NAMES must name the core-closure name file"
  let coreNames ← liftIO <| IO.FS.lines coreNamesPath
  let mut graphRecords : List String := []
  for declName in env.header.moduleData[originalIdx]!.constNames do
    let some info := env.find? declName
      | throwError "missing original declaration: {declName}"
    let ranges ← findDeclarationRanges? declName
    let line := (ranges.map (·.range.pos.line)).getD 0
    let mut used := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      used := used ++ value.getUsedConstants
    if let .inductInfo indInfo := info then
      used := used ++ indInfo.ctors.toArray
    used := used.filter fun usedName =>
      (env.getModuleIdxFor? usedName).map (·.toNat) == some originalIdx
    let dependencies := used.toList.eraseDups.map toString
    let sortedDependencies := dependencies.toArray.qsort (fun left right => left < right)
    let dependencyText := " ".intercalate sortedDependencies.toList
    graphRecords := s!"G\t{declName}\t{line}\t{dependencyText}" :: graphRecords
  let sortedGraph := graphRecords.toArray.qsort (fun left right => left < right)
  for record in sortedGraph do
    liftIO <| IO.println record
  for nameString in coreNames do
    let declName := nameString.toName
    let ranges ← findDeclarationRanges? declName
    let present := if (env.find? declName).isSome then 1 else 0
    let line := (ranges.map (·.range.pos.line)).getD 0
    liftIO <| IO.println s!"P\t{declName}\t{present}\t{line}"
  for declName in categoryPresenceNames do
    let present := if (env.find? declName).isSome then 1 else 0
    liftIO <| IO.println s!"C\t{declName}\t{present}"

#phase6_original_graph
