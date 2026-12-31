import Lean
open Lean

deriving instance BEq for Lean.QuotKind
deriving instance BEq for Lean.QuotVal
deriving instance BEq for Lean.InductiveVal
deriving instance BEq for Lean.ConstantInfo

def phase6Used (info : ConstantInfo) (includeValue : Bool) : Array Name := Id.run do
  let mut used := info.type.getUsedConstants
  if includeValue then
    if let some value := info.value? (allowOpaque := true) then
      used := used ++ value.getUsedConstants
  match info with
  | .inductInfo indInfo => used := used ++ indInfo.ctors.toArray ++ indInfo.all.toArray ++ #[mkRecName indInfo.name]
  | .ctorInfo ctorInfo => used := used.push ctorInfo.induct
  | .recInfo recInfo => used := used ++ recInfo.all.toArray
  | _ => pure ()
  return used

/-- Preview comparator identity rules. Stdout contains machine-readable records only.
Run with the five Core theorem names after `--`; definitions and helper theorems
are deliberately separate record kinds. Any DEFINITION/MAIN/ERROR record is a
configuration-generation failure, never a helper target.
-/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let solution ← importModules #[{module := `CoreSolution}] {}
  let challenge ← importModules #[{module := `ChallengeCore}] {}
  let mut work : Array Name := (args.map String.toName).toArray
  let mut targets : NameSet := work.foldl .insert {}
  let mut seen : NameSet := {}
  let mut records : List String := []
  while !work.isEmpty do
    let declName := work.back!
    work := work.pop
    if seen.contains declName then continue
    seen := seen.insert declName
    let some solutionInfo := solution.find? declName
      | records := s!"ERROR\t{declName}\tmissing in CoreSolution" :: records; continue
    let some challengeInfo := challenge.find? declName
      | records := s!"ERROR\t{declName}\tmissing in ChallengeCore" :: records; continue
    if targets.contains declName then
      unless challengeInfo.type == solutionInfo.type && challengeInfo.levelParams == solutionInfo.levelParams do
        records := s!"MAIN\t{declName}\tstatement mismatch" :: records
      work := work ++ phase6Used solutionInfo false
    else if (match solution.getModuleIdxFor? declName, challenge.getModuleIdxFor? declName with
        | some left, some right =>
          solution.header.moduleNames[left.toNat]! == challenge.header.moduleNames[right.toNat]!
        | _, _ => false) then
      continue
    else if challengeInfo == solutionInfo then
      work := work ++ phase6Used solutionInfo true
    else
      let sameStatement := challengeInfo.type == solutionInfo.type && challengeInfo.levelParams == solutionInfo.levelParams
      let moduleName := (solution.getModuleIdxFor? declName).map fun idx => solution.header.moduleNames[idx.toNat]!
      match solutionInfo, challengeInfo with
      | .thmInfo _, .thmInfo _ =>
        if !sameStatement then
          records := s!"ERROR\t{declName}\thelper theorem statement mismatch" :: records
        else
          let sorryInChallenge := (challengeInfo.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx)
          records := s!"HELPER\t{declName}\t{moduleName}\t{sorryInChallenge}" :: records
      | _, _ =>
        records := s!"DEFINITION\t{declName}\tsame statement: {sameStatement}\t{moduleName}" :: records
      work := work ++ phase6Used solutionInfo false
  let sorted := records.toArray.qsort (fun left right => left < right)
  for record in sorted do
    IO.println record
