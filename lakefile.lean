import Lake
open Lake DSL

package «polyregular-equivalence»

-- The manifest supplies the upstream package's missing Lake configuration.
require «polyregular-lean» from git
  "https://github.com/VictorTaelin/polyregular-lean.git" @ "98ce848503b3b3ff7bdedc6eb031255165e49cb6"

-- The solution needs the definitions, without importing either placeholder.
target definitions pkg : Unit := do
  let challenge ← IO.FS.readFile (pkg.dir / "PolyregularEquivalenceDecidable.lean")
  let [common, _] := challenge.splitOn "\ndef horizon "
    | error "Expected a single horizon declaration in the challenge"
  let dir := pkg.buildDir / "source"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "CombinatorDefinitions.lean") (common ++ "\nend PolyregularChallenge\n")
  return .pure ()

lean_lib CombinatorDefinitions where
  srcDir := ".lake/build/source"
  needs := #[definitions]

lean_lib Proof where
  globs := #[`Proof.CombinatorCompiler, `Proof.EquivalenceBound, `Proof.FiniteData,
    .submodules `Proof.MSO, .submodules `Proof.Origins]

@[default_target]
lean_lib PolyregularEquivalence where
  roots := #[`PolyregularEquivalenceDecidable, `PolyregularEquivalenceDecidableSolved]
