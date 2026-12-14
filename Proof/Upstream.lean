import Lake
open Lake DSL

package «polyregular-lean»

-- Lean 4.35 made "recall" a keyword. Escape just this identifier in build
-- copies of the five affected files, without modifying the pinned checkout.
def affected := #[`Tally, `Rates, `Recall, `Floor, `Drop]

target quoteRecall pkg : Unit := do
  let dir := pkg.buildDir / "source"
  IO.FS.createDirAll dir
  for mod in affected do
    let file := mod.toString ++ ".lean"
    let text ← IO.FS.readFile (pkg.dir / file)
    IO.FS.writeFile (dir / file) (text.replace "recall " "«recall» ")
  return .pure ()

lean_lib Escaped where
  srcDir := ".lake/build/source"
  roots := affected
  needs := #[quoteRecall]

lean_lib PolyregularLean where
  roots := #[
    `Akin, `Anchors, `Automata, `Blocks, `Bounds, `Bridge, `Budget, `Census, `Chart,
    `Closure, `Corner, `Correction, `Cover, `Cube, `Dense, `Descent, `Dominance,
    `Encode, `Equivalence, `Forms, `Gauge, `General, `Growth, `Joint, `Kernel,
    `Layer, `Linear, `Lists, `Loose, `Matrices, `Moments, `Period, `Places, `Plan,
    `Powers, `Presentation, `Queries, `Quiet, `Ramsey, `Real, `Remap, `Roots,
    `Rule, `Segment, `Separation, `Shapes, `Sieve, `Spans, `Starts, `Stream,
    `Survey, `Template, `Thin, `Tour, `Transfer, `Unfold, `Weights, `Witness
  ]
