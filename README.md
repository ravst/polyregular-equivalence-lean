# Deciding equivalence of polyregular functions in Lean

[**Challenge**](PolyregularEquivalenceDecidable.lean) · [**Solution**](PolyregularEquivalenceDecidableSolved.lean) · [**Proof**](Proof/) · [**Comparator configuration**](comparator.json)

In December 2026, the authors of [VictorTaelin/polyregular-lean](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/README.md#L10-L18) claimed that **equivalence of polyregular string functions is decidable** and released a Lean proof. They invited readers to check whether the formal statement captures the intended problem. The original theorem uses a less familiar formulation of polyregular functions. The definitions needed to read the theorem are scattered across many files, making it harder to see exactly which functions the theorem covers.

To make the statement easier to audit, we put the definition of polyregular functions into a single Lean [challenge file](PolyregularEquivalenceDecidable.lean). We chose what we consider the most self-contained formulation, based on **basic functions and combinators** (Definitions [C.5.3](https://github.com/bojanczyk/transducer-book/blob/600e0da7657b11049a2e5a6ddfa6940023368cad/partCRegular/combinators.tex#L117-L145) and [D.4.1](https://github.com/bojanczyk/transducer-book/blob/600e0da7657b11049a2e5a6ddfa6940023368cad/partDPolyregular/higher-order.tex#L21-L27) in Mikołaj Bojańczyk's *Transducers*). We adapted the term language from the book’s [Lean formalization](https://github.com/bojanczyk/transducer-book/tree/600e0da7657b11049a2e5a6ddfa6940023368cad/transducer-lean). The entire challenge fits in **126 lines**, including comments and blank lines. It imports only Lean's built-in `Init` and has **no external dependencies**.

## The challenge

In the challenge file, we define polyregular functions from binary words to binary words. Given two such programs `f` and `g`, we ask for a definition of a computable bound `horizon f g`. We also require a proof that if the programs agree on every word of length at most `horizon f g`, then they agree on **all** words.

```lean
def horizon (f g : Polyregular) : Nat := sorry

theorem eq_of_agree_to_horizon (f g : Polyregular)
    (agree : ∀ w : List Alphabet, w.length ≤ horizon f g → run f w = run g w) :
    run f = run g := sorry
```

The [solution](PolyregularEquivalenceDecidableSolved.lean) fills each `sorry` with a single call to a definition or theorem in [`Proof/CombinatorCompiler.lean`](Proof/CombinatorCompiler.lean).

## This repository’s contribution

**Credit for the decidability result goes to the authors of [VictorTaelin/polyregular-lean](https://github.com/VictorTaelin/polyregular-lean/tree/98ce848503b3b3ff7bdedc6eb031255165e49cb6).** We hope to increase confidence in the result by making the statement easy to audit and proving in Lean that it follows from [their theorem](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/General.lean#L14-L34).

Our technical contribution is a two-step translation from **combinator programs** to the formalism used in the original theorem. We translate each program into an [MSO interpretation](Proof/Origins/Interpretation.lean) and then into a [marked-tuple interpretation](Proof/MSO/Compile.lean). We prove in Lean that the translation preserves the output on every input.

**Our manual audit covered only the [challenge file](PolyregularEquivalenceDecidable.lean).** We relied on Lean to check both the original proof and our proof that the translation preserves outputs.

## Check the proof

On Linux with Git, [Elan](https://github.com/leanprover/elan) and [bubblewrap](https://github.com/containers/bubblewrap) installed, run [Lean’s comparator](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/) from the repository root.

```sh
lake comparator --paranoid
```

The [configuration](comparator.json) identifies `horizon` as the definition to fill and `eq_of_agree_to_horizon` as the theorem to prove. The comparator checks that the solution proves the challenge statement using only the permitted axioms (`propext`, `Classical.choice` and `Quot.sound`). The `--paranoid` flag also runs all five external checkers bundled with Lean 4.36.0. The two `sorry` warnings in the challenge are expected.

You also need to **check the computability of `horizon` manually**. In the [solution file](PolyregularEquivalenceDecidableSolved.lean), check that `horizon` is a plain `def` and that the file contains no `noncomputable` keyword. Alternatively, compile the solution to C and check that Lean generated a function body for `horizon`:

```sh
lake build PolyregularEquivalenceDecidableSolved:c
grep 'PolyregularChallenge_horizon(.*{' .lake/build/ir/PolyregularEquivalenceDecidableSolved.c
```

The second command should print the function signature followed by an opening brace. This checks code generation without running it.

## Dependencies

The solution has one external dependency, [VictorTaelin/polyregular-lean](https://github.com/VictorTaelin/polyregular-lean/tree/98ce848503b3b3ff7bdedc6eb031255165e49cb6). Lake fetches commit `98ce848` directly from GitHub, as pinned in [`lake-manifest.json`](lake-manifest.json).

The upstream proof uses Lean 4.34.0 and defines a function called [`recall`](https://github.com/VictorTaelin/polyregular-lean/blob/98ce848503b3b3ff7bdedc6eb031255165e49cb6/Tally.lean#L30). We use Lean 4.36.0 for `lake comparator`, and `recall` is a keyword in this version. Our [build script](Proof/Upstream.lean) quotes the name as `«recall»` in local copies of the five affected files. The original source files remain unchanged.

## Sources and scope

- **Term language.** The challenge follows *Transducers*, where [Definition C.5.3](https://mimuw.edu.pl/~bojan/books/transducer/14a-combinators/#definition-C.5.3) gives the regular terms and [Definition D.4.1](https://mimuw.edu.pl/~bojan/books/transducer/17a-higher-order/#definition-D.4.1) adds the operation that lists all prefix/suffix cuts. The corresponding Lean definitions are [`Ty`](https://github.com/bojanczyk/transducer-book/blob/600e0da7657b11049a2e5a6ddfa6940023368cad/transducer-lean/RequestProject/PartC/CombTypes.lean#L58-L71) and [`PolyTerm` with its evaluator](https://github.com/bojanczyk/transducer-book/blob/600e0da7657b11049a2e5a6ddfa6940023368cad/transducer-lean/RequestProject/PartD/PolyTerms.lean#L46-L111). Here `block` corresponds to the book formalization's `split`, `splits` lists all cuts, and `pref` uses an explicit finite group. The book is a reference. Its [Lean project](https://github.com/bojanczyk/transducer-book/blob/600e0da7657b11049a2e5a6ddfa6940023368cad/transducer-lean/lakefile.toml) uses Mathlib 4.28.0. For the earlier formulation of first-order and regular list functions, see [Definition 2.1](https://www.mimuw.edu.pl/~bojan/upload/conflicsBojanczykDK18.pdf#page=2) and [§6](https://www.mimuw.edu.pl/~bojan/upload/conflicsBojanczykDK18.pdf#page=9) of *Regular and First-Order List Functions*.
- **Proof idea.** For the encoding of typed values and the argument for regular list functions, see Bojańczyk, Daviaud and Krishna, [*Regular and First-Order List Functions*](https://www.mimuw.edu.pl/~bojan/upload/conflicsBojanczykDK18.pdf), §§4.2–4.3 and Theorem 6.1 (LICS 2018).
- **Scope.** To apply the theorem from [VictorTaelin/polyregular-lean](https://github.com/VictorTaelin/polyregular-lean/tree/98ce848503b3b3ff7bdedc6eb031255165e49cb6), we only need the translation from combinator programs to MSO interpretations.

## Use of AI

This work involved OpenAI's **Sol** and **Astra** models. The [original Lean proof](https://github.com/VictorTaelin/polyregular-lean/commit/98ce848503b3b3ff7bdedc6eb031255165e49cb6) is credited to Astra. We developed the translation in this repository with OpenAI Codex.

## License

The code in this repository is licensed under the [MIT License](LICENSE).
