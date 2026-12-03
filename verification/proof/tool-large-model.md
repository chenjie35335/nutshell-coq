# Large LoFIRRTL model elaboration stack overflow

Baseline: `firrtl2coq` branch `lyc-fix-prop`, commit `13b46e1`.

The initial compiler run reported a Coq stack overflow at the
definition `lo_module_0_stmts` (line 64035, a 1,523,991-character list literal).
The normalized observation is retained in `verification/reports/initial-model-failure.json`;
the live compiler log now records the corrected successful build.
Naming each statement did not bound the depth of its surrounding list: the
approximately 64,000-element literal still elaborated to deeply nested conses.

The Low exporter now emits statement and port lists in named blocks of at most
128 elements. The final list is a balanced tree of `++` over those blocks, with
logarithmic append-tree depth. Statement definitions, source order, IDs and
verification statements are not reordered. Empty lists remain empty.

The same patch emits Var IDs as `number%num` instead of `N.of_nat number`.
Both designate the same natural number in Coq's binary `N` type. Direct `N`
numerals (`%num` avoids MathComp's rebinding of `%N` to `nat`) avoid elaborating large unary intermediate naturals and the associated
`abstract-large-number` warnings; allocation order and integer values are
unchanged.

The independent executable `src/ocaml/test_large_lo/test_large_lo.ml` generates
a Low FIRRTL module crossing multiple block boundaries (531 nodes, 261 ports).
It checks emitted block structure, line bounds and binary IDs. With an output
path argument it also emits Coq regressions proving that the actual generated
statement/port IDs equal the original ordered intervals, plus a numeric-ID
equivalence regression. This checks the generator output rather than only a
handwritten concatenation identity.

The CLI additionally accepts `main_lo INPUT OUTPUT [IDMAP.tsv]`. The optional
sidecar lists `numeric_id<TAB>qualified_name`, sorted by ID. The normal
`emit_file` API remains unchanged; `emit_file_with_identifiers` returns the same
emitted model plus metadata. Calling the CLI with or without a sidecar produced
byte-identical Coq text on the observation fixture. This adds traceability only;
it does not change the generated circuit.

Validation (Coq 8.20.1 / OCaml 4.14.2):

```sh
dune build --root src/ocaml
dune runtest --root src/ocaml
src/ocaml/_build/default/test_large_lo/test_large_lo.exe /tmp/NutLargeModelTest2.v
coqc -w -all -Q lib/simplssrlib simplssrlib -Q lib/nbits nbits -R src firrtl /tmp/NutLargeModelTest2.v
```

All commands exited 0. The generated Coq regressions prove exact statement and
port sequence equality with the original flat lists, allocation/order intervals,
and binary numeral equality with `N.of_nat 65536`. The OCaml regression checks
specific preexisting ID allocations and sorted contiguous sidecar identities.
The historical exporter allocates node IDs while traversing the statement tail,
so increasing source node indices have decreasing IDs; the test intentionally
preserves that behavior rather than imposing a new allocation order.

A comparison against the baseline exporter on
`src/ocaml/test/fixtures/observation.lo.fir` confirmed that all non-list definition
lines (AST elements, properties and module declarations) are identical after
normalizing `N.of_nat n` to `n%num`. Only the list representation and numeric
notation differ. The full NutShell model recompilation is recorded separately
by the integration owner.


The first generated small regression (ordered IDs and numeric equivalence) also
passed recursive `coqchk -silent ... -Q /tmp '' NutLargeModelTest` with exit 0.
The final strengthened Test2 additionally checks exact AST sequence equality;
that version passed `coqc`, while its separate recursive audit is not claimed here.
