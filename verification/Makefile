# Run from the repository root using make -C verification <target>.
TOOL := firrtl2coq
COQFLAGS := -w -all -Q $(TOOL)/lib/simplssrlib simplssrlib -Q $(TOOL)/lib/nbits nbits -R $(TOOL)/src firrtl -Q proof NutProof

.PHONY: tool export generate model local-proof proof-helpers original-alu original-lsu original-csr-id generated-proof check-generated require-complete

tool:
	cd $(TOOL) && coq_makefile -f _CoqProject -o Makefile
	$(MAKE) -C $(TOOL) -j4 src/Extract.vo src/LoFormalVerification.vo src/LoFormalExecutionFacts.vo src/LoFormalNodeEquations.vo src/LoFormalSnapshots.vo src/TestLoInactiveReset.vo src/TestLoCombinationalUndefined.vo src/TestLoFormalExpr.vo src/TestLoFormalCircuit.vo
	cd $(TOOL)/src/ocaml && dune build bin/main_lo.exe

export:
	cd .. && mill --no-server chiselModule.runMain top.EmitNutCoreCoq

generate:
	python3 scripts/generate.py

model:
	coqc $(COQFLAGS) proof/NutCoreModel.v

local-proof:
	coqc $(COQFLAGS) proof/LoExpressionFacts.v
	coqc $(COQFLAGS) proof/ALUEncodingCone.v

# Shared dependencies of the original endpoints, in import order. Run tool first.
proof-helpers: model
	coqc $(COQFLAGS) proof/LoExpressionFacts.v
	coqc $(COQFLAGS) proof/FastKeyCertificates.v
	coqc $(COQFLAGS) proof/NutCoreStatic.v
	coqc $(COQFLAGS) proof/LoInputKeys.v
	coqc $(COQFLAGS) proof/LoRunObservation.v
	coqc $(COQFLAGS) proof/LoRootInstances.v
	coqc $(COQFLAGS) proof/LoEvalInputs.v

# Requires the helper modules imported by OriginalALUAssertion to be compiled.
original-alu:
	coqc $(COQFLAGS) proof/OriginalALUAssertion.v
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.OriginalALUAssertion

# Requires the LSU cone/type certificates and shared execution lemmas.
original-lsu:
	coqc $(COQFLAGS) proof/OriginalLSUAssertion.v
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.OriginalLSUAssertion

# Requires the existing execution, initialization and x0 type helpers.
# Compile the CSR ID chain sequentially to limit peak memory consumption.
original-csr-id:
	coqc $(COQFLAGS) proof/CSRIdSemantics.v
	coqc $(COQFLAGS) proof/CSRIdBindings.v
	coqc $(COQFLAGS) proof/CSRIdConeBindings.v
	coqc $(COQFLAGS) proof/CSRIdInitial.v
	coqc $(COQFLAGS) proof/CSRIdEdge.v
	coqc $(COQFLAGS) proof/CSRIdObservation.v
	coqc $(COQFLAGS) proof/CSRIdHistory.v
	coqc $(COQFLAGS) proof/OriginalCSRIdAssertions.v
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.OriginalCSRIdAssertions

# Load proofs through the compiler, preserving the generated file's imports.
generated-proof:
	coqc $(COQFLAGS) -require NutProof.OriginalALUAssertion -require NutProof.OriginalLSUAssertion -require NutProof.OriginalX0Assertion -require NutProof.OriginalCSRIdAssertions NutCore.v

check-generated:
	python3 scripts/check-generated.py

# This gate deliberately fails until every original endpoint is discharged.
require-complete:
	python3 scripts/check-generated.py --require-complete
