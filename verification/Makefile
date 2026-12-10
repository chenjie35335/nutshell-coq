# Run from the repository root using make -C verification <target>.
TOOL := firrtl2coq
JOBS ?= 32
ENDPOINTS ?= OriginalALUAssertion OriginalLSUAssertion OriginalX0Assertion OriginalCSRIdAssertions OriginalTLBLevelZeroAssertion
.DEFAULT_GOAL := tool
COQFLAGS := -w -all -Q $(TOOL)/lib/simplssrlib simplssrlib -Q $(TOOL)/lib/nbits nbits -R $(TOOL)/src firrtl -Q proof NutProof

# Build only the dependency closure of the original proved endpoints.
.PHONY: original-endpoints
original-endpoints:
	coq_makefile $(filter-out -w -all,$(COQFLAGS)) $(wildcard proof/*.v proof/checkpoints/*.v) -o Makefile.proofs
	$(MAKE) -f Makefile.proofs -B .Makefile.proofs.d
	ulimit -s 262144 && $(MAKE) -f Makefile.proofs -j$(JOBS) $(addprefix proof/,$(addsuffix .vo,$(ENDPOINTS)))

# Restore the checked initial-execution prefix and its checkpoint dependencies.
.PHONY: execution-prefix
execution-prefix:
	ulimit -s 262144 && $(MAKE) original-endpoints ENDPOINTS=NutCoreCheckedExecutionPrefix

# Build the bridges needed to consume a completed initialization checkpoint.
.PHONY: execution-completion
execution-completion:
	ulimit -s 262144 && $(MAKE) original-endpoints ENDPOINTS="NutCoreExecutionCompletion NutCoreStaticGuards CheckpointTerminal"

# Local misa obligations only; this does not prove original assertion 44.
.PHONY: misa-local
misa-local:
	$(MAKE) original-endpoints ENDPOINTS="MisaInitialEdgeValues MisaRegisterStep MisaWriteMaskNode MisaUpdatePositions"
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.MisaInitialEdgeValues NutProof.MisaRegisterStep NutProof.MisaWriteMaskNode NutProof.MisaUpdatePositions

# Conditional mtval contracts only; original assertion 31 remains open.
.PHONY: mtval-local
mtval-local:
	$(MAKE) original-endpoints ENDPOINTS="ReferenceMtvalCandidateCone ReferenceLDFormalCandidate MtvalRegisterHistory"
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.ReferenceMtvalCandidateCone NutProof.ReferenceLDFormalCandidate NutProof.MtvalRegisterHistory

.PHONY: tool export generate model local-proof proof-helpers original-alu original-lsu original-csr-id generated-proof check-generated require-complete

tool:
	cd $(TOOL) && coq_makefile -f _CoqProject src/LoFormalNodeEquations.v src/LoFormalSnapshots.v -o Makefile
	$(MAKE) -C $(TOOL) -B .Makefile.d
	$(MAKE) -C $(TOOL) -j$(JOBS) src/Extract.vo src/LoFormalVerification.vo src/LoFormalExecutionFacts.vo src/LoFormalNodeEquations.vo src/LoFormalSnapshots.vo src/TestLoInactiveReset.vo src/TestLoCombinationalUndefined.vo src/TestLoFormalExpr.vo src/TestLoFormalCircuit.vo
	cd $(TOOL)/src/ocaml && dune build -j $(JOBS) bin/main_lo.exe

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

# Build the CSR ID dependency closure, then check it recursively.
original-csr-id:
	$(MAKE) original-endpoints ENDPOINTS=OriginalCSRIdAssertions
	coqchk -silent $(filter-out -w -all,$(COQFLAGS)) NutProof.OriginalCSRIdAssertions

# Load proofs through the compiler, preserving the generated file's imports.
generated-proof:
	coqc $(COQFLAGS) -require NutProof.OriginalALUAssertion -require NutProof.OriginalLSUAssertion -require NutProof.OriginalX0Assertion -require NutProof.OriginalCSRIdAssertions -require NutProof.OriginalTLBLevelZeroAssertion NutCore.v

check-generated:
	python3 scripts/check-generated.py

# This gate deliberately fails until every original endpoint is discharged.
require-complete:
	python3 scripts/check-generated.py --require-complete
