From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
Module CSRPortCandidate.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommit.EventPortCommit CSRPortDecode.CSRPortDecode.
Definition front unit valid flush :=
 let unitCSR := run_binop (Bcomp Beq) 3 2 unit (literal 2 (from_nat 2 3)) in
 let can := run_binop Band 1 1 unitCSR valid in
 let live := run_binop (Bcomp Beq) 1 1 flush (literal 1 (from_nat 1 0)) in
 C.fit (Fuint 1) (C.fit (Fuint 1) (run_binop Band 1 1 can live)).
Definition candidate s :=
 run_binop Band 1 1 (front (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s))
  (run_binop (Bcomp Bneq) 7 1 (Store.acc 76025%num s) (literal 1 (from_nat 1 0))).
Lemma ready u v f : size u = 3 -> size v = 1 -> size f = 1 ->
 is_zero (front u v f) = false ->
 u = from_nat 3 3 /\ v = [::true] /\ f = [::false].
Proof.
 destruct u as [|a [|b [|c [|d tl]]]];try discriminate.
 destruct v as [|p [|q vl]];try discriminate.
 destruct f as [|r [|s fl]];try discriminate.
 move=> _ _ _. destruct a,b,c,p,r;try discriminate. by repeat split.
Qed.
Lemma unit_route : chain S.table S.base CheckerWiring.regs 3 8367%num 7596%num [::94073].
Proof. vm_compute. reflexivity. Qed.
Lemma op_route : chain S.table S.base CheckerWiring.regs 7 76025%num 8366%num [::23536].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem decode : is_zero (candidate s) = false ->
 Store.acc 8367%num s = from_nat 3 3 /\ Store.acc 8409%num s = [::true] /\
 Store.acc 8351%num s = [::false] /\ Store.acc 8366%num s <> zeros 7.
Proof.
 move=> H.
 have U:size (Store.acc 8367%num s) = 3 by rewrite (path_value snap _ _ _ _ unit_route) fit_uint_low size_low.
 have V:size (Store.acc 8409%num s) = 1 by rewrite (path_value snap _ _ _ _ entry) fit_uint_low size_low.
 have F:size (Store.acc 8351%num s) = 1 by rewrite (path_value snap _ _ _ _ flush) fit_uint_low size_low.
 have [A [B D]]:=ready _ _ _ U V F (first_active (Fuint 1) (Fuint 1)
   (front (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s))
   (run_binop (Bcomp Bneq) 7 1 (Store.acc 76025%num s) (literal 1 (from_nat 1 0)))
   (unfit (Fuint 1) _ H)).
 split;first exact A. split;first exact B. split;first exact D.
 move=> Zero. rewrite /candidate A B D (path_value snap _ _ _ _ op_route) Zero in H. discriminate.
Qed.
End Runtime.
Print Assumptions decode.
End CSRPortCandidate.
