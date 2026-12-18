From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortLocal CSRZero.
From NutFixed Require Import CSRPortIssueEnable.
From NutFixed Require Import RFPortJointCatalog CSRPortOpcode CSRPortGateWords CSRPortIllegal CSRPortAbsentNodes.
Module RFJointExtraDenied.
Import CheckerRows.CheckerRows CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode RFJointCatalog.
Definition unequal b:=run_binop (Bcomp Bneq) 12 9 b (literal 9 (from_nat 9 384)).
Definition missing b:=CSRPortAbsentNodes.CSRPortAbsentNodes.absent b && (unequal b==[::true]).
Lemma ready:all missing extra.
Proof. vm_compute;reflexivity. Qed.
Lemma enabled f:run_binop (Bcomp Bneq) 7 1 (from_nat 7 (f3 f)) (literal 1 (from_nat 1 0))=[::true].
Proof. by destruct f. Qed.
Lemma affirm a b:run_binop Bor 1 1 [::true] (run_binop Bor 1 1 a b)=[::true].
Proof.
 have W : size (run_binop Bor 1 1 a b) = 1 by unfold run_binop;rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 move: W. generalize (run_binop Bor 1 1 a b).
 move=> [|u [|v t]];try discriminate. by destruct u.
Qed.
Local Opaque lo_module_0_stmts C.type_env C.pending C.reg_ids S.table TE.vtyp extra.
Theorem asserted s word f:
 Store.acc 8367%num s=from_nat 3 3 -> Store.acc 8409%num s=[::true] ->
 Store.acc 8351%num s=[::false] -> Store.acc 76037%num s=from_nat 7 (f3 f) ->
 Store.acc 78898%num s \in extra ->
 CSRPortIllegal.CSRPortIllegal.flag s word=true.
Proof.
 move=> Unit Valid Flush Code In.
 have /andP[Absent /eqP Diff]:=elimT allP ready _ In.
 unfold unequal in Diff.
 rewrite /CSRPortIllegal.CSRPortIllegal.flag /CSRPortGateWords.CSRPortGateWords.controls
    Unit Valid Flush Code Diff (enabled f) affirm Absent.
 rewrite /CSRPortIllegal.CSRPortIllegal.combine affirm. reflexivity.
Qed.
Print Assumptions asserted.
End RFJointExtraDenied.
