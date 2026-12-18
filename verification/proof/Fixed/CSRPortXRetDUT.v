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
From NutFixed Require Import CSRPortGateWords CSRPortIssueEnable CSRPortIllegal CSRPortAbsentNodes
 CSRPortPlainEnable CSRPortReturnActive.
Module CSRPortXRetDUT.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortReturnActive.CSRPortReturnActive.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition jump x n:=active x 76041%num=true /\ Store.acc 76037%num x=zeros 7 /\
 Store.acc 78898%num x=from_nat 12 n.
Lemma right_off x : size x = 1 -> run_binop Band 1 1 x [::false]=[::false].
Proof. by case:x=>[|[|][|a aa]]. Qed.
Lemma disabled missing (g:bits*bits*bits) : g.1.1=[::false] ->
 CSRPortIllegal.CSRPortIllegal.combine missing g=[::false].
Proof.
 destruct g as [[enable denied] killed]. cbn [fst].
 move=> E. rewrite /CSRPortIllegal.CSRPortIllegal.combine E.
 rewrite (right_off _ (one _)). exact (CSRPortPlainEnable.CSRPortPlainEnable.band _ (one _)).
Qed.
Lemma no_write x word : Store.acc 76037%num x=zeros 7 ->
 (CSRPortGateWords.CSRPortGateWords.controls x word).1.1=[::false].
Proof.
 move=> Op. change (run_binop Band 1 1 (run_binop Band 1 1
  (run_binop Band 1 1 (CSRPortPlainEnable.CSRPortPlainEnable.valid x)
    (run_binop (Bcomp Bneq) 7 1 (Store.acc 76037%num x) [::false]))
  (run_binop Bor 1 1 (CSRPortPlainEnable.CSRPortPlainEnable.nonsatp x)
    (CSRPortPlainEnable.CSRPortPlainEnable.mode x word))) [::true]=[::false]).
 have Z:run_binop (Bcomp Bneq) 7 1 (Store.acc 76037%num x) [::false]=[::false] by rewrite Op.
 rewrite Z (right_off _ (one _)) (CSRPortPlainEnable.CSRPortPlainEnable.band _ (one _)).
 reflexivity.
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma run n: jump s n -> ready s=true /\ active s 78525%num=false.
Proof.
 move=> [Live [Code Address]].
 have Q:Store.acc 75992%num s=[::false] :=
  f_equal (fun g:bits*bits*bits=>g.2) (CSRPortGateWords.CSRPortGateWords.actual snap).
 split;first by rewrite /ready Live Code Q.
 rewrite (CSRPortIllegal.CSRPortIllegal.actual snap) /CSRPortIllegal.CSRPortIllegal.flag
  (disabled _ _ (no_write _ _ Code)). reflexivity.
Qed.
Theorem mret:jump s 770 -> active s 78233%num=true /\ active s 78525%num=false.
Proof.
 move=> J. have [Ready Off]:=run _ J.
 split;last exact Off. by rewrite (a78233 snap) /selects Ready (proj2 (proj2 J)).
Qed.
Theorem sret:jump s 258 -> active s 78131%num=true /\ active s 78525%num=false.
Proof.
 move=> J. have [Ready Off]:=run _ J.
 split;last exact Off. by rewrite (a78131 snap) /selects Ready (proj2 (proj2 J)).
Qed.
End Snap.
Print Assumptions mret.
Print Assumptions sret.
End CSRPortXRetDUT.
