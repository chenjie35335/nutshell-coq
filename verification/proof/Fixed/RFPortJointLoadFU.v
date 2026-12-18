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
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderOverride CSRPortDecoderFault RFPortLoadHistoryPattern RFPortLoadReference.
From NutFixed Require Import RFPortJointLoadFUClear RFPortLoadHistoryDecode.
Module RFJointLoadFU.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderOverride.CSRPortDecoderOverride.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma fields p f : RFLoadPattern.pattern f (Store.acc (word p) s) ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear p s ->
 decoded FunctionalUnit p s=from_nat 3 1 /\ decoded Op p s=from_nat 7 (ReferenceLoads.tag f).
Proof.
 move=> H Clear. split;last exact (proj2 (RFLoadDecode.overrides snap p f H Clear)).
 have [_ [U _]]:=RFLoadDecode.bases snap p f H.
 have [Ord _]:=RFJointLoadFUClear.normal snap p Clear.
 change (is_zero (Store.acc (uctl p) s)=true) in Ord.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have [_ E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref in E1. rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr] in E1. rewrite TU in E1.
 by rewrite (unit_value snap) E1 Ord U.
Qed.
End Runtime.
Print Assumptions fields.
End RFJointLoadFU.
