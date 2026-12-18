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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates CSRPortResetType.
From NutFixed Require Import CSRPortResetFacts CSRPortModeTime CSRPortEntryRegister
 RFPortJointPC RFPortObservation CSRPortPCObserved CSRPortPCPulse CSRPortPCFIFO.
Module CSRPortPCClock.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortEntryRegister.CSRPortEntryRegister
 CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma reset {choices phase prev i nextStates} (v:edge_view choices phase prev i nextStates)
 inputs result xs rest:
 generated_lo_run choices inputs=Some result ->
 samples inputs=cat xs (i::rest) ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev i false=Some nextStates ->
 Store.acc 2%num (lane_store v)=[:: size xs==0].
Proof.
 move=> Run Split Eval.
 have [Bound [At _]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Split.
 have Lookup:C.lookup 2%num i=Some [::size xs==0].
 { rewrite At. exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound). }
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
    prev i false nextStates lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 rewrite (ActualResetInputWidth.actual_input v 2%num (or_introl Logic.eq_refl)).
 exact (ActualResetInputWidth.input_store_lookup _ Unique _ _ Lookup).
Qed.
Lemma initial_bit {choices phase start i states} (v:edge_view choices phase start i states) sample:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some start ->
 Store.acc 7680%num (lane_store v)=[::false].
Proof.
 move=> Init. have [st [At [_ Zero]]]:=CSRPortEntryCold.initial choices _ _ Entry Init.
 exact (Logic.eq_trans (carry v Entry _ At) Zero).
Qed.
Lemma width_entry choices init start xs prev past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs prev past ->
 forall phase i states (v:edge_view choices phase prev i states),
 size (Store.acc 7680%num (lane_store v))= 1.
Proof.
 move=> Init Log. destruct Log as [|p older old0 j prev st Tail Eval Root].
 - move=> phase i states v. by rewrite (initial_bit v _ Init).
 move=> phase i states v. have [w _]:=successful_edge_view _ _ _ _ _ Eval.
 change (size (Store.acc (reg Entry) (lane_store v))= 1).
 rewrite (carry v Entry _ (view_root w)) (next w Entry) fit_uint_low size_low. reflexivity.
Qed.
Lemma first {choices phase prev i nextStates} (v:edge_view choices phase prev i nextStates)
 inputs result xs rest start past :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs prev past ->
 samples inputs=cat xs (i::rest) ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev i false=Some nextStates ->
 cold (lane_store v)=true ->
 past=[::] /\ CSRPortPCPulse.CSRPortPCPulse.fires (lane_store v)=false.
Proof.
 move=> Run Init Log Split Eval.
 rewrite /cold (reset v _ _ _ _ Run Split Eval).
 destruct Log as [|p older old0 j prev st Tail Eval0 Root].
 - move=> _. exact (conj Logic.eq_refl (CSRPortPCObserved.CSRPortPCObserved.idle v _ Init)).
 by rewrite size_rcons.
Qed.
Print Assumptions first.
Print Assumptions width_entry.
End CSRPortPCClock.
