From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceRFActiveEffect ReferenceRFEventReads DUTRFSharedInitialization RFPendingEffect.
Module RFLedgerPhysicalValues.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition apply_effect p (e:ledger_event) (old:bits) : bits :=
 if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset p) (event_store e)) then
 if is_zero (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable p) (event_store e)) then LoCircuit.LoCircuit.fit (Fuint 64) old
 else if Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) (event_store e)==from_nat 5 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)
 then LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data p) (event_store e))
 else LoCircuit.LoCircuit.fit (Fuint 64) old
 else from_nat 64 0.
Definition replay p events := foldr (apply_effect p) (from_nat 64 0) events.
Theorem ledger_bank p choices k states tokens origin events :
 List.In p NutProof.DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 ledger_history choices k states tokens origin events ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) (LoCircuit.LoCircuit.current_values state)=replay p events.
Proof.
 move=> Member History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 t origin events v0 v1 History IH Evaluate].
 - destruct (NutProof.DUTRFSharedInitialization.DUTRFSharedInitialization.initial_lane_zero p choices initial_inputs initial Member Initialize)
 as [initial_state [InitialRoot [_ Zero]]].
 have [_ After]:=NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_declaration_frames p Member.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view
 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p) 64 (8145%num)
 (take (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
 (drop (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
 initial_state InitialRoot (NutProof.DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_declaration_split p Member) After
 (NutProof.DUTRFSharedFrameCertificates.DUTRFSharedFrameCertificates.lane_pending_frame p Member).
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split.
 + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 + rewrite Carry Zero. reflexivity.
 - destruct IH as [state [Root Old]].
 have Same:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
 { have Root0:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Root0. exact (Some_inj Root0). }
 subst state.
 exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split.
 + exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
 + rewrite (NutProof.DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices
 (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 Member).
 rewrite (NutProof.RFPendingEffect.RFPendingEffect.actual_next p v0 Member).
 change (NutProof.RFPendingEffect.RFPendingEffect.next_value p (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)=
 apply_effect p (LedgerEvent k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token t)) (replay p events)).
 rewrite -Old. reflexivity.
Qed.
Print Assumptions ledger_bank.
End RFLedgerPhysicalValues.
