From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceMTrapCSRBindings MscratchWriteOwnerSignal ParameterizedRFTransitionCone
 MscratchWriteOwnerZero UIntResetReferenceMuxZero UIntResetMuxZero RFInitializationBase MscratchHistoryFrames.
From NutProof Require IMCExceptionTrapRetiming IMCExceptionReferenceTVal.
Module IMCExceptionSavedReset.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem seed_zero k:is_zero(Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.seed k)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. destruct k;cbn[ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.seed].
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10134%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10134%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10134%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 9821%num 10134%num ltac:(member) Zero).
 - have[_ Constant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 10133%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10133%num(@Econst VarOrder.T(Fuint 64)(zeros 64))ltac:(member))Logic.eq_refl.
   have Zero:is_zero(Store.acc 10133%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Constant ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal;apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit;exact(zeros_is_zero 64).
   exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 9819%num 10133%num ltac:(member) Zero).
Qed.
Theorem machine_reset k :
 is_zero (Store.acc 8902%num (lane_store view))=false ->
 Store.acc (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)
   (LoCircuit.LoCircuit.next_registers (view_state view))=zeros 64.
Proof.
 move=>Hot.
 have[word[Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)64 8903%num(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_suffix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.is_reg k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_before k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.drive_after k).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k))(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)ltac:(destruct k;reflexivity))in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Zero:is_zero(LoCircuit.LoCircuit.value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { apply UIntResetReferenceMuxZero.UIntResetReferenceMuxZero.value_zero_on_clear;first exact(seed_zero k).
   move=>Clear. rewrite Hot in Clear. discriminate Clear. }
 have FitZero:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 64)_ Zero.
 have Width:size(LoCircuit.LoCircuit.fit(Fuint 64)(LoCircuit.LoCircuit.value(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.driver k)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)))= 64 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Result:=is_zero_zeros FitZero. rewrite Width in Result. exact(Logic.eq_trans Saved Result).
Qed.
Theorem reference_reset tag :
 is_zero (Store.acc 8902%num (lane_store view))=false ->
 Store.acc (rreg tag) (LoCircuit.LoCircuit.next_registers (view_state view))=zeros 64.
Proof.
 move=>Hot. destruct tag as [k|k].
 - exact(machine_reset k Hot).
 - have [S M]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset view Hot.
   destruct k;[exact S|exact M].
Qed.

Lemma reset_driver dst payload :
 is_zero (Store.acc 41544%num (lane_store view))=false ->
 (exists word, LoFormalExpr.LoFormalExpr.formal_value choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody dst)
   (@Emux VarOrder.T (@Eref VarOrder.T 41544%num) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T payload))
   (lane_store view) (view_types view)=Some word /\
   Store.acc dst (LoCircuit.LoCircuit.next_registers (view_state view))=LoCircuit.LoCircuit.fit (Fuint 64) word) ->
 Store.acc dst (LoCircuit.LoCircuit.next_registers (view_state view))=zeros 64.
Proof.
 move=>Hot [word [Value Next]].
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Emux VarOrder.T (@Eref VarOrder.T 41544%num) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T payload)) choices phase [::]
    (LoFormalExpr.LoFormalExpr.ConnectionBody dst) (lane_store view) (view_types view)
    Logic.eq_refl) in Value.
 injection Value as Same. rewrite -Same in Next.
 have Zero:is_zero (LoCircuit.LoCircuit.value
   (@Emux VarOrder.T (@Eref VarOrder.T 41544%num) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T payload))
   (lane_store view) (view_types view))=true.
 { apply UIntResetMuxZero.UIntResetMuxZero.value_zero_on_clear;first reflexivity.
   move=>Clear. rewrite Hot in Clear. discriminate Clear. }
 have Z:=is_zero_zeros (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit (Fuint 64) _ Zero).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low in Z.
 by rewrite Next ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
Qed.
Theorem dut_reset tag :
 is_zero (Store.acc 41544%num (lane_store view))=false ->
 Store.acc (dreg tag false) (LoCircuit.LoCircuit.next_registers (view_state view))=zeros 64.
Proof.
 move=>Hot. destruct tag as [k|k].
 - exact(reset_driver _ (DUTMTrapCSRBindings.DUTMTrapCSRBindings.update k) Hot
       (lane_driver_value view (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k false) 64 41545%num
         (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k false)
         (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_prefix k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_suffix k false)
         (DUTMTrapCSRBindings.DUTMTrapCSRBindings.driver k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_split k false)
         (DUTMTrapCSRBindings.DUTMTrapCSRBindings.is_reg k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_before k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k false) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.drive_after k false))).
 - exact(reset_driver _ (DUTTValCSRBindings.DUTTValCSRBindings.update k) Hot
       (lane_driver_value view (DUTTValCSRBindings.DUTTValCSRBindings.target k false) 64 41545%num
         (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k false) (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k false)
         (DUTTValCSRBindings.DUTTValCSRBindings.drive_prefix k false) (DUTTValCSRBindings.DUTTValCSRBindings.drive_suffix k false)
         (DUTTValCSRBindings.DUTTValCSRBindings.driver k false) (DUTTValCSRBindings.DUTTValCSRBindings.decl_split k false) (DUTTValCSRBindings.DUTTValCSRBindings.drive_split k false)
         (DUTTValCSRBindings.DUTTValCSRBindings.is_reg k false) (DUTTValCSRBindings.DUTTValCSRBindings.decl_before k false) (DUTTValCSRBindings.DUTTValCSRBindings.decl_after k false) (DUTTValCSRBindings.DUTTValCSRBindings.drive_after k false))).
Qed.
End Actual.

Section First.
Context {choices} {reset_inputs:seq (VarOrder.T*bits)} {initial phase inputs states}
 (first:edge_view choices phase initial inputs states).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
  1 [::lo_module_0] 0%num [::] [::] reset_inputs true=Some initial.
Lemma initial_dut tag delay :
 Store.acc (dreg tag delay) (lane_store first)=zeros 64.
Proof.
 have Frame:=MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ (known tag delay).
 destruct tag as [k|k].
 - have [state [Root [_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
      choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] reset_inputs initial
      lo_module_0_ports lo_module_0_stmts (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay) 64 41545%num
      (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)
      Logic.eq_refl (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay) Frame Init.
   exact(Logic.eq_trans (lane_current_carry first (DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay) 64 41545%num
      (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)
      state Root (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay) (DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay) Frame) Next).
 - have [state [Root [_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
      choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] reset_inputs initial
      lo_module_0_ports lo_module_0_stmts (DUTTValCSRBindings.DUTTValCSRBindings.target k delay) 64 41545%num
      (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay) (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)
      Logic.eq_refl (DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay) (DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay) Frame Init.
   exact(Logic.eq_trans (lane_current_carry first (DUTTValCSRBindings.DUTTValCSRBindings.target k delay) 64 41545%num
      (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay) (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)
      state Root (DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay) (DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay) Frame) Next).
Qed.
Theorem paired_first tag :
 is_zero (Store.acc 8902%num (lane_store first))=false ->
 paired tag (lane_store first) (LoCircuit.LoCircuit.next_registers (view_state first)).
Proof. move=>Hot. by rewrite /paired initial_dut (reference_reset first tag Hot). Qed.
End First.
End IMCExceptionSavedReset.
