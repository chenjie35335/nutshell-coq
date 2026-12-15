From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTSoftwareCSRBindings DUTSoftwareCSRTypes ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchWriteOwnerSignal RFWriteCone.
Module DUTSoftwareCSRHold.







Ltac member:=apply NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.pending;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.statements List.In];tauto.
Ltac field:=apply NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type;cbn[NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma guard_clear k:is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.guard k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Clear. destruct k.
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44020%num 43804%num 44025%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43999%num 43804%num 44004%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43932%num 43804%num 43937%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43986%num 43804%num 43991%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43813%num 43804%num 43818%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43855%num 43804%num 43859%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43993%num 43804%num 43997%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43965%num 43804%num 43970%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43939%num 43804%num 43944%num ltac:(member)Clear).
 - exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43834%num 43804%num 43839%num ltac:(member)Clear).
Qed.
Lemma mux_hold sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.statements ->
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Member TL TR Clear.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ sink _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.pending _ Member))Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TL TR !RFWriteCone.RFWriteCone.value_ref Clear /= ?subnn ?zext0 in Value. exact Value.
Qed.
Theorem update_hold k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Clear.
 have TL:TE.vtyp(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.data k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type;destruct k;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.data NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto.
 have TR:TE.vtyp(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.fallback k)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by apply NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.field_type;destruct k;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.fallback NutProof.DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.fields List.In];tauto.
 have Member:List.In(@Snode VarOrder.T(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update k)(@Emux VarOrder.T(@Eref VarOrder.T(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.guard k))(@Eref VarOrder.T(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.data k))(@Eref VarOrder.T(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.fallback k))))NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.statements.
 { destruct k;cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.guard NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.data NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.fallback NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.statements List.In];tauto. }
 have Value:=mux_hold(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.update k)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.guard k)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.data k)(NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.fallback k)Member TL TR(guard_clear k Clear).
 destruct k;try exact Value.
 have InnerClear:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43959%num 43804%num 43963%num ltac:(member)Clear.
 have Inner:=mux_hold 43930%num 43959%num 43958%num 41887%num ltac:(cbn[NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.statements List.In];tauto)ltac:(field)ltac:(field)InnerClear.
 change(Store.acc 41989%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 43930%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value.
 by rewrite Value Inner NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Print Assumptions update_hold.
End DUTSoftwareCSRHold.
