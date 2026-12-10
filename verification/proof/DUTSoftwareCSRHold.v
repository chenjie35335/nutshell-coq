From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTSoftwareCSRBindings DUTSoftwareCSRTypes ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchWriteOwnerSignal RFWriteCone.
Module DUTSoftwareCSRHold.
Module B:=DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.
Module T:=DUTSoftwareCSRTypes.DUTSoftwareCSRTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac field:=apply T.field_type;cbn[T.fields List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma guard_clear k:is_zero(Store.acc 43804%num(A.lane_store view))=true ->is_zero(Store.acc(B.guard k)(A.lane_store view))=true.
Proof.
 move=>Clear. destruct k.
 - exact(Z.node_band_zero_left view 44020%num 43804%num 44025%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43999%num 43804%num 44004%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43932%num 43804%num 43937%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43986%num 43804%num 43991%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43813%num 43804%num 43818%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43855%num 43804%num 43859%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43993%num 43804%num 43997%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43965%num 43804%num 43970%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43939%num 43804%num 43944%num ltac:(member)Clear).
 - exact(Z.node_band_zero_left view 43834%num 43804%num 43839%num ltac:(member)Clear).
Qed.
Lemma mux_hold sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.statements ->
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 is_zero(Store.acc guard(A.lane_store view))=true ->
 Store.acc sink(A.lane_store view)=C.fit(Fuint 64)(Store.acc right(A.lane_store view)).
Proof.
 move=>Member TL TR Clear.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ sink _ (V.view_nodes view sink _ (B.pending _ Member))Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TL TR !RFWriteCone.RFWriteCone.value_ref Clear /= ?subnn ?zext0 in Value. exact Value.
Qed.
Theorem update_hold k:
 is_zero(Store.acc 43804%num(A.lane_store view))=true ->
 Store.acc(B.update k)(A.lane_store view)=C.fit(Fuint 64)(Store.acc(B.reg k)(A.lane_store view)).
Proof.
 move=>Clear.
 have TL:TE.vtyp(B.data k)(V.view_types view)=Fuint 64 by apply T.field_type;destruct k;cbn[B.data T.fields List.In];tauto.
 have TR:TE.vtyp(B.fallback k)(V.view_types view)=Fuint 64 by apply T.field_type;destruct k;cbn[B.fallback T.fields List.In];tauto.
 have Member:List.In(@Snode VarOrder.T(B.update k)(@Emux VarOrder.T(@Eref VarOrder.T(B.guard k))(@Eref VarOrder.T(B.data k))(@Eref VarOrder.T(B.fallback k))))B.statements.
 { destruct k;cbn[B.update B.guard B.data B.fallback B.statements List.In];tauto. }
 have Value:=mux_hold(B.update k)(B.guard k)(B.data k)(B.fallback k)Member TL TR(guard_clear k Clear).
 destruct k;try exact Value.
 have InnerClear:=Z.node_band_zero_left view 43959%num 43804%num 43963%num ltac:(member)Clear.
 have Inner:=mux_hold 43930%num 43959%num 43958%num 41887%num ltac:(cbn[B.statements List.In];tauto)ltac:(field)ltac:(field)InnerClear.
 change(Store.acc 41989%num(A.lane_store view)=C.fit(Fuint 64)(Store.acc 43930%num(A.lane_store view)))in Value.
 by rewrite Value Inner P.fit_idempotent.
Qed.
End Actual.
Print Assumptions update_hold.
End DUTSoftwareCSRHold.
