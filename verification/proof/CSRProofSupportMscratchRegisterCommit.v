From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRProofSupportMscratchBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchRegisterStep MscratchRegisterBindings.
Module CSRProofSupportMscratchRegisterCommit.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Theorem actual_reference_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 9683%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) then
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) else zeros 64.
Proof.
 have N10141:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10141%num _
 (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_54260 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 9 right;left;reflexivity)).
 have [T10141 V10141]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 10141%num _ N10141 Logic.eq_refl.
 change (TE.vtyp 10141%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64) in T10141.
 have N9835:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9835%num _
 (CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.pending lo_module_0_stmt_54261 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.statements;do 10 right;left;reflexivity)).
 have [T9835 V9835]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 9835%num _ N9835 Logic.eq_refl.
 change (TE.vtyp 9835%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 10141%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) in T9835.
 rewrite T10141 in T9835.
 have T9834:=CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.field_type view 9834%num (Fuint 64)
 ltac:(unfold CSRProofSupportMscratchBindings.CSRProofSupportMscratchBindings.fields;do 2 right;left;reflexivity).
 rewrite MscratchRegisterStep.MscratchRegisterStep.mscratch_reference_next.
 unfold MscratchRegisterBindings.MscratchRegisterBindings.mscratch_reference_driver_body.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T 8902%num) (@Eref VarOrder.T 9835%num) (@Eref VarOrder.T 9834%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) T9835 T9834).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 case Reset:(is_zero(Store.acc 8902%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - reflexivity.
 - cbn [LoFirrtl.type_of_fexpr] in V9835. rewrite T10141 in V9835.
   change (Store.acc 10141%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64) in V10141.
   change (Store.acc 9835%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 10141%num (ActualRegisterLane.ActualRegisterLane.lane_store view))) in V9835.
   rewrite V9835 V10141. reflexivity.
Qed.
Print Assumptions actual_reference_next.
End CSRProofSupportMscratchRegisterCommit.
