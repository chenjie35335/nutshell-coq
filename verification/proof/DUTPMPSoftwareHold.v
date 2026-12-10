From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel.
From NutProof Require FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ActualSelectedNodeEquations DUTPMPFieldTypeSound DUTPMPHoldBindings CSRSoftwareWriteBaseZero ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchWriteOwnerSignal NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes RFWriteCone.
Module DUTPMPSoftwareHold.
Module B:=DUTPMPHoldBindings.DUTPMPHoldBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) id typ:
 List.In(id,typ)B.fields ->TE.vtyp id(V.view_types view)=typ.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(V.view_types view)B.frontier.
 { apply List.Forall_forall. move=>[key value]In.
   apply(A.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct.
     move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.initial_frontier In)=>Found. exact Found.
   - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.frame_frontier In). }
 have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node B.type_nodes=true by reflexivity.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.type_nodes Tags B.type_pending.
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)B.type_nodes Facts.
 have Type64:typ=Fuint 64.
 { cbn[B.fields List.In]in Member. intuition congruence. }
 subst typ.
 have Mapped:List.In id(map fst B.fields).
 { change(List.In(fst(id,Fuint 64))(map fst B.fields)). apply List.in_map. exact Member. }
 exact(DUTPMPFieldTypeSound.DUTPMPFieldTypeSound.fields_sound(V.view_types view)Front Types id Mapped).
Qed.
Lemma guard_clear {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) k:
 is_zero(Store.acc 43804%num(A.lane_store view))=true ->is_zero(Store.acc(B.guard k)(A.lane_store view))=true.
Proof.
 move=>Clear. destruct k.
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43917%num 43804%num 43922%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43848%num 43804%num 43853%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44013%num 43804%num 44018%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43875%num 43804%num 43880%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43861%num 43804%num 43866%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44006%num 43804%num 44011%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43841%num 43804%num 43846%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43806%num 43804%num 43811%num ltac:(apply B.member_pending;cbn[B.statements List.In];tauto)Clear).
Qed.
Theorem update_hold {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states) k:
 (is_zero(Store.acc 41543%num(A.lane_store view))=true \/Store.acc 41539%num(A.lane_store view)=from_nat 7 0) ->
 Store.acc(B.update k)(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(B.reg k)(A.lane_store view)).
Proof.
 move=>Nonwrite.
 have Clear:=guard_clear view k(CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path view Nonwrite).
 have Left:=field_type view(B.data k)(Fuint 64) ltac:(destruct k;cbn[B.data B.fields List.In];tauto).
 have Right:=field_type view(B.reg k)(Fuint 64) ltac:(destruct k;cbn[B.reg B.fields List.In];tauto).
 have Node:=V.view_nodes view(B.update k)
  (@Emux VarOrder.T(@Eref VarOrder.T(B.guard k))(@Eref VarOrder.T(B.data k))(@Eref VarOrder.T(B.reg k)))
  ltac:(apply B.member_pending;destruct k;cbn[B.update B.guard B.data B.reg B.statements List.In];tauto).
 have[_ Value]:=P.node_legacy choices phase[::]_ _(B.update k)_ Node(erefl true).
 rewrite RFWriteCone.RFWriteCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !RFWriteCone.RFWriteCone.value_ref Clear /= ?subnn ?zext0 in Value.
 exact Value.
Qed.
End DUTPMPSoftwareHold.
Print Assumptions DUTPMPSoftwareHold.update_hold.
