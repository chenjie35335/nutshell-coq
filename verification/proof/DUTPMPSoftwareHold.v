From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel.
From NutProof Require FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ActualSelectedNodeEquations DUTPMPFieldTypeSound DUTPMPHoldBindings CSRSoftwareWriteBaseZero ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchWriteOwnerSignal NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes RFWriteCone.
Module DUTPMPSoftwareHold.




Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ:
 List.In(id,typ)NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Front:TypeFlowCertificates.frontier_type_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frontier.
 { apply List.Forall_forall. move=>[key value]In.
   apply(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct.
     move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.initial_frontier In)=>Found. exact Found.
   - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.frame_frontier In). }
 have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes=true by reflexivity.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes Tags NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_pending.
 have Types:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.type_nodes Facts.
 have Type64:typ=Fuint 64.
 { cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields List.In]in Member. intuition congruence. }
 subst typ.
 have Mapped:List.In id(map fst NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields).
 { change(List.In(fst(id,Fuint 64))(map fst NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields)). apply List.in_map. exact Member. }
 exact(DUTPMPFieldTypeSound.DUTPMPFieldTypeSound.fields_sound(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Front Types id Mapped).
Qed.
Lemma guard_clear {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k:
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.guard k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Clear. destruct k.
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43917%num 43804%num 43922%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43848%num 43804%num 43853%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44013%num 43804%num 44018%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43875%num 43804%num 43880%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43861%num 43804%num 43866%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 44006%num 43804%num 44011%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43841%num 43804%num 43846%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
 - exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43806%num 43804%num 43811%num ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto)Clear).
Qed.
Theorem update_hold {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) k:
 (is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true \/Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0) ->
 Store.acc(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.update k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.reg k)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Nonwrite.
 have Clear:=guard_clear view k(CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path view Nonwrite).
 have Left:=field_type view(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.data k)(Fuint 64) ltac:(destruct k;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.data NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields List.In];tauto).
 have Right:=field_type view(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.reg k)(Fuint 64) ltac:(destruct k;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.reg NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.fields List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.update k)
  (@Emux VarOrder.T(@Eref VarOrder.T(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.guard k))(@Eref VarOrder.T(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.data k))(@Eref VarOrder.T(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.reg k)))
  ltac:(apply NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.member_pending;destruct k;cbn[NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.update NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.guard NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.data NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.reg NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.statements List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _(NutProof.DUTPMPHoldBindings.DUTPMPHoldBindings.update k)_ Node(erefl true).
 rewrite RFWriteCone.RFWriteCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !RFWriteCone.RFWriteCone.value_ref Clear /= ?subnn ?zext0 in Value.
 exact Value.
Qed.
End DUTPMPSoftwareHold.
Print Assumptions DUTPMPSoftwareHold.update_hold.
