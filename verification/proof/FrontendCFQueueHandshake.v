From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTFrontendPipelineInputRoute DUTFrontendPipelineFields DUTFrontendSecondLaneDisabled DUTQueuePointerCanonicalStep DUTQueueHeadActual DUTQueueControlWires ReferenceRFActiveEffectBindings EffectiveWriteIntent.
Module FrontendCFQueueHandshake.






Lemma ready_nonregister: ~~(46404%num \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma ready_pending:List.In lo_module_0_stmt_15720(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(122,104)Logic.eq_refl).
 - exact ready_nonregister.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma same_input_valid:
 Store.acc 46711%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 2223%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have C0:=NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference view 46484%num 46314%num 1 ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements List.In];tauto)ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto).
 have C1:=NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference view 48391%num 46484%num 1 ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements List.In];tauto)ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto).
 have C2:=NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference view 48505%num 48391%num 1 ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements List.In];tauto)ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto).
 have C3:=NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference view 46711%num 48505%num 1 ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements List.In];tauto)ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto).
 have C4:=NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.reference view 2223%num 46711%num 1 ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.statements List.In];tauto)ltac:(cbn[NutProof.DUTFrontendPipelineInputRoute.DUTFrontendPipelineInputRoute.typed_fields List.In];tauto).
 by rewrite C4 C3 C2 C1 C0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem actual_fire_equals_enqueue
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)):
 Store.acc 47257%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 2225%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have[v0[v1[r0[r1[flush[Input[Enqueue Rest]]]]]]]:=DUTQueuePointerCanonicalStep.DUTQueuePointerCanonicalStep.actual_control choices phase previous inputs states view facts.
 set available:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow(to_nat(Store.acc 314%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(to_nat(Store.acc 312%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 have Valid:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2223%num(Fuint 1)[::v0]Input ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Ready:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 1332%num(Fuint 1)[::available|| ~~v0]Input ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Second:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2221%num(Fuint 1)[::v1]Input ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier List.In];tauto).
 have Gate:=DUTQueueHeadActual.DUTQueueHeadActual.field_fact _ _ _ 2225%num(Fuint 1)[::available&&(v0||v1)]Enqueue ltac:(cbn[DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets List.In];tauto).
 have Off:=DUTFrontendSecondLaneDisabled.DUTFrontendSecondLaneDisabled.actual_output_valid_false view.
 rewrite(proj2 Second)in Off. have V1:v1=false by injection Off.
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46404%num 1332%num 1 ready_pending ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Left:Store.acc 46404%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::available|| ~~v0].
 { rewrite Alias(proj2 Ready). by destruct available,v0. }
 have Right:Store.acc 46711%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::v0] by rewrite same_input_valid(proj2 Valid).
 have Fire:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 47257%num 46404%num 46711%num(available|| ~~v0)v0 ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.statement_pending;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.statements List.In];tauto)ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto)ltac:(apply NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[NutProof.DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto)Left Right.
 rewrite Fire(proj2 Gate)V1. by destruct available,v0.
Qed.
End Actual.
Print Assumptions actual_fire_equals_enqueue.
End FrontendCFQueueHandshake.
