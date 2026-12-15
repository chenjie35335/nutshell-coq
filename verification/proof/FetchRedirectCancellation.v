From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueFields DUTFrontendPipelineFields DUTIBFControlFields ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineHistory DUTFrontendPipelineWitness FetchQueueFIFOOrder FetchQueueOriginState FetchQueueRingAlgebra.
Module FetchRedirectCancellation.





Definition control_equation_positions := [::9593;15767;15637].
Definition control_equation_statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_9593;lo_module_0_stmt_15767;lo_module_0_stmt_15637].
Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_equation_filter Member).
Qed.

Local Opaque firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac pending:=apply control_equation_pending;cbn[control_equation_statements List.In];tauto.
Theorem actual_flushes {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))] /\
 Store.acc 47254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))] /\
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have[_ Payload]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 51585%num _
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(74,31)51585%num(@Emux VarOrder.T(@Eref VarOrder.T 46584%num)(@Econst VarOrder.T(Fuint 4)[::true;true;true;true])(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true))(erefl true).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Payload.
 cbn[LoFirrtl.type_of_fexpr]in Payload.
 have Source:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46599%num 51585%num 4 ltac:(pending)
 ltac:(apply DUTFrontendPipelineFields.DUTFrontendPipelineFields.field_type;cbn[DUTFrontendPipelineFields.DUTFrontendPipelineFields.typed_fields List.In];tauto).
 have Q:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46316%num 46315%num 1 ltac:(pending)
 ltac:(apply FetchQueueFields.FetchQueueFields.field_type;cbn[FetchQueueFields.FetchQueueFields.typed_fields List.In];tauto).
 have I:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46488%num 46487%num 1 ltac:(pending)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have E0:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 46315%num 46599%num 0 0(116,9)(erefl _)(erefl true).
 have E1:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 47254%num 46599%num 1 1(116,11)(erefl _)(erefl true).
 have E2:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 46487%num 46599%num 1 1(116,96)(erefl _)(erefl true).
 rewrite Q I E0 E1 E2 Source Payload.
 case Gate:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));split;first reflexivity;split;reflexivity.
Qed.
Theorem redirect_cancels_frontend {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k entry:
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)entry=None.
Proof.
 move=>Redirect. have Flush:=proj1(proj2(actual_flushes view)).
 unfold DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.advance.
 rewrite Flush Redirect /= ?andbF. reflexivity.
Qed.
Theorem capture_redirect_clear choices id store:
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->
 is_zero(Store.acc 46584%num store)=true.
Proof.
 move=>[previous[inputs[states[entry[view[History[Same[Reset[Flush Capture]]]]]]]]].
 subst store. have Actual:=proj1(proj2(actual_flushes view)).
 rewrite Actual in Flush.
 case Gate:(is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 rewrite ?Gate in Flush. discriminate Flush.
Qed.
Theorem redirect_empties_ring {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)Predicate source:
 FetchQueueOriginState.FetchQueueOriginState.good Predicate previous source ->
 is_zero(Store.acc 46584%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 47263%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 /\
 Store.acc 47261%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2 0 /\
 Store.acc 47259%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Good Redirect.
 have[head[tail[maybe[valid[ready[reset[flush Facts]]]]]]]:=FetchQueueFIFOOrder.FetchQueueFIFOOrder.actual_step_order view Predicate source Good.
 destruct Facts as[HeadBound[TailBound[Head[Tail[Enq[Reset[Flush[NextHead[NextTail[NextFull Order]]]]]]]]]].
 have Actual:=proj1(actual_flushes view). rewrite Actual Redirect in Flush.
 inversion Flush;subst flush.
 destruct reset;exact(conj NextHead(conj NextTail NextFull)).
Qed.
Print Assumptions actual_flushes.
Print Assumptions redirect_cancels_frontend.
Print Assumptions capture_redirect_clear.
Print Assumptions redirect_empties_ring.
End FetchRedirectCancellation.
