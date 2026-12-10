From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFInputTypes DUTIBFAlignedWords DUTIBFAlignedAssume ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics.
Module DUTIBFIdleSelection.
Definition fields : seq (VarOrder.T*fgtyp) := [::(51294%num,Fuint 2)].
Lemma initial_type : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frame : all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma state_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):TE.vtyp 51294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have /andP[Initial _]:=initial_type. have /andP[Outside _]:=type_frame.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view 51294%num(Fuint 2)Initial Outside). Qed.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (51552%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true])));(@Snode VarOrder.T (51551%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])));(@Snode VarOrder.T (51531%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51552%num)) (@Eref VarOrder.T (51551%num))));(@Snode VarOrder.T (51549%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])))].
Definition frontier := [::(51294%num,(Fuint 2,from_nat 2 0))].
Definition targets : seq (VarOrder.T*(fgtyp*bits)) := [::(51531%num,(Fuint 1,[::false]));(51549%num,(Fuint 1,[::true]))].
Lemma certificate : all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow frontier nodes))targets=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma actual_equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. unfold nodes.
 constructor;[exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,105) _ _ (erefl _)(erefl true))|].
 constructor;[exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,106) _ _ (erefl _)(erefl true))|].
 constructor;[exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,107) _ _ (erefl _)(erefl true))|].
 constructor;[exact(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,112) _ _ (erefl _)(erefl true))|].
 constructor. Qed.
Theorem actual_idle_flags {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 Store.acc 51531%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\ Store.acc 51549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. intro State.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)frontier.
 { constructor;[split;[exact(state_type view)|exact State]|constructor]. }
 have /andP[C0 /andP[C1 _]]:=certificate.
 have [_ V0]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound frontier nodes 51531%num(Fuint 1)[::false] choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontier(actual_equations view)C0.
 have [_ V1]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound frontier nodes 51549%num(Fuint 1)[::true] choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontier(actual_equations view)C1.
 exact(conj V0 V1). Qed.
Theorem original_idle_aligned {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) upper word :
 List.In word DUTIBFAlignedWords.DUTIBFAlignedWords.lines ->
 Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0 ->
 extract 2 0(Store.acc 46566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3(if upper then 4 else 0) ->
 lo_assume_frontend_assume_100 choices phase states.
Proof. move=> Member Word State Offset.
 have [Normal Idle]:=actual_idle_flags view State.
 have [ExtractType Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 51548%num 46566%num 2 0 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,113) _ _ (erefl _)(erefl true)).
 have OldType:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)(or_intror(or_introl(erefl _))).
 have Active:is_zero(Store.acc 51549%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Idle.
 have Mux:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (75,115)51406%num 51549%num 51548%num 51292%num 3(erefl _)(erefl true)ExtractType OldType Active.
 rewrite Extract Offset in Mux.
 apply(DUTIBFAlignedAssume.DUTIBFAlignedAssume.original_aligned_line view upper word Member Word).
 - rewrite Mux. destruct upper;reflexivity.
 - rewrite Normal. reflexivity.
Qed.
Print Assumptions original_idle_aligned.
End DUTIBFIdleSelection.
