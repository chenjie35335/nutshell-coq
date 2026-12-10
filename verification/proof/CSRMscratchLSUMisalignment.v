From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTLSUMisalignmentBindings DUTLSURequestOwner DUTLSURequestOwnerBindings DUTLSURequestOwnerTypes DUTLSUOwnerIdle DUTLSULegalInputRun DUTLSUInputFUClass RFWriteCone LoExpressionFacts CSRMscratchLSUMisalignmentBindings NutCoreValidIfEdgeTypes NutCoreValidIfTypeTable BooleanNodeZero MscratchWriteFuSignal.
Module CSRMscratchLSUMisalignment.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto.
Ltac wire_type := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto.
Ltac node_type := apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto.
Theorem idle_no_input_inner_disabled {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false] ->
 Store.acc (41573%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc (44959%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Idle NoInput.
 have OwnerType:TE.vtyp (44938%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by wire_type.
 have InputType:TE.vtyp (41573%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have AtomType:TE.vtyp (45151%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have LeftType:TE.vtyp (45029%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have RightType:TE.vtyp (45028%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have IdleEquation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44911%num)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [::false;false;false]) (@Eref VarOrder.T (44938%num))) ltac:(member).
 have [_ IdleValue]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ IdleEquation Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary RFWriteCone.RFWriteCone.value_ref DUTLSUOwnerIdle.DUTLSUOwnerIdle.value_constant in IdleValue.
 cbn [LoFirrtl.type_of_fexpr] in IdleValue. rewrite OwnerType Idle in IdleValue. cbn in IdleValue.
 have Disabled:=DUTLSURequestOwner.DUTLSURequestOwner.and_false view (45029%num) (41573%num) (45151%num)
 ltac:(cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto) InputType AtomType NoInput.
 have MuxEquation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44958%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45029%num)) (@Eref VarOrder.T (45028%num))) ltac:(member).
 have [_ MuxValue]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ MuxEquation Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in MuxValue. cbn [LoFirrtl.type_of_fexpr] in MuxValue.
 rewrite LeftType RightType !RFWriteCone.RFWriteCone.value_ref IdleValue Disabled in MuxValue.
 cbn in MuxValue.
 have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (44959%num) (44958%num) 1
 ltac:(member) ltac:(wire_type).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Connection.
 rewrite MuxValue in Connection. cbn in Connection.
 exact Connection.
Qed.
Lemma frontier_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ:
 List.In (id,typ) CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.frontier ->
 TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 cbn [CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.frontier List.In].
 move=>Member. repeat destruct Member as [Equal|Member];try contradiction;inversion Equal;subst id typ;
 apply (DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type choices phase previous inputs states view);
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto.
Qed.
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In (id,Fuint 1) CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields ->
 TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member.
 apply(TypeFlowCertificates.checked_type_targets_sound CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.frontier CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.type_nodes (map fst CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields)(Fuint 1)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ]InFront. exact(frontier_type view key typ InFront).
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.type_nodes).
   apply List.Forall_forall. move=>st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.type_tags InNodes.
   have Pending:=CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.type_pending st InNodes.
   destruct st;try discriminate Tag. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.type_certificate.
 - exact(List.in_map fst _ (id,Fuint 1) Member).
Qed.
Theorem inner_disabled_no_misalignment {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Zero.
 have Z45300:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ (45300%num) (44959%num) (45301%num) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 0 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 1 right;left;reflexivity) (or_introl Zero) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 0 right;left;reflexivity)).
 have Z45297:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ (45297%num) (45300%num) (45299%num) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 2 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 3 right;left;reflexivity) (or_introl Z45300) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 1 right;left;reflexivity)).
 have Z45248:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ (45248%num) (45297%num) (45296%num) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 4 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 5 right;left;reflexivity) (or_introl Z45297) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 2 right;left;reflexivity)).
 have Z45291:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ (45291%num) (44959%num) (45293%num) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 0 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 7 right;left;reflexivity) (or_introl Zero) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 3 right;left;reflexivity)).
 have Z45247:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] _ _ (45247%num) (45291%num) (45290%num) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 8 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 9 right;left;reflexivity) (or_introl Z45291) (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 4 right;left;reflexivity)).
 have A44971:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (44971%num) (45247%num) 1 ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 6 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 12 right;left;reflexivity).
 have A44972:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (44972%num) (45248%num) 1 ltac:(apply CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.pending;unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.statements;do 5 right;left;reflexivity) ltac:(apply (type1 view);unfold CSRMscratchLSUMisalignmentBindings.CSRMscratchLSUMisalignmentBindings.fields;do 11 right;left;reflexivity).
 split; [by rewrite A44971 Z45247|by rewrite A44972 Z45248].
Qed.
Theorem active_prefix_no_misalignment choices inputs initial first remaining future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(first::remaining)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(first::remaining)initial=Some final ->
 is_zero(Store.acc 43834%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Whole Initialize Along Execute Active.
 have [state [Root Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial first remaining future final Whole Initialize Along Execute.
 have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
 subst state.
 have FU:=MscratchWriteFuSignal.MscratchWriteFuSignal.write_has_csr_fu view Active.
 have Wrong:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 1 by rewrite FU;discriminate.
 have NoInput:=DUTLSUInputFUClass.DUTLSUInputFUClass.non_lsu_disables_input choices phase previous edge_inputs final view Wrong.
 exact(inner_disabled_no_misalignment view (idle_no_input_inner_disabled view Idle NoInput)).
Qed.
Print Assumptions idle_no_input_inner_disabled.
Print Assumptions inner_disabled_no_misalignment.
Print Assumptions active_prefix_no_misalignment.
End CSRMscratchLSUMisalignment.
