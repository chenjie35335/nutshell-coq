From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSURequestOwnerBindings DUTLSURequestOwnerTypes DUTLSUOwnerIdle DUTMemoryRequestRouting RFWriteCone LoExpressionFacts DUTLSUEmptyOwnerStep.
Module DUTLSURequestOwner.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending; cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In]; tauto.
Ltac wire_type := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type; cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In]; tauto.
Ltac node_type := apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;
 cbn [DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In]; tauto.
Lemma and_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink left right :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 -> TE.vtyp right (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Member LeftType RightType Left.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending _ Member).
 have [_ Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType RightType !RFWriteCone.RFWriteCone.value_ref Left in Value.
 cbn [LoFirrtl.ebinop_op] in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] (Store.acc right (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value.
 rewrite DUTLSUOwnerIdle.DUTLSUOwnerIdle.fit_and_false in Value. exact Value.
Qed.
Theorem idle_no_input_disables_request {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false] ->
 Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc (105%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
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
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ IdleEquation Logic.eq_refl.
 rewrite value_binary RFWriteCone.RFWriteCone.value_ref DUTLSUOwnerIdle.DUTLSUOwnerIdle.value_constant in IdleValue.
 cbn [LoFirrtl.type_of_fexpr] in IdleValue. rewrite OwnerType Idle in IdleValue. cbn in IdleValue.
 have Disabled:=and_false view (45029%num) (41573%num) (45151%num)
 ltac:(cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto) InputType AtomType NoInput.
 have MuxEquation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44958%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45029%num)) (@Eref VarOrder.T (45028%num))) ltac:(member).
 have [_ MuxValue]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ MuxEquation Logic.eq_refl.
 rewrite RFWriteCone.RFWriteCone.value_mux in MuxValue. cbn [LoFirrtl.type_of_fexpr] in MuxValue.
 rewrite LeftType RightType !RFWriteCone.RFWriteCone.value_ref IdleValue Disabled in MuxValue.
 cbn in MuxValue.
 have Connection:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (44959%num) (44958%num) 1
 ltac:(member) ltac:(wire_type).
 cbn [ActualRegisterLane.ActualRegisterLane.lane_store] in Connection.
 rewrite MuxValue in Connection. cbn in Connection.
 have First:=and_false view (45430%num) (44959%num) (45431%num)
 ltac:(cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto) ltac:(wire_type) ltac:(node_type) Connection.
 have Second:=and_false view (45428%num) (45430%num) (45429%num)
 ltac:(cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto) ltac:(node_type) ltac:(node_type) First.
 have Last:=and_false view (45255%num) (45428%num) (45427%num)
 ltac:(cbn [DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto) ltac:(node_type) ltac:(node_type) Second.
 rewrite (DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view) Last. reflexivity.
Qed.
Theorem idle_request_has_ex_owner {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) tokens ->
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false] ->
 is_zero (Store.acc (105%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 exists id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id.
Proof.
 move=> Valid Idle Active.
 destruct (EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens) as [id|] eqn:EX.
 - exists id. reflexivity.
 - have NoInput:=DUTLSUEmptyOwnerStep.DUTLSUEmptyOwnerStep.empty_ex_no_lsu_input
 choices phase previous inputs states view tokens Valid EX.
   have Disabled:=idle_no_input_disables_request view Idle NoInput.
   rewrite Disabled in Active. discriminate.
Qed.
Print Assumptions idle_no_input_disables_request.
Print Assumptions idle_request_has_ex_owner.
End DUTLSURequestOwner.
