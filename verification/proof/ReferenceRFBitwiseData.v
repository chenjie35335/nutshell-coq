From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFBitwiseBindings ReferenceRFActiveEffect ReferenceRFEventReads ReferenceRFIndexedRead.
Module ReferenceRFBitwiseData.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma type64 f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id (targets f) -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact (ReferenceRFActiveEffect.ReferenceRFActiveEffect.inherited_types view (targets f) (Fuint 64) (types64 f) id). Qed.
Lemma node_equation f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (statements f) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) sink body.
Proof.
 intro Member. apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
 apply type_source_snode_pending. exact (actual_member f _ Member).
Qed.
Lemma reference_value f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T source)) (statements f) ->
 List.In source (targets f) ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Typed.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ (node_equation f view sink (@Eref VarOrder.T source) Member) erefl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (type64 f view source Typed) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma binary_value f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (leaf f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(calculate(op f)
 (Store.acc (left_alias f)(ActualRegisterLane.ActualRegisterLane.lane_store view))
 (Store.acc (right_alias f)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have Member:List.In (binary_statement f)(statements f).
 { unfold statements. apply List.in_or_app. left. right. left. reflexivity. }
 have Eq:=node_equation f view (leaf f) (@Eprim_binop VarOrder.T (primitive(op f)) (@Eref VarOrder.T (left_alias f)) (@Eref VarOrder.T (right_alias f))) Member.
 have Free:LoFormalExpr.LoFormalExpr.invalid_free (@Eprim_binop VarOrder.T (primitive(op f)) (@Eref VarOrder.T (left_alias f)) (@Eref VarOrder.T (right_alias f)))=true by destruct (op f);reflexivity.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (leaf f) _ Eq Free.
 have Left:=type64 f view (left_alias f) ltac:(unfold targets;right;right;left;reflexivity).
 have Right:=type64 f view (right_alias f) ltac:(unfold targets;right;right;right;left;reflexivity).
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 destruct (op f); cbn [primitive calculate LoFirrtl.ebinop_op] in Value |- *;
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value; exact Value.
Qed.
Definition right_value f store := if aliased_right f then LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(right f)store) else Store.acc(right f)store.
Definition expression f store := LoCircuit.LoCircuit.fit(Fuint 64)(calculate(op f)
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(left f)store))(right_value f store)).
Theorem actual_data f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(out f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=expression f (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Output:=reference_value f view (out f) (leaf f) ltac:(unfold statements;apply List.in_or_app;left;left;reflexivity) ltac:(unfold targets;right;left;reflexivity).
 have Left:=reference_value f view (left_alias f) (left f) ltac:(unfold statements;apply List.in_or_app;left;right;right;left;reflexivity) ltac:(unfold targets;right;right;right;right;left;reflexivity).
 have Right:Store.acc(right_alias f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=right_value f (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { unfold right_value. case Selected:(aliased_right f).
   - apply (reference_value f view (right_alias f)(right f)).
     + unfold statements. apply List.in_or_app. right. rewrite Selected. left. reflexivity.
     + unfold targets. right;right;right;right;right;left;reflexivity.
   - destruct f;try discriminate Selected;reflexivity. }
 rewrite Output (binary_value f view) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Left Right. reflexivity.
Qed.
Print Assumptions actual_data.
Definition left_port_index f := match f with F0=>0|F1=>0|F2=>0|F3=>0|F4=>0|F5=>0|F6=>15|F7=>13|F8=>11 end.
Definition right_port_index f := match f with F0=>1|F1=>1|F2=>1|F3=>0|F4=>0|F5=>0|F6=>16|F7=>14|F8=>12 end.
Definition port_at n := nth (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort (0%num) [::] (0%num)) ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports n.
Definition left_port f := port_at(left_port_index f).
Definition right_port f := port_at(right_port_index f).
Lemma port_bounds f : left_port_index f < size ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports /\ right_port_index f < size ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. destruct f;vm_compute;split;reflexivity. Qed.
Lemma left_port_member f : List.In (left_port f) ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. apply type_source_nth_member. exact (proj1(port_bounds f)). Qed.
Lemma right_port_member f : List.In (right_port f) ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. apply type_source_nth_member. exact (proj2(port_bounds f)). Qed.
Lemma left_root f : ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root(left_port f)=left f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma right_root f : aliased_right f=true -> ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root(right_port f)=right f.
Proof. destruct f;vm_compute;intro Selected;try discriminate Selected;reflexivity. Qed.
Definition bank_read p store := LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc (ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source p)store)))store).
Definition indexed_expression f store := LoCircuit.LoCircuit.fit(Fuint 64)(calculate(op f)
 (LoCircuit.LoCircuit.fit(Fuint 64)(bank_read(left_port f)store))
 (if aliased_right f then LoCircuit.LoCircuit.fit(Fuint 64)(bank_read(right_port f)store) else Store.acc(right f)store)).
Theorem actual_indexed_data f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(out f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=indexed_expression f (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 rewrite (actual_data f view). unfold expression,indexed_expression,right_value.
 have Left:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read (left_port f) view (left_port_member f).
 cbn zeta in Left. rewrite left_root in Left. change(Store.acc(left f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=bank_read(left_port f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) in Left.
 rewrite Left. case Selected:(aliased_right f);last reflexivity.
 have Right:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read (right_port f) view (right_port_member f).
 cbn zeta in Right. rewrite (right_root f Selected) in Right.
 change(Store.acc(right f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=bank_read(right_port f)(ActualRegisterLane.ActualRegisterLane.lane_store view)) in Right.
 rewrite Right. reflexivity.
Qed.
Theorem event_indexed_data choices k stores e f :
 ReferenceRFEventReads.ReferenceRFEventReads.event_prefix choices k stores e ->
 Store.acc(out f)(ReferenceRFActiveEffect.ReferenceRFActiveEffect.event_store e)=indexed_expression f (ReferenceRFActiveEffect.ReferenceRFActiveEffect.event_store e) /\
 exists earlier,
 List.Forall (ReferenceRFActiveEffect.ReferenceRFActiveEffect.physical_event choices) earlier /\
 List.Forall (ReferenceRFActiveEffect.ReferenceRFActiveEffect.recorded_event k stores) earlier /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ReferenceRFActiveEffect.ReferenceRFActiveEffect.event_store e)=ReferenceRFActiveEffect.ReferenceRFActiveEffect.replay (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) earlier.
Proof.
 intro Prefix. split.
 - destruct Prefix as [older [inputs [states [tokens [past [History [view [Same Rest]]]]]]]].
   rewrite Same. exact (actual_indexed_data f view).
 - have [earlier [Physical [Recorded [Replay Reads]]]]:=ReferenceRFEventReads.ReferenceRFEventReads.event_read_ledger choices k stores e Prefix.
   exists earlier. exact (conj Physical (conj Recorded Replay)).
Qed.
Print Assumptions actual_indexed_data.
Print Assumptions event_indexed_data.

End ReferenceRFBitwiseData.
