From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require DUTRVCDestinationTag DUTDecoderFieldViews DUTRVCRegisterLookup DUTRVCPrimeFields ValueFlowTypedTargets.
Module DUTRVCDestinationLookup.
Definition nodes : seq(fstmt VarOrder.T) := [::(@Snode VarOrder.T(50302%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50301%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50300%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50299%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50298%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50296%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50294%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50292%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50290%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50289%num)(@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (50303%num))));(@Snode VarOrder.T(50288%num)(@Emux VarOrder.T (@Eref VarOrder.T (50302%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50287%num)(@Emux VarOrder.T (@Eref VarOrder.T (50301%num)) (@Eref VarOrder.T (50268%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50285%num)(@Emux VarOrder.T (@Eref VarOrder.T (50300%num)) (@Eref VarOrder.T (50265%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50283%num)(@Emux VarOrder.T (@Eref VarOrder.T (50299%num)) (@Eref VarOrder.T (50262%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50281%num)(@Emux VarOrder.T (@Eref VarOrder.T (50298%num)) (@Eref VarOrder.T (50297%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50279%num)(@Emux VarOrder.T (@Eref VarOrder.T (50296%num)) (@Eref VarOrder.T (50295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50277%num)(@Emux VarOrder.T (@Eref VarOrder.T (50294%num)) (@Eref VarOrder.T (50293%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50275%num)(@Emux VarOrder.T (@Eref VarOrder.T (50292%num)) (@Eref VarOrder.T (50291%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50273%num)(@Emux VarOrder.T (@Eref VarOrder.T (50290%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50271%num)(@Emux VarOrder.T (@Eref VarOrder.T (50289%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T(50286%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50288%num)) (@Eref VarOrder.T (50287%num))));(@Snode VarOrder.T(50284%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50286%num)) (@Eref VarOrder.T (50285%num))));(@Snode VarOrder.T(50282%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50284%num)) (@Eref VarOrder.T (50283%num))));(@Snode VarOrder.T(50280%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50282%num)) (@Eref VarOrder.T (50281%num))));(@Snode VarOrder.T(50278%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50280%num)) (@Eref VarOrder.T (50279%num))));(@Snode VarOrder.T(50276%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50278%num)) (@Eref VarOrder.T (50277%num))));(@Snode VarOrder.T(50274%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50276%num)) (@Eref VarOrder.T (50275%num))));(@Snode VarOrder.T(50272%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50274%num)) (@Eref VarOrder.T (50273%num))));(@Snode VarOrder.T(50264%num)(@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (50272%num)) (@Eref VarOrder.T (50271%num))));(@Snode VarOrder.T(50263%num)(@Eref VarOrder.T (50264%num)))].
Definition positions : seq(nat*nat) := [::(88,60);(88,61);(88,62);(88,63);(88,64);(88,65);(88,66);(88,67);(88,68);(88,69);(88,70);(88,71);(88,72);(88,73);(88,74);(88,75);(88,76);(88,77);(88,78);(88,79);(88,80);(88,81);(88,82);(88,83);(88,84);(88,85);(88,86);(88,87);(88,88);(88,93)].
Lemma actual_nodes : map reference_type_position_statement positions=nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition frontier rs rt rd crs1 crs2 prime1 prime2 :=
 [::(50303%num,(Fuint 4,from_nat 4 6));(50268%num,(Fuint 5,rs));(50265%num,(Fuint 5,rt));(50262%num,(Fuint 5,rd));(50297%num,(Fuint 5,crs1));(50295%num,(Fuint 5,crs2));(50293%num,(Fuint 4,prime1));(50291%num,(Fuint 4,prime2))].
Lemma certificate rs rt rd crs1 crs2 prime1 prime2 : size rs=5 ->size rt=5 ->size rd=5 ->size crs1=5 ->size crs2=5 ->size prime1=4 ->size prime2=4 ->
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 50263%num(Fuint 5)(prime1++[::false])(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier rs rt rd crs1 crs2 prime1 prime2)nodes)=true.
Proof.
 intros RS RT RD C1 C2 P1 P2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rs 5 RS.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rt 5 RT.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape rd 5 RD.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs1 5 C1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape crs2 5 C2.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime1 4 P1.
 RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.bits_shape prime2 4 P2.
 vm_compute;repeat match goal with b:bool|-_=>match goal with|-context[b]=>destruct b end end;reflexivity.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma member st : List.In st nodes ->List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_nodes. intro Member. apply List.in_map_iff in Member as[position[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member position Valid. by rewrite Same in Actual.
Qed.
Theorem actual_lookup {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7.
Proof.
 intros Supported Pattern.
 have TagType:=proj1(DUTRVCDestinationTag.DUTRVCDestinationTag.actual_priority view).
 have Tag:=DUTRVCDestinationTag.DUTRVCDestinationTag.selected_tag view f Supported Pattern.
 have[T0 W0]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 0(erefl true)(erefl true).
 have[T1 W1]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 1(erefl true)(erefl true).
 have[T2 W2]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 2(erefl true)(erefl true).
 have[T3 W3]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 3(erefl true)(erefl true).
 have[T4 W4]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 4(erefl true)(erefl true).
 have[T5 W5]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 5(erefl true)(erefl true).
 have[T6 W6]:=DUTDecoderFieldViews.DUTDecoderFieldViews.leaf_view view 0 6(erefl true)(erefl true).
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6)).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 apply List.Forall_cons;[exact(conj TagType Tag)|].
 apply List.Forall_cons;[split;[exact T0|reflexivity]|].
 apply List.Forall_cons;[split;[exact T1|reflexivity]|].
 apply List.Forall_cons;[split;[exact T2|reflexivity]|].
 apply List.Forall_cons;[split;[exact T3|reflexivity]|].
 apply List.Forall_cons;[split;[exact T4|reflexivity]|].
 apply List.Forall_cons;[split;[exact T5|reflexivity]|].
 apply List.Forall_cons;[split;[exact T6|reflexivity]|].
 constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. intros st InNodes. have Actual:=member st InNodes.
   have Node:match st with Snode _ _=>true|_=>false end=true.
   { exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (erefl true:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true)InNodes). }
   destruct st;try discriminate Node. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ Actual)). }
 have Value:=proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier Equations(certificate (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 0) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 1) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 2) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 3) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 4) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 5) (DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at(ActualRegisterLane.ActualRegisterLane.lane_store view)0 6) W0 W1 W2 W3 W4 W5 W6)).
 rewrite Value. unfold DUTRVCRegisterLookup.DUTRVCRegisterLookup.word_at.
 change(Store.acc 50293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)++[::false]=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7).
 rewrite(DUTRVCPrimeFields.DUTRVCPrimeFields.field_50293 view). reflexivity.
Qed.
Print Assumptions actual_lookup.
End DUTRVCDestinationLookup.
