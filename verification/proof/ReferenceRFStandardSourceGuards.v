From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFBitwiseBindings ReferenceRFBitwiseInstruction ReferenceRFActiveEffectBindings ReferenceMemoryInstructionView DecoderMaskSelectedLow DecoderMaskMismatchProjection DecoderMaskProjection ReferenceRFStandardGuardTypes UIntForwardingFacts.
Module ReferenceRFStandardSourceGuards.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Record mask_row := MaskRow { guard_id:VarOrder.T;mask_id:VarOrder.T;mask_width:nat;mask_bits:bits;literal_width:nat;literal_bits:bits;class_id:VarOrder.T;and_other:option VarOrder.T }.
Definition row_33445 := MaskRow (33445%num) (40380%num) 32 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true]) 15 ([:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true]) (33445%num) None.
Definition row_33522 := MaskRow (33522%num) (40379%num) 32 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true]) 15 ([:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true]) (33522%num) None.
Definition row_33599 := MaskRow (33599%num) (40378%num) 32 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true]) 15 ([:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true]) (33599%num) None.
Definition row_34278 := MaskRow (34278%num) (40371%num) 15 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]) 15 ([:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true]) (34278%num) None.
Definition row_34352 := MaskRow (34352%num) (40370%num) 15 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]) 15 ([:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true]) (34352%num) None.
Definition row_34426 := MaskRow (34426%num) (40369%num) 15 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]) 15 ([:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true]) (34426%num) None.
Definition row_25246 := MaskRow (25246%num) (36069%num) 16 ([:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true]) 16 ([:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true]) (25246%num) None.
Definition row_25391 := MaskRow (25391%num) (36068%num) 16 ([:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true]) 16 ([:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true]) (25391%num) None.
Definition row_25536 := MaskRow (25536%num) (36067%num) 16 ([:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true]) 16 ([:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true]) (25536%num) None.
Definition row_23817 := MaskRow (40485%num) (40487%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 14 ([:: true; false; false; false; false; false; false; false; false; false; false; false; false; true]) (23817%num) (Some (40484%num)).
Definition row_24778 := MaskRow (41050%num) (41052%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 15 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true]) (24778%num) (Some (41049%num)).
Definition row_25087 := MaskRow (25087%num) (40483%num) 16 ([:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true]) 1 ([:: true]) (25087%num) None.
Definition row_25679 := MaskRow (40477%num) (40482%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true]) (25679%num) (Some (40476%num)).
Definition row_25755 := MaskRow (40470%num) (40475%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) (25755%num) (Some (40469%num)).
Definition row_26176 := MaskRow (40460%num) (40468%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 2 ([:: false; true]) (26176%num) (Some (40459%num)).
Definition row_26351 := MaskRow (40454%num) (40458%num) 16 ([:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true]) 15 ([:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true]) (26351%num) (Some (40453%num)).
Definition row_26383 := MaskRow (40445%num) (40452%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 1 ([:: true]) (26383%num) (Some (40444%num)).
Definition row_26510 := MaskRow (40433%num) (40443%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 15 ([:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true]) (26510%num) (Some (40432%num)).
Definition row_26604 := MaskRow (40429%num) (40431%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 15 ([:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) (26604%num) (Some (40428%num)).
Definition row_26790 := MaskRow (40425%num) (40427%num) 16 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true]) (26790%num) (Some (40424%num)).
Definition row_26805 := MaskRow (40421%num) (40423%num) 16 ([:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) (26805%num) (Some (40420%num)).
Definition row_27790 := MaskRow (40691%num) (40693%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 15 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true]) (27790%num) (Some (40690%num)).
Definition row_24549 := MaskRow (24549%num) (40004%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) (24549%num) None.
Definition row_27562 := MaskRow (27562%num) (39792%num) 16 ([:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]) 16 ([:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true]) (27562%num) None.
Definition row f := match f with F0=>row_33445|F1=>row_33522|F2=>row_33599|F3=>row_34278|F4=>row_34352|F5=>row_34426|F6=>row_25246|F7=>row_25391|F8=>row_25536 end.
Definition ordinary f := match f with F0|F1|F2|F3|F4|F5=>true|_=>false end.
Definition compressed_rows := [::row_23817;row_24778;row_25087;row_25679;row_25755;row_26176;row_26351;row_26383;row_26510;row_26604;row_26790;row_26805;row_27790;row_24549;row_27562].
Definition all_rows := [::row_33445;row_33522;row_33599;row_34278;row_34352;row_34426;row_25246;row_25391;row_25536;row_23817;row_24778;row_25087;row_25679;row_25755;row_26176;row_26351;row_26383;row_26510;row_26604;row_26790;row_26805;row_27790;row_24549;row_27562].
Definition positions := [::(189,16);(189,17);(189,21);(189,22);(189,26);(189,27);(189,58);(189,59);(189,62);(189,63);(189,66);(189,67);(226,4);(226,5);(226,6);(226,7);(226,8);(226,9);(186,87);(186,88);(186,91);(180,119);(180,120);(180,123);(186,100);(186,101);(186,106);(186,107);(186,113);(186,117);(186,118);(186,124);(187,0);(187,1);(187,10);(187,15);(187,16);(187,21);(187,26);(187,27);(187,35);(187,40);(187,41);(187,52);(187,57);(187,58);(187,61);(187,66);(187,67);(187,70);(187,74);(187,75);(187,78);(184,22);(184,23);(184,26);(192,18);(192,19);(193,124);(193,125)].
Definition mask_statement r := @Snode VarOrder.T (mask_id r)(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (14936%num))(@Econst VarOrder.T(Fuint(mask_width r))(mask_bits r))).
Definition compare_statement r := @Snode VarOrder.T (guard_id r)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width r))(literal_bits r))(@Eref VarOrder.T(mask_id r))).
Definition class_statement r := match and_other r with Some other=>@Snode VarOrder.T(class_id r)(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(guard_id r))(@Eref VarOrder.T other))|None=>@Sskip VarOrder.T end.
Definition row_statements r := [::mask_statement r;compare_statement r]++match and_other r with Some _=>[::class_statement r]|None=>[::] end.
Definition statements := flatten(map row_statements all_rows).
Definition type_targets r := [::guard_id r;class_id r]++match and_other r with Some other=>[::other]|None=>[::] end.
Lemma types_certificate : all(fun r=>all(fun id=>id \in ReferenceRFStandardGuardTypes.ReferenceRFStandardGuardTypes.targets)(type_targets r))all_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma simple_classes : all(fun r=>match and_other r with None=>class_id r==guard_id r|Some _=>true end)all_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_statements : map reference_type_position_statement positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition row_facts r := mask_width r<=32 /\ size(mask_bits r)=mask_width r /\ literal_width r<=32 /\ size(literal_bits r)=literal_width r.
Lemma facts : List.Forall row_facts all_rows.
Proof. vm_compute;repeat constructor. Qed.
Lemma ordinary_member f : List.In(row f)all_rows.
Proof. destruct f;cbn [row all_rows List.In];tauto. Qed.
Lemma compressed_members : List.Forall(fun r=>List.In r all_rows)compressed_rows.
Proof. unfold compressed_rows;repeat(apply List.Forall_cons;[cbn [all_rows List.In];tauto|]);constructor. Qed.
Lemma ordinary_bits f : ordinary f=true ->
 low 2(zext(32-mask_width(row f))(mask_bits(row f)))=ones 2 /\
 low 2(zext(32-literal_width(row f))(literal_bits(row f)))=[::true;true].
Proof. destruct f;vm_compute;intro Selected;try discriminate Selected;split;reflexivity. Qed.
Lemma compressed_different : all(fun r=>low 2(zext(32-literal_width r)(literal_bits r)) != andB [::true;true](low 2(zext(32-mask_width r)(mask_bits r))))compressed_rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma guard_identity f : guard_id(row f)=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f.
Proof. destruct f;reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 intro Member. rewrite -actual_statements in Member. apply List.in_map_iff in Member as [p [Same Member]]. subst st.
 apply ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member. exact(TFN.all_list_member _ _ _ _ positions_valid Member).
Qed.
Lemma node_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r sink body :
 List.In r all_rows -> List.In (@Snode VarOrder.T sink body)(row_statements r) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof.
 intros RM Member. apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. apply actual_member.
 unfold statements. apply List.in_concat. exists (row_statements r). split;last exact Member. exact(List.in_map _ _ _ RM).
Qed.
Theorem ordinary_low_bits f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ordinary f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
Proof.
 intros Ordinary Active. have Member:=ordinary_member f.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts (row f) Member.
 have [Mask Literal]:=ordinary_bits f Ordinary.
 have Low:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _ (mask_id(row f))(guard_id(row f))(14936%num) 32 2 (mask_width(row f))(mask_bits(row f))(literal_width(row f))(literal_bits(row f)) Logic.eq_refl MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (node_equation view (row f) _ _ Member (or_introl Logic.eq_refl))
 (node_equation view (row f) _ _ Member (or_intror(or_introl Logic.eq_refl))) ltac:(by rewrite guard_identity).
 rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones _ _ _ Mask) Literal in Low. exact Low.
Qed.
Lemma compressed_compare_false r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r compressed_rows -> low 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros RM Low. have Member:=proj1(List.Forall_forall _ _) compressed_members r RM.
 have [MB [MS [LB LS]]]:=proj1(List.Forall_forall _ _) facts r Member.
 exact(DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::] _ _ (mask_id r)(guard_id r)(14936%num) 32 2 (mask_width r)(mask_bits r)(literal_width r)(literal_bits r) [::true;true]
 Logic.eq_refl MB MS LB LS (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (node_equation view r _ _ Member (or_introl Logic.eq_refl))
 (node_equation view r _ _ Member (or_intror(or_introl Logic.eq_refl))) Low (TFN.all_list_member _ _ _ _ compressed_different RM)).
Qed.
Lemma actual_type r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In r all_rows -> List.In id(type_targets r) -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 intros RM Member. apply(ReferenceRFStandardGuardTypes.ReferenceRFStandardGuardTypes.actual_type view).
 have Row:=TFN.all_list_member _ _ _ _ types_certificate RM.
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ Row Member)).
Qed.
Theorem compressed_guard_false r {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.In r compressed_rows -> low 2(Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros RM Low. have FalseCompare:=compressed_compare_false r view RM Low.
 have Member:=proj1(List.Forall_forall _ _) compressed_members r RM.
 case Shape:(and_other r)=>[other|].
 - have Pending:List.In(class_statement r)(row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in Pending. rewrite Shape in Pending.
   have Equation:=node_equation view r _ _ Member Pending.
   have LeftType:=actual_type r view (guard_id r) Member (or_introl Logic.eq_refl).
   have RightType:=actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;left;reflexivity).
   have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
   rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[LoFirrtl.ebinop_op] in Value. rewrite ?zext0 in Value.
   change(Store.acc(class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc(guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc other(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Value.
   rewrite FalseCompare UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value.
   exact Value.
 - have Same:=TFN.all_list_member _ _ _ _ simple_classes Member. rewrite Shape in Same. move/eqP:Same=>Same. by rewrite Same.
Qed.
Print Assumptions ordinary_low_bits.
Print Assumptions compressed_guard_false.
End ReferenceRFStandardSourceGuards.
