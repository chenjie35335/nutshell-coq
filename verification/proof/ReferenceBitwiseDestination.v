From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSources ReferenceRFStandardSourceLeaves ReferenceBitwiseGuardExclusion.
Module ReferenceBitwiseDestination.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Definition rows : seq branch := [::Branch (34688%num) (15269%num) (34690%num) (Some (34689%num)) 11 7 (237,126);Branch (34689%num) (15276%num) (34692%num) (Some (34691%num)) 11 7 (237,125);Branch (34691%num) (16207%num) (34694%num) (Some (34693%num)) 11 7 (237,124);Branch (34693%num) (17133%num) (34696%num) (Some (34695%num)) 11 7 (237,123);Branch (34695%num) (18066%num) (34698%num) (Some (34697%num)) 11 7 (237,122);Branch (34697%num) (18992%num) (34700%num) (Some (34699%num)) 11 7 (237,121);Branch (34699%num) (19917%num) (34702%num) (Some (34701%num)) 11 7 (237,120);Branch (34701%num) (20856%num) (34704%num) (Some (34703%num)) 11 7 (237,119);Branch (34703%num) (20863%num) (34706%num) (Some (34705%num)) 11 7 (237,118);Branch (34705%num) (20870%num) (34708%num) (Some (34707%num)) 11 7 (237,117);Branch (34707%num) (21070%num) (34710%num) (Some (34709%num)) 11 7 (237,116);Branch (34709%num) (22386%num) (34712%num) (Some (34711%num)) 11 7 (237,115);Branch (34711%num) (22472%num) (34714%num) (Some (34713%num)) 11 7 (237,114);Branch (34713%num) (22568%num) (34716%num) (Some (34715%num)) 11 7 (237,113);Branch (34715%num) (22654%num) (34718%num) (Some (34717%num)) 11 7 (237,112);Branch (34717%num) (22754%num) (34720%num) (Some (34719%num)) 11 7 (237,111);Branch (34719%num) (22838%num) (34722%num) (Some (34721%num)) 11 7 (237,110);Branch (34721%num) (22919%num) (34724%num) (Some (34723%num)) 11 7 (237,109);Branch (34723%num) (23013%num) (34726%num) (Some (34725%num)) 11 7 (237,108);Branch (34725%num) (23094%num) (34728%num) (Some (34727%num)) 11 7 (237,107);Branch (34727%num) (23191%num) (34730%num) (Some (34729%num)) 11 7 (237,106);Branch (34729%num) (23269%num) (34732%num) (Some (34731%num)) 11 7 (237,105);Branch (34731%num) (23352%num) (34734%num) (Some (34733%num)) 11 7 (237,104);Branch (34733%num) (23433%num) (34736%num) (Some (34735%num)) 11 7 (237,103);Branch (34735%num) (23817%num) (21679%num) (Some (34737%num)) 11 7 (237,102);Branch (34737%num) (24778%num) (21679%num) (Some (34738%num)) 11 7 (237,101);Branch (34738%num) (25087%num) (21679%num) (Some (34739%num)) 11 7 (237,100);Branch (34739%num) (25679%num) (21679%num) (Some (34740%num)) 11 7 (237,99);Branch (34740%num) (25755%num) (21679%num) (Some (34741%num)) 11 7 (237,98);Branch (34741%num) (26176%num) (21679%num) (Some (34742%num)) 11 7 (237,97);Branch (34742%num) (26351%num) (21679%num) (Some (34743%num)) 11 7 (237,96);Branch (34743%num) (26383%num) (21679%num) (Some (34744%num)) 11 7 (237,95);Branch (34744%num) (26510%num) (21679%num) (Some (34745%num)) 11 7 (237,94);Branch (34745%num) (26604%num) (21679%num) (Some (34746%num)) 11 7 (237,93);Branch (34746%num) (26790%num) (21679%num) (Some (34747%num)) 11 7 (237,92);Branch (34747%num) (26805%num) (21679%num) (Some (34748%num)) 11 7 (237,91);Branch (34748%num) (27790%num) (21679%num) (Some (34749%num)) 11 7 (237,90);Branch (34749%num) (28347%num) (34751%num) (Some (34750%num)) 11 7 (237,89);Branch (34750%num) (28704%num) (34753%num) (Some (34752%num)) 11 7 (237,88);Branch (34752%num) (29060%num) (34755%num) (Some (34754%num)) 11 7 (237,87);Branch (34754%num) (29145%num) (34757%num) (Some (34756%num)) 11 7 (237,86);Branch (34756%num) (29230%num) (34759%num) (Some (34758%num)) 11 7 (237,85);Branch (34758%num) (29314%num) (34761%num) (Some (34760%num)) 11 7 (237,84);Branch (34760%num) (29398%num) (34763%num) (Some (34762%num)) 11 7 (237,83);Branch (34762%num) (29483%num) (34765%num) (Some (34764%num)) 11 7 (237,82);Branch (34764%num) (29563%num) (34767%num) (Some (34766%num)) 11 7 (237,81);Branch (34766%num) (29641%num) (34769%num) (Some (34768%num)) 11 7 (237,80);Branch (34768%num) (29719%num) (34771%num) (Some (34770%num)) 11 7 (237,79);Branch (34770%num) (29801%num) (34773%num) (Some (34772%num)) 11 7 (237,78);Branch (34772%num) (29881%num) (34775%num) (Some (34774%num)) 11 7 (237,77);Branch (34774%num) (29962%num) (34777%num) (Some (34776%num)) 11 7 (237,76);Branch (34776%num) (30039%num) (34779%num) (Some (34778%num)) 11 7 (237,75);Branch (34778%num) (30114%num) (34781%num) (Some (34780%num)) 11 7 (237,74);Branch (34780%num) (30189%num) (34783%num) (Some (34782%num)) 11 7 (237,73);Branch (34782%num) (30269%num) (34785%num) (Some (34784%num)) 11 7 (237,72);Branch (34784%num) (30276%num) (34787%num) (Some (34786%num)) 11 7 (237,71);Branch (34786%num) (30289%num) (34789%num) (Some (34788%num)) 11 7 (237,70);Branch (34788%num) (31021%num) (34791%num) (Some (34790%num)) 11 7 (237,69);Branch (34790%num) (31377%num) (34793%num) (Some (34792%num)) 11 7 (237,68);Branch (34792%num) (31682%num) (34795%num) (Some (34794%num)) 11 7 (237,67);Branch (34794%num) (32041%num) (34797%num) (Some (34796%num)) 11 7 (237,66);Branch (34796%num) (32400%num) (34799%num) (Some (34798%num)) 11 7 (237,65);Branch (34798%num) (32893%num) (34801%num) (Some (34800%num)) 11 7 (237,64);Branch (34800%num) (33018%num) (34803%num) (Some (34802%num)) 11 7 (237,63);Branch (34802%num) (33131%num) (34805%num) (Some (34804%num)) 11 7 (237,62);Branch (34804%num) (33211%num) (34807%num) (Some (34806%num)) 11 7 (237,61);Branch (34806%num) (33289%num) (34809%num) (Some (34808%num)) 11 7 (237,60);Branch (34808%num) (33367%num) (34811%num) (Some (34810%num)) 11 7 (237,59);Branch (34810%num) (33445%num) (34813%num) (Some (34812%num)) 11 7 (237,58);Branch (34812%num) (33522%num) (34815%num) (Some (34814%num)) 11 7 (237,57);Branch (34814%num) (33599%num) (34817%num) (Some (34816%num)) 11 7 (237,56);Branch (34816%num) (33676%num) (34819%num) (Some (34818%num)) 11 7 (237,55);Branch (34818%num) (33754%num) (34821%num) (Some (34820%num)) 11 7 (237,54);Branch (34820%num) (33834%num) (34823%num) (Some (34822%num)) 11 7 (237,53);Branch (34822%num) (33911%num) (34825%num) (Some (34824%num)) 11 7 (237,52);Branch (34824%num) (33982%num) (34827%num) (Some (34826%num)) 11 7 (237,51);Branch (34826%num) (34051%num) (34829%num) (Some (34828%num)) 11 7 (237,50);Branch (34828%num) (34128%num) (34831%num) (Some (34830%num)) 11 7 (237,49);Branch (34830%num) (34203%num) (34833%num) (Some (34832%num)) 11 7 (237,48);Branch (34832%num) (34278%num) (34835%num) (Some (34834%num)) 11 7 (237,47);Branch (34834%num) (34352%num) (34837%num) (Some (34836%num)) 11 7 (237,46);Branch (34836%num) (34426%num) (34839%num) (Some (34838%num)) 11 7 (237,45);Branch (34838%num) (34500%num) (34841%num) (Some (34840%num)) 11 7 (237,44);Branch (34840%num) (34575%num) (34843%num) (Some (34842%num)) 11 7 (237,43);Branch (34842%num) (34651%num) (34844%num) None 11 7 (237,42)].
Definition selected_leaf f : VarOrder.T:=match f with F0=>(34813%num)|F1=>(34815%num)|F2=>(34817%num)|F3=>(34835%num)|F4=>(34837%num)|F5=>(34839%num)|_=>(0%num)end.

Lemma connected_rows : connected rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked_rows : List.Forall checked_row rows.
Proof. unfold rows;repeat(apply List.Forall_cons;[split;vm_compute;reflexivity|]);constructor. Qed.
Definition targets:=[::(34688%num);(34687%num);(15936%num)]++flatten(map(fun r=>[::sink r;leaf r]++match next r with Some id=>[::id]|None=>[::]end)rows).
Lemma target_types : check_type_targets targets(Fuint 5)(propagate_node_types ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_nodes(frontier_type_table[::]))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_rows f : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 all(fun r=>(control r==ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)==>(leaf r==selected_leaf f))rows=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Lemma guards_member : all(fun r=>control r \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets)rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_member f : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f \in map control rows=true.
Proof. destruct f;vm_compute;intro H;try discriminate H;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma source_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 intro Member. apply(checked_type_targets_sound[::] ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_nodes targets(Fuint 5)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_nodes).
   apply List.Forall_forall. intros st InNodes.
   have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_tag_certificate InNodes.
   have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_member st InNodes.
   destruct st;try discriminate Tag. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact target_types.
 - exact Member.
Qed.
Lemma row_target r id : List.In r rows -> List.In id([::sink r;leaf r]++match next r with Some x=>[::x]|None=>[::] end) -> List.In id targets.
Proof.
 intros RM IM. unfold targets. apply List.in_or_app. right. apply List.in_concat.
 exists([::sink r;leaf r]++match next r with Some x=>[::x]|None=>[::] end). split;last exact IM. exact(List.in_map _ _ _ RM).
Qed.
Lemma row_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(sink r)
 (@Emux VarOrder.T(@Eref VarOrder.T(control r))(@Eref VarOrder.T(leaf r))(tail_expr(next r))).
Proof.
 intro RM. have [Valid Same]:=proj1(List.Forall_forall _ _)checked_rows r RM.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (position r) Valid.
 rewrite Same in Member. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Member.
Qed.
Lemma row_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r : List.In r rows -> ready(ActualRegisterLane.ActualRegisterLane.lane_store view)r.
Proof.
 intro RM. have Equation:=row_equation view r RM.
 have LeftType:=source_type view (leaf r)(row_target r _ RM (or_intror(or_introl Logic.eq_refl))).
 have Free:LoFormalExpr.LoFormalExpr.invalid_free(@Emux VarOrder.T(@Eref VarOrder.T(control r))(@Eref VarOrder.T(leaf r))(tail_expr(next r)))=true by destruct(next r);reflexivity.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Free.
 unfold ready. destruct(next r) as [id|] eqn:Next.
 - have RightType:TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
   { apply(source_type view). apply(row_target r _ RM). rewrite Next. exact(or_intror(or_intror(or_introl Logic.eq_refl))). }
   cbn[tail_expr LoFirrtl.type_of_fexpr] in Value. rewrite LeftType RightType in Value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr] in Value. rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[Nat.max] in Value. rewrite !subnn !zext0 in Value.
   cbn[tail_value]. destruct(is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Value.
 - cbn[tail_expr LoFirrtl.type_of_fexpr] in Value. rewrite LeftType in Value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr] in Value. rewrite LeftType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
   cbn[Nat.max] in Value. rewrite !subnn !zext0 in Value.
   cbn[tail_value]. destruct(is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Value.
Qed.
Lemma leaf_34813 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34813%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34813%num) (33518%num) 11 7 (236,126) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33518%num) (33519%num) 11 0 (236,125) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33519%num) (34858%num) 14 0 (236,124) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34858%num) (36453%num) 19 0 (189,19) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (36453%num) (14936%num) 24 0 (189,18) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34815 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34815%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34815%num) (33595%num) 11 7 (237,1) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33595%num) (33596%num) 11 0 (237,0) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33596%num) (34857%num) 14 0 (236,127) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34857%num) (36452%num) 19 0 (189,24) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (36452%num) (14936%num) 24 0 (189,23) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34817 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34817%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34817%num) (33672%num) 11 7 (237,4) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33672%num) (33673%num) 11 0 (237,3) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (33673%num) (34856%num) 14 0 (237,2) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34856%num) (36451%num) 19 0 (189,29) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (36451%num) (14936%num) 24 0 (189,28) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34835 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34835%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34835%num) (34348%num) 11 7 (237,29) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34348%num) (34349%num) 11 0 (237,28) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34349%num) (34849%num) 14 0 (237,27) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34849%num) (14936%num) 19 0 (189,60) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34837 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34837%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34837%num) (34422%num) 11 7 (237,32) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34422%num) (34423%num) 11 0 (237,31) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34423%num) (34848%num) 14 0 (237,30) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34848%num) (14936%num) 19 0 (189,64) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34839 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc(34839%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34839%num) (34496%num) 11 7 (237,35) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34496%num) (34497%num) 11 0 (237,34) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34497%num) (34847%num) 14 0 (237,33) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view (34847%num) (14936%num) 19 0 (189,68) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.

Lemma selected_value f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 Store.acc(selected_leaf f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct f;intro H;try discriminate H;cbn[selected_leaf];
 first [apply leaf_34813|apply leaf_34815|apply leaf_34817|apply leaf_34835|apply leaf_34837|apply leaf_34839].
Qed.
Theorem tree_field f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Ordinary Active.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))rows.
 { apply List.Forall_forall. intros r RM. exact(row_value view r RM). }
 have Tree:=tree_evaluate _ _ Ready connected_rows.
 change(Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)rows)in Tree.
 rewrite Tree. apply evaluate_selected;first by rewrite size_extract.
 - apply List.Forall_forall. intros r RM Selected.
   case Same:(control r==ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f).
   + have Leaf:=TFN.all_list_member _ _ _ _ (selected_rows f Ordinary)RM.
     rewrite Same in Leaf. move/eqP:Leaf=>Leaf. rewrite Leaf. exact(selected_value f view Ordinary).
   + have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ guards_member RM).
     have Zero:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.family_excludes f view Ordinary Active _ Member ltac:(by rewrite Same).
     rewrite Zero in Selected. discriminate Selected.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (selected_member f Ordinary).
   apply List.in_map_iff in Member as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7 (Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Ordinary Active.
 have [Valid [_ Instruction]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction f view Active.
 have Tree:=tree_field f view Ordinary Active.
 have RootType:=source_type view (34688%num)(or_introl Logic.eq_refl).
 have EnableType:=source_type view (34687%num)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (237,127) Logic.eq_refl)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc(34687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Gate.
 rewrite zext0 Tree in Gate.
 have Fit:forall word,LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word.
 { intro word. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 word). }
 rewrite Fit in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (238,0) Logic.eq_refl)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate Fit Instruction in Output.
 rewrite Output. apply ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low. reflexivity.
Qed.
Print Assumptions tree_field.
Print Assumptions actual_field.
End ReferenceBitwiseDestination.
