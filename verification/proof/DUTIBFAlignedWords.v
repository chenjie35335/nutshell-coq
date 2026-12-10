From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTIBFInputTypes ReferenceImmediateMuxSemantics DUTFrontendAssumeSnapshot NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ReferenceRFSharedTypeCertificates.
Module DUTIBFAlignedWords.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (51537%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 16) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (46568%num))));(@Snode VarOrder.T (51547%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51406%num))));(@Snode VarOrder.T (51546%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (51537%num))));(@Snode VarOrder.T (51543%num) (@Emux VarOrder.T (@Eref VarOrder.T (51547%num)) (@Eref VarOrder.T (51546%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51545%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (51406%num))));(@Snode VarOrder.T (51544%num) (@Eprim_unop VarOrder.T (Uextr 47 16) (@Eref VarOrder.T (51537%num))));(@Snode VarOrder.T (51542%num) (@Emux VarOrder.T (@Eref VarOrder.T (51545%num)) (@Eref VarOrder.T (51544%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51539%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51543%num)) (@Eref VarOrder.T (51542%num))));(@Snode VarOrder.T (51541%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (51406%num))));(@Snode VarOrder.T (51540%num) (@Eprim_unop VarOrder.T (Uextr 63 32) (@Eref VarOrder.T (51537%num))));(@Snode VarOrder.T (51538%num) (@Emux VarOrder.T (@Eref VarOrder.T (51541%num)) (@Eref VarOrder.T (51540%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51534%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51539%num)) (@Eref VarOrder.T (51538%num))));(@Snode VarOrder.T (51536%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (51406%num))));(@Snode VarOrder.T (51535%num) (@Eprim_unop VarOrder.T (Uextr 79 48) (@Eref VarOrder.T (51537%num))));(@Snode VarOrder.T (51533%num) (@Emux VarOrder.T (@Eref VarOrder.T (51536%num)) (@Eref VarOrder.T (51535%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T (51532%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51534%num)) (@Eref VarOrder.T (51533%num))));(@Snode VarOrder.T (51529%num) (@Eref VarOrder.T (51532%num)))].
Definition positions : seq nat := [::9708;9716;9717;9718;9719;9720;9721;9722;9723;9724;9725;9726;9727;9728;9729;9730;9731].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div position 128,Nat.modulo position 128)) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all (fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]].
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Definition lines : seq bits := [::from_Z 64 3765379219119493235;from_Z 64 4574600537329779;from_Z 64 13582898500223251].
Definition half upper word := if upper then extract 63 32 word else low 32 word.
Definition frontier upper word := [::(46568%num,(Fuint 64,word));(51406%num,(Fuint 3,from_nat 3(if upper then 4 else 0)))].
Definition checked upper word := ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 51529%num(Fuint 32)(half upper word)(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier upper word)nodes).
Lemma certificates : all(fun word=>checked false word && checked true word && DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.accepted_word(half false word) && DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.accepted_word(half true word))lines=true.
Proof. vm_compute. reflexivity. Qed.
Definition fields : seq (VarOrder.T*fgtyp) := [::(46568%num,Fuint 64);(51406%num,Fuint 3);(51530%num,Fuint 32)].
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In(id,typ)fields -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intro Member. cbn [fields List.In] in Member. destruct Member as[Equal|[Equal|[Equal|[]]]];inversion Equal;subst.
 - apply(DUTIBFInputTypes.DUTIBFInputTypes.field_type view). left;reflexivity.
 - have [Extract _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,113)51548%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46566%num))(erefl _)(erefl true).
   have [Mux _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,115)51406%num(@Emux VarOrder.T(@Eref VarOrder.T 51549%num)(@Eref VarOrder.T 51548%num)(@Eref VarOrder.T 51292%num))(erefl _)(erefl true).
   change(TE.vtyp 51548%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3)in Extract.
   have Register:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)(or_intror(or_introl(erefl _))).
   cbn[LoFirrtl.type_of_fexpr]in Mux. rewrite Extract Register in Mux. exact Mux.
 - have [Extract _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,109)51550%num(@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 51537%num))(erefl _)(erefl true).
   have [Cat _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (75,111)51530%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51550%num)(@Eref VarOrder.T 51284%num))(erefl _)(erefl true).
   change(TE.vtyp 51550%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16)in Extract.
   have Register:=DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51284%num(Fuint 16)(or_intror(or_intror(or_introl(erefl _)))).
   cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite Extract Register in Cat. exact Cat.
Qed.
Local Opaque ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem selected_half {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) upper word :
 List.In word lines -> Store.acc 46568%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->
 Store.acc 51406%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if upper then 4 else 0) ->
 TE.vtyp 51529%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 /\
 Store.acc 51529%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=half upper word /\
 DUTFrontendAssumeSnapshot.DUTFrontendAssumeSnapshot.accepted_word(half upper word)=true.
Proof. move=> Member Word Offset.
 have /andP[/andP[/andP[C0 C1]A0]A1]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ certificates Member.
 have Check:checked upper word=true by destruct upper;assumption.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier upper word).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,frontier.
 constructor;[split;[apply(field_type view);left;reflexivity|exact Word]|].
 constructor;[split;[apply(field_type view);right;left;reflexivity|exact Offset]|constructor]. }
 have [Typ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (frontier upper word) nodes 51529%num (Fuint 32) (half upper word) choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) Frontier(equations view)Check.
 split;first exact Typ. split;first exact Value. destruct upper;assumption.
Qed.
Print Assumptions selected_half.
End DUTIBFAlignedWords.
