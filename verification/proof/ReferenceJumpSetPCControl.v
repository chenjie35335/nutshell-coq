From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel TypeFlowCertificates.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts.
From NutProof Require ReferenceMSetPCFlagType ReferenceJALGuardExclusion ReferenceJALRGuardExclusion OriginalALUAssertion.

From NutProof Require ReferenceImmediateMuxSemantics.
Module ReferenceJumpSetPCControl.
Module B:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.
Module G:=ReferenceJALGuardExclusion.ReferenceJALGuardExclusion.
Module H:=ReferenceJALRGuardExclusion.ReferenceJALRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import B.
Definition targets:seq VarOrder.T:=[::33085%num;32962%num;32963%num;32873%num;32883%num;32874%num;32848%num;32858%num;32849%num;32823%num;32833%num;32824%num;32798%num;32808%num;32799%num;32773%num;32783%num;32774%num;32748%num;32758%num;32749%num;26833%num;26819%num;26806%num;26793%num;26737%num;26738%num;26683%num;26684%num;21071%num;21072%num;20871%num;20872%num;15249%num;15265%num;15261%num;15263%num;15262%num;15260%num;15252%num;15258%num;15254%num;15256%num;15255%num;15253%num;15251%num;15250%num;15248%num;15247%num;15246%num].
Lemma target_flow:check_type_targets targets(Fuint 1)(propagate_node_types nodes(frontier_type_table fields))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Theorem actual_type id (TargetMember:List.In id targets) {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 TE.vtyp id(V.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound fields nodes targets(Fuint 1)(V.view_types view)).
 - apply List.Forall_forall. move=>[identifier typ]Member.
   have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
   have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
   cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
   exact(A.lane_type_from_frame view identifier typ Initial Outside).
 - apply(formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)nodes).
   apply List.Forall_forall. move=>st Member. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have Actual:=member st Member. destruct st;try discriminate Tag.
   apply(V.view_nodes view). apply OriginalALUAssertion.snode_is_pending. exact Actual.
 - exact target_flow.
 - exact TargetMember.
Qed.

Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma actual_value_15249:Store.acc 15249%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 20870%num(A.lane_store view))then Store.acc 20871%num(A.lane_store view) else Store.acc 20872%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(355,119)15249%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 20871%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 20872%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 20870%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_20871:Store.acc 20871%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 21070%num(A.lane_store view))then Store.acc 21071%num(A.lane_store view) else Store.acc 21072%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(354,21)20871%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 21071%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 21072%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 21070%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_21071:Store.acc 21071%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26682%num(A.lane_store view))then Store.acc 26683%num(A.lane_store view) else Store.acc 26684%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,80)21071%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26683%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 26684%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26682%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26683:Store.acc 26683%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26736%num(A.lane_store view))then Store.acc 26737%num(A.lane_store view) else Store.acc 26738%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(308,30)26683%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26737%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 26738%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26736%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26737:Store.acc 26737%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26790%num(A.lane_store view))then Store.acc 26793%num(A.lane_store view) else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,107)26737%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26793%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26790%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26793:Store.acc 26793%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26805%num(A.lane_store view))then Store.acc 26806%num(A.lane_store view) else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,96)26793%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26806%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26805%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26806:Store.acc 26806%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26816%num(A.lane_store view))then Store.acc 26819%num(A.lane_store view) else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,86)26806%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26819%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26816%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26819:Store.acc 26819%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 26832%num(A.lane_store view))then Store.acc 26833%num(A.lane_store view) else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,72)26819%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 26833%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26832%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_26833:Store.acc 26833%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32743%num(A.lane_store view))then Store.acc 32748%num(A.lane_store view) else Store.acc 32749%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,91)26833%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32748%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32749%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32748:Store.acc 32748%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32768%num(A.lane_store view))then Store.acc 32773%num(A.lane_store view) else Store.acc 32774%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,71)32748%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32773%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32774%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32773:Store.acc 32773%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32793%num(A.lane_store view))then Store.acc 32798%num(A.lane_store view) else Store.acc 32799%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,51)32773%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32798%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32799%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32798:Store.acc 32798%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32818%num(A.lane_store view))then Store.acc 32823%num(A.lane_store view) else Store.acc 32824%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,31)32798%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32823%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32824%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32823:Store.acc 32823%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32843%num(A.lane_store view))then Store.acc 32848%num(A.lane_store view) else Store.acc 32849%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,11)32823%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32848%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32849%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32848:Store.acc 32848%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32868%num(A.lane_store view))then Store.acc 32873%num(A.lane_store view) else Store.acc 32874%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,119)32848%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32873%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32874%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32873:Store.acc 32873%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32893%num(A.lane_store view))then Store.acc 32962%num(A.lane_store view) else Store.acc 32963%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,67)32873%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32962%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 32963%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32893%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32962:Store.acc 32962%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 33018%num(A.lane_store view))then [::false] else Store.acc 33085%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(250,74)32962%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 33085%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_32963:Store.acc 32963%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32968%num(A.lane_store view))then Store.acc 32962%num(A.lane_store view) else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,29)32963%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 32962%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32968%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_33085:Store.acc 33085%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 33088%num(A.lane_store view))then [::false] else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(250,36)33085%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33088%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_15246:Store.acc 15246%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 15247%num(A.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,86)15246%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 15247%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma actual_value_15247:Store.acc 15247%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 9772%num(A.lane_store view))then [::false] else Store.acc 15248%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,85)15247%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 15248%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma actual_value_15248:Store.acc 15248%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 14810%num(A.lane_store view))then Store.acc 15249%num(A.lane_store view) else Store.acc 15250%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(399,84)15248%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(actual_type 15249%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite(actual_type 15250%num ltac:(cbn[targets List.In];tauto)view)in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 14810%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem jal_setpc_success:
 is_zero(Store.acc 33018%num(A.lane_store view))=false ->
 is_zero(Store.acc 33088%num(A.lane_store view))=false ->
 is_zero(Store.acc 14810%num(A.lane_store view))=true ->
 is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 Store.acc 15246%num(A.lane_store view)=[::true].


Proof.
 move=>Selected Success ExceptionClear Valid.
 have Z20870:=G.family_excludes tt view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes tt view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes tt view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes tt view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes tt view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes tt view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes tt view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes tt view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes tt view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes tt view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes tt view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes tt view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes tt view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes tt view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes tt view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 rewrite actual_value_15246 actual_value_15247 actual_value_15248 Valid ExceptionClear.
 rewrite ?actual_value_15249 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_20871 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_21071 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26683 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26737 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26793 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26806 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26819 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_26833 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32748 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32773 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32798 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32823 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32848 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32873 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite ?actual_value_32962 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893.
 rewrite actual_value_33085 Success. reflexivity.
Qed.
Theorem jalr_setpc_success:
 is_zero(Store.acc 32893%num(A.lane_store view))=false ->
 is_zero(Store.acc 32968%num(A.lane_store view))=false ->
 is_zero(Store.acc 14810%num(A.lane_store view))=true ->
 is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 Store.acc 15246%num(A.lane_store view)=[::true].


Proof.
 move=>Selected Success ExceptionClear Valid.
 have Z20870:=H.family_excludes tt view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=H.family_excludes tt view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=H.family_excludes tt view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=H.family_excludes tt view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=H.family_excludes tt view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=H.family_excludes tt view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=H.family_excludes tt view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=H.family_excludes tt view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=H.family_excludes tt view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=H.family_excludes tt view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=H.family_excludes tt view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=H.family_excludes tt view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=H.family_excludes tt view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=H.family_excludes tt view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=H.family_excludes tt view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite actual_value_15246 actual_value_15247 actual_value_15248 Valid ExceptionClear.
 rewrite ?actual_value_15249 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_20871 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_21071 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26683 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26737 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26793 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26806 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26819 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_26833 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32748 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32773 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32798 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32823 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32848 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32873 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite ?actual_value_32962 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018.
 rewrite actual_value_32963 Success. reflexivity.
Qed.
End Actual.
Print Assumptions jalr_setpc_success.
End ReferenceJumpSetPCControl.
