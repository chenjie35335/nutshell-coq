From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceJALRGuardExclusion ReferenceJALRInstructionFields ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
From NutProof Require ReferenceBranchGuardExclusion ReferenceBranchInstructionFields ReferenceBranchSelection.

From NutProof Require ReferenceBranchImmediateSelectionTypes.
From NutProof Require ReferenceJumpSetPCControl ReferenceBranchExplicitPC ReferenceBranchActualComparison ReferenceBranchSourceIndices ReferenceBranchTargetArithmetic ReferencePCInstructionLength IMNoExceptionExecutionDomain IMNoExceptionPCControl IMNoExceptionActualPoint LoadSynchronizedReceiptExecution.

Module ReferenceBranchSetPCValues.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module Q:=ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.
Module G:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.
Module S:=ReferenceBranchSelection.ReferenceBranchSelection.
Module I:=ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.
Module E:=ReferenceBranchExplicitPC.ReferenceBranchExplicitPC.
Module T:=ReferenceBranchTargetArithmetic.ReferenceBranchTargetArithmetic.
Module PC:=IMNoExceptionPCControl.IMNoExceptionPCControl.
Module Domain:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Definition taken n store:=~~is_zero(Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)store).
Definition successful n store:=~~is_zero(Store.acc(E.success_node n)store).
Definition setpc n store:=taken n store&&successful n store.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma value_32874:Store.acc 32874%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32880%num(A.lane_store view))then Store.acc 32873%num(A.lane_store view)else Store.acc 32883%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(251,113)32874%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32873:TE.vtyp 32873%num(V.view_types view)=Fuint 1:=Q.actual_type 32873%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32873 in Value.
 have T32883:TE.vtyp 32883%num(V.view_types view)=Fuint 1:=Q.actual_type 32883%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32883 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32880%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32883:Store.acc 32883%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32884%num(A.lane_store view))then Store.acc 32873%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(251,109)32883%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32873:TE.vtyp 32873%num(V.view_types view)=Fuint 1:=Q.actual_type 32873%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32873 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32884%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32849:Store.acc 32849%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32855%num(A.lane_store view))then Store.acc 32848%num(A.lane_store view)else Store.acc 32858%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,5)32849%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32848:TE.vtyp 32848%num(V.view_types view)=Fuint 1:=Q.actual_type 32848%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32848 in Value.
 have T32858:TE.vtyp 32858%num(V.view_types view)=Fuint 1:=Q.actual_type 32858%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32858 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32855%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32858:Store.acc 32858%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32859%num(A.lane_store view))then Store.acc 32848%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,1)32858%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32848:TE.vtyp 32848%num(V.view_types view)=Fuint 1:=Q.actual_type 32848%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32848 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32859%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32824:Store.acc 32824%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32830%num(A.lane_store view))then Store.acc 32823%num(A.lane_store view)else Store.acc 32833%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,25)32824%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32823:TE.vtyp 32823%num(V.view_types view)=Fuint 1:=Q.actual_type 32823%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32823 in Value.
 have T32833:TE.vtyp 32833%num(V.view_types view)=Fuint 1:=Q.actual_type 32833%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32833 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32830%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32833:Store.acc 32833%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32834%num(A.lane_store view))then Store.acc 32823%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,21)32833%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32823:TE.vtyp 32823%num(V.view_types view)=Fuint 1:=Q.actual_type 32823%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32823 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32834%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32774:Store.acc 32774%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32780%num(A.lane_store view))then Store.acc 32773%num(A.lane_store view)else Store.acc 32783%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,65)32774%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32773:TE.vtyp 32773%num(V.view_types view)=Fuint 1:=Q.actual_type 32773%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32773 in Value.
 have T32783:TE.vtyp 32783%num(V.view_types view)=Fuint 1:=Q.actual_type 32783%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32783 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32780%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32783:Store.acc 32783%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32784%num(A.lane_store view))then Store.acc 32773%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,61)32783%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32773:TE.vtyp 32773%num(V.view_types view)=Fuint 1:=Q.actual_type 32773%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32773 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32784%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32799:Store.acc 32799%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32805%num(A.lane_store view))then Store.acc 32798%num(A.lane_store view)else Store.acc 32808%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,45)32799%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32798:TE.vtyp 32798%num(V.view_types view)=Fuint 1:=Q.actual_type 32798%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32798 in Value.
 have T32808:TE.vtyp 32808%num(V.view_types view)=Fuint 1:=Q.actual_type 32808%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32808 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32805%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32808:Store.acc 32808%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32809%num(A.lane_store view))then Store.acc 32798%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,41)32808%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32798:TE.vtyp 32798%num(V.view_types view)=Fuint 1:=Q.actual_type 32798%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32798 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32809%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32749:Store.acc 32749%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32755%num(A.lane_store view))then Store.acc 32748%num(A.lane_store view)else Store.acc 32758%num(A.lane_store view))).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,85)32749%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32748:TE.vtyp 32748%num(V.view_types view)=Fuint 1:=Q.actual_type 32748%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32748 in Value.
 have T32758:TE.vtyp 32758%num(V.view_types view)=Fuint 1:=Q.actual_type 32758%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32758 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32755%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32758:Store.acc 32758%num(A.lane_store view)=C.fit(Fuint 1)((if is_zero(Store.acc 32759%num(A.lane_store view))then Store.acc 32748%num(A.lane_store view)else [::true])).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(252,81)32758%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32748:TE.vtyp 32748%num(V.view_types view)=Fuint 1:=Q.actual_type 32748%num ltac:(cbn[Q.targets List.In];tauto)view.
 rewrite T32748 in Value.
 rewrite !P.value_ref ?P.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32759%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma selected_0:is_zero(Store.acc 32868%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 0(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 0 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 0 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 0 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 0 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 0 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 0 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 0 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 0 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 0 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 0 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite value_32874 value_32883.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32880%num(A.lane_store view)));case:(is_zero(Store.acc 32884%num(A.lane_store view)));reflexivity.
Qed.
Lemma selected_1:is_zero(Store.acc 32843%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 1(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 1 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 1 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 1 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 1 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 1 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 1 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 1 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 1 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 1 view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 1 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 1 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite value_32849 value_32858.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32855%num(A.lane_store view)));case:(is_zero(Store.acc 32859%num(A.lane_store view)));reflexivity.
Qed.
Lemma selected_2:is_zero(Store.acc 32818%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 2(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 2 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 2 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 2 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 2 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 2 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 2 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 2 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 2 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 2 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 2 view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 2 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 2 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite value_32824 value_32833.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32830%num(A.lane_store view)));case:(is_zero(Store.acc 32834%num(A.lane_store view)));reflexivity.
Qed.
Lemma selected_3:is_zero(Store.acc 32768%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 3(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 3 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 3 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 3 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 3 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 3 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 3 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 3 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 3 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 3 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 3 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 3 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 3 view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 3 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 3 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite value_32774 value_32783.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32780%num(A.lane_store view)));case:(is_zero(Store.acc 32784%num(A.lane_store view)));reflexivity.
Qed.
Lemma selected_4:is_zero(Store.acc 32793%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 4(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 4 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 4 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 4 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 4 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 4 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 4 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 4 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 4 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 4 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 4 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 4 view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 4 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 4 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite value_32799 value_32808.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32805%num(A.lane_store view)));case:(is_zero(Store.acc 32809%num(A.lane_store view)));reflexivity.
Qed.
Lemma selected_5:is_zero(Store.acc 32743%num(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc 5(A.lane_store view)].
Proof.
 move=>Active.
 have Z20870:=G.family_excludes 5 view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 5 view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 5 view Logic.eq_refl Active 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 5 view Logic.eq_refl Active 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 5 view Logic.eq_refl Active 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 5 view Logic.eq_refl Active 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 5 view Logic.eq_refl Active 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 5 view Logic.eq_refl Active 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 5 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 5 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 5 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 5 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 5 view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 5 view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 5 view Logic.eq_refl Active 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite value_32749 value_32758.
 rewrite ?(Q.actual_value_15249 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_20871 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_21071 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26683 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26737 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26793 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26806 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26819 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_26833 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32748 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32773 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32798 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32823 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32848 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32873 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite ?(Q.actual_value_32962 view) ?Active ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018.
 rewrite /setpc /taken /successful /ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node /E.success_node.
 case:(is_zero(Store.acc 32755%num(A.lane_store view)));case:(is_zero(Store.acc 32759%num(A.lane_store view)));reflexivity.
Qed.
Theorem selected_raw n:n<6 ->is_zero(Store.acc(S.guard n)(A.lane_store view))=false ->Store.acc 15249%num(A.lane_store view)=[::setpc n(A.lane_store view)].
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_0.
 - exact selected_1.
 - exact selected_2.
 - exact selected_3.
 - exact selected_4.
 - exact selected_5.
Qed.
Theorem actual_flag n:n<6 ->is_zero(Store.acc(S.guard n)(A.lane_store view))=false ->is_zero(Store.acc 14810%num(A.lane_store view))=true ->Store.acc 15246%num(A.lane_store view)=[::setpc n(A.lane_store view)].
Proof.
 move=>Bound Active Clear. have[Valid _]:=I.active_instruction view n Bound Active.
 rewrite(Q.actual_value_15246 view)(Q.actual_value_15247 view)(Q.actual_value_15248 view)Valid Clear(selected_raw n Bound Active).
 by case:(setpc n(A.lane_store view)).
Qed.
Theorem actual_seq_flag n:n<6 ->is_zero(Store.acc(S.guard n)(A.lane_store view))=false ->is_zero(Store.acc 14810%num(A.lane_store view))=true ->Store.acc 15241%num(A.lane_store view)=[::~~setpc n(A.lane_store view)].
Proof.
 move=>Bound Active Clear. have Flag:=actual_flag n Bound Active Clear.
 have WireType:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(399,87)15241%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !P.value_ref P.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite WireType Flag in Value.
 case:(setpc n(A.lane_store view))in Value|-*;exact Value.
Qed.
Theorem next_no_exception n:n<6 ->is_zero(Store.acc(S.guard n)(A.lane_store view))=false ->Domain.reference_clear(A.lane_store view) ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if setpc n(A.lane_store view)then low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(Store.acc 23896%num(A.lane_store view)))else low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(from_nat 3 4)))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Bound Active NoException. have[Valid _]:=I.active_instruction view n Bound Active.
 rewrite(PC.reference_next_no_exception view NoException)Valid.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity.
 have Clear:=PC.reference_raise_clear view NoException Reset.
 rewrite(actual_seq_flag n Bound Active Clear)(E.selected_inner view n Bound Active).
 have Encoding:=ReferenceBranchSourceIndices.ReferenceBranchSourceIndices.low_bits view n Bound Active.
 rewrite(ReferencePCInstructionLength.ReferencePCInstructionLength.ordinary_encoding_candidate view Encoding)(low_low _ (leqnn 64)).
 rewrite /setpc /taken /successful.
 case Taken:(is_zero(Store.acc(ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(A.lane_store view)));case Success:(is_zero(Store.acc(E.success_node n)(A.lane_store view)));cbn[andb negb is_zero].
 all: try reflexivity.
 rewrite(T.actual_target view n Bound)(low_low _ (leqnn 64)).
 have TakenNode:E.taken_node n=ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n.
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 cbn[is_zero]. by rewrite TakenNode Taken.
Qed.
End Actual.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module Run:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Theorem actual_next_no_exception choices initial whole current records n:
 Domain.domain choices initial whole ->Run.execution choices initial whole current records ->n<6 ->
 let view:=Point.actual choices current in
 is_zero(Store.acc(S.guard n)(A.lane_store view))=false ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if setpc n(A.lane_store view)then low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(Store.acc 23896%num(A.lane_store view)))else low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(from_nat 3 4)))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Scope Execution Bound /= Active.
 exact(next_no_exception(Point.actual choices current)n Bound Active(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial whole current records Scope Execution)).
Qed.
Print Assumptions actual_next_no_exception.
End ReferenceBranchSetPCValues.
