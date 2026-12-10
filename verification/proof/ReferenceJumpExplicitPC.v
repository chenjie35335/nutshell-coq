From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts ReferenceArchitecturalPCNextTypes ReferenceJALGuardExclusion ReferenceJALRGuardExclusion TypeFlowCertificates ReferencePCExactNextPriority OriginalALUAssertion.

Module ReferenceJumpExplicitPC.
Module B:=ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.
Module T:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.
Module G:=ReferenceJALGuardExclusion.ReferenceJALGuardExclusion.
Module H:=ReferenceJALRGuardExclusion.ReferenceJALRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition fields:seq VarOrder.T:=[::14718%num;20868%num;20869%num;21068%num;21069%num;26680%num;26681%num;26734%num;26735%num;26791%num;26792%num;26803%num;26804%num;26817%num;26818%num;26830%num;26831%num;32746%num;32747%num;32771%num;32772%num;32796%num;32797%num;32821%num;32822%num;32846%num;32847%num;32871%num;32872%num;32960%num;32961%num;33002%num;33084%num;33122%num].
Lemma flow:TypeFlowCertificates.check_type_targets fields(Fuint 64)(TypeFlowCertificates.propagate_node_types B.nodes(TypeFlowCertificates.frontier_type_table B.fields))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma field id:List.In id fields ->TE.vtyp id(V.view_types view)=Fuint 64.
Proof. exact(T.actual_types fields(Fuint 64)flow view id). Qed.
Lemma mux_low sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.nodes ->
 List.In left fields ->List.In right fields ->
 low 64(Store.acc sink(A.lane_store view))=(if is_zero(Store.acc guard(A.lane_store view))then low 64(Store.acc right(A.lane_store view))else low 64(Store.acc left(A.lane_store view))).
Proof.
 move=>Member Left Right.
 have Node:=V.view_nodes view sink _ ltac:(apply OriginalALUAssertion.snode_is_pending;exact(B.member _ Member)).
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field left Left)(field right Right)!zext0 in Value.
 rewrite Value P.fit_uint_low(low_low _ (leqnn 64)).
 case:(is_zero(Store.acc guard(A.lane_store view)));reflexivity.
Qed.
Theorem jal_explicit:
 is_zero(Store.acc 33018%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 33088%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 33122%num(A.lane_store view)).
Proof.
 move=>Selected.
 have N15239:=mux_low 15239%num 20870%num 20869%num 20868%num ltac:(change(List.In lo_module_0_stmt_45560 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N20868:=mux_low 20868%num 21070%num 21069%num 21068%num ltac:(change(List.In lo_module_0_stmt_45334 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N21068:=mux_low 21068%num 26682%num 26681%num 26680%num ltac:(change(List.In lo_module_0_stmt_39505 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26680:=mux_low 26680%num 26736%num 26735%num 26734%num ltac:(change(List.In lo_module_0_stmt_39455 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26734:=mux_low 26734%num 26790%num 26792%num 26791%num ltac:(change(List.In lo_module_0_stmt_39404 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26791:=mux_low 26791%num 26805%num 26804%num 26803%num ltac:(change(List.In lo_module_0_stmt_39393 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26803:=mux_low 26803%num 26816%num 26818%num 26817%num ltac:(change(List.In lo_module_0_stmt_39383 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26817:=mux_low 26817%num 26832%num 26831%num 26830%num ltac:(change(List.In lo_module_0_stmt_39369 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26830:=mux_low 26830%num 32743%num 32747%num 32746%num ltac:(change(List.In lo_module_0_stmt_32348 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32746:=mux_low 32746%num 32768%num 32772%num 32771%num ltac:(change(List.In lo_module_0_stmt_32328 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32771:=mux_low 32771%num 32793%num 32797%num 32796%num ltac:(change(List.In lo_module_0_stmt_32308 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32796:=mux_low 32796%num 32818%num 32822%num 32821%num ltac:(change(List.In lo_module_0_stmt_32288 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32821:=mux_low 32821%num 32843%num 32847%num 32846%num ltac:(change(List.In lo_module_0_stmt_32268 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32846:=mux_low 32846%num 32868%num 32872%num 32871%num ltac:(change(List.In lo_module_0_stmt_32248 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32871:=mux_low 32871%num 32893%num 32961%num 32960%num ltac:(change(List.In lo_module_0_stmt_32196 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32960:=mux_low 32960%num 33018%num 33084%num 14718%num ltac:(change(List.In lo_module_0_stmt_32075 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32961:=mux_low 32961%num 32968%num 33002%num 32960%num ltac:(change(List.In lo_module_0_stmt_32158 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N33084:=mux_low 33084%num 33088%num 33122%num 14718%num ltac:(change(List.In lo_module_0_stmt_32037 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have Z20870:= G.family_excludes tt view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:= G.family_excludes tt view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:= G.family_excludes tt view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:= G.family_excludes tt view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:= G.family_excludes tt view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:= G.family_excludes tt view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:= G.family_excludes tt view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:= G.family_excludes tt view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:= G.family_excludes tt view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:= G.family_excludes tt view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:= G.family_excludes tt view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:= G.family_excludes tt view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:= G.family_excludes tt view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:= G.family_excludes tt view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:= G.family_excludes tt view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?N15239 ?N20868 ?N21068 ?N26680 ?N26734 ?N26791 ?N26803 ?N26817 ?N26830 ?N32746 ?N32771 ?N32796 ?N32821 ?N32846 ?N32871 ?N32960 ?N32961 ?N33084 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Theorem jalr_explicit:
 is_zero(Store.acc 32893%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32968%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 33002%num(A.lane_store view)).
Proof.
 move=>Selected.
 have N15239:=mux_low 15239%num 20870%num 20869%num 20868%num ltac:(change(List.In lo_module_0_stmt_45560 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N20868:=mux_low 20868%num 21070%num 21069%num 21068%num ltac:(change(List.In lo_module_0_stmt_45334 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N21068:=mux_low 21068%num 26682%num 26681%num 26680%num ltac:(change(List.In lo_module_0_stmt_39505 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26680:=mux_low 26680%num 26736%num 26735%num 26734%num ltac:(change(List.In lo_module_0_stmt_39455 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26734:=mux_low 26734%num 26790%num 26792%num 26791%num ltac:(change(List.In lo_module_0_stmt_39404 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26791:=mux_low 26791%num 26805%num 26804%num 26803%num ltac:(change(List.In lo_module_0_stmt_39393 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26803:=mux_low 26803%num 26816%num 26818%num 26817%num ltac:(change(List.In lo_module_0_stmt_39383 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26817:=mux_low 26817%num 26832%num 26831%num 26830%num ltac:(change(List.In lo_module_0_stmt_39369 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N26830:=mux_low 26830%num 32743%num 32747%num 32746%num ltac:(change(List.In lo_module_0_stmt_32348 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32746:=mux_low 32746%num 32768%num 32772%num 32771%num ltac:(change(List.In lo_module_0_stmt_32328 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32771:=mux_low 32771%num 32793%num 32797%num 32796%num ltac:(change(List.In lo_module_0_stmt_32308 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32796:=mux_low 32796%num 32818%num 32822%num 32821%num ltac:(change(List.In lo_module_0_stmt_32288 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32821:=mux_low 32821%num 32843%num 32847%num 32846%num ltac:(change(List.In lo_module_0_stmt_32268 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32846:=mux_low 32846%num 32868%num 32872%num 32871%num ltac:(change(List.In lo_module_0_stmt_32248 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32871:=mux_low 32871%num 32893%num 32961%num 32960%num ltac:(change(List.In lo_module_0_stmt_32196 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32960:=mux_low 32960%num 33018%num 33084%num 14718%num ltac:(change(List.In lo_module_0_stmt_32075 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N32961:=mux_low 32961%num 32968%num 33002%num 32960%num ltac:(change(List.In lo_module_0_stmt_32158 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have N33084:=mux_low 33084%num 33088%num 33122%num 14718%num ltac:(change(List.In lo_module_0_stmt_32037 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto).
 have Z20870:= H.family_excludes tt view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:= H.family_excludes tt view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:= H.family_excludes tt view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:= H.family_excludes tt view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:= H.family_excludes tt view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:= H.family_excludes tt view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:= H.family_excludes tt view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:= H.family_excludes tt view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:= H.family_excludes tt view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:= H.family_excludes tt view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:= H.family_excludes tt view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:= H.family_excludes tt view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:= H.family_excludes tt view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:= H.family_excludes tt view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z33018:= H.family_excludes tt view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?N15239 ?N20868 ?N21068 ?N26680 ?N26734 ?N26791 ?N26803 ?N26817 ?N26830 ?N32746 ?N32771 ?N32796 ?N32821 ?N32846 ?N32871 ?N32960 ?N32961 ?N33084 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Theorem jal_next_priority:
 is_zero(Store.acc 33018%num(A.lane_store view))=false ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if is_zero(Store.acc 9772%num(A.lane_store view))then Store.acc 14718%num(A.lane_store view)else
 if is_zero(Store.acc 14810%num(A.lane_store view))then
 (if is_zero(Store.acc 15241%num(A.lane_store view))then
 (if is_zero(Store.acc 33088%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 33122%num(A.lane_store view)))
 else low 64(Store.acc 15240%num(A.lane_store view)))
 else low 64(Store.acc 14812%num(A.lane_store view)))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Selected.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)(jal_explicit Selected).
 reflexivity.
Qed.
Theorem jalr_next_priority:
 is_zero(Store.acc 32893%num(A.lane_store view))=false ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if is_zero(Store.acc 9772%num(A.lane_store view))then Store.acc 14718%num(A.lane_store view)else
 if is_zero(Store.acc 14810%num(A.lane_store view))then
 (if is_zero(Store.acc 15241%num(A.lane_store view))then
 (if is_zero(Store.acc 32968%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 33002%num(A.lane_store view)))
 else low 64(Store.acc 15240%num(A.lane_store view)))
 else low 64(Store.acc 14812%num(A.lane_store view)))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Selected.
 rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)(jalr_explicit Selected).
 reflexivity.
Qed.
End Actual.
Print Assumptions jalr_explicit.
End ReferenceJumpExplicitPC.
