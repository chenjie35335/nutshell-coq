From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts ReferenceArchitecturalPCNextTypes ReferenceJALGuardExclusion ReferenceJALRGuardExclusion TypeFlowCertificates ReferencePCExactNextPriority OriginalALUAssertion.

From NutProof Require ReferenceBranchGuardExclusion ReferenceBranchSelection ReferenceBranchActualComparison.
Module ReferenceBranchExplicitPC.
Module B:=ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.
Module T:=ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.
Module G:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.
Module H:=ReferenceJALRGuardExclusion.ReferenceJALRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition fields:seq VarOrder.T:=[::14718%num;20868%num;20869%num;21068%num;21069%num;26680%num;26681%num;26734%num;26735%num;26791%num;26792%num;26803%num;26804%num;26817%num;26818%num;26830%num;26831%num;32746%num;32747%num;32757%num;32761%num;32771%num;32772%num;32782%num;32786%num;32796%num;32797%num;32807%num;32811%num;32821%num;32822%num;32832%num;32836%num;32846%num;32847%num;32857%num;32861%num;32871%num;32872%num;32882%num;32886%num;32960%num;32961%num;33084%num].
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
Lemma value_15239:
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 20870%num(A.lane_store view))then low 64(Store.acc 20868%num(A.lane_store view))else low 64(Store.acc 20869%num(A.lane_store view)).
Proof. exact(mux_low 15239%num 20870%num 20869%num 20868%num ltac:(change(List.In lo_module_0_stmt_45560 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_20868:
 low 64(Store.acc 20868%num(A.lane_store view))=
 if is_zero(Store.acc 21070%num(A.lane_store view))then low 64(Store.acc 21068%num(A.lane_store view))else low 64(Store.acc 21069%num(A.lane_store view)).
Proof. exact(mux_low 20868%num 21070%num 21069%num 21068%num ltac:(change(List.In lo_module_0_stmt_45334 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_21068:
 low 64(Store.acc 21068%num(A.lane_store view))=
 if is_zero(Store.acc 26682%num(A.lane_store view))then low 64(Store.acc 26680%num(A.lane_store view))else low 64(Store.acc 26681%num(A.lane_store view)).
Proof. exact(mux_low 21068%num 26682%num 26681%num 26680%num ltac:(change(List.In lo_module_0_stmt_39505 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26680:
 low 64(Store.acc 26680%num(A.lane_store view))=
 if is_zero(Store.acc 26736%num(A.lane_store view))then low 64(Store.acc 26734%num(A.lane_store view))else low 64(Store.acc 26735%num(A.lane_store view)).
Proof. exact(mux_low 26680%num 26736%num 26735%num 26734%num ltac:(change(List.In lo_module_0_stmt_39455 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26734:
 low 64(Store.acc 26734%num(A.lane_store view))=
 if is_zero(Store.acc 26790%num(A.lane_store view))then low 64(Store.acc 26791%num(A.lane_store view))else low 64(Store.acc 26792%num(A.lane_store view)).
Proof. exact(mux_low 26734%num 26790%num 26792%num 26791%num ltac:(change(List.In lo_module_0_stmt_39404 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26791:
 low 64(Store.acc 26791%num(A.lane_store view))=
 if is_zero(Store.acc 26805%num(A.lane_store view))then low 64(Store.acc 26803%num(A.lane_store view))else low 64(Store.acc 26804%num(A.lane_store view)).
Proof. exact(mux_low 26791%num 26805%num 26804%num 26803%num ltac:(change(List.In lo_module_0_stmt_39393 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26803:
 low 64(Store.acc 26803%num(A.lane_store view))=
 if is_zero(Store.acc 26816%num(A.lane_store view))then low 64(Store.acc 26817%num(A.lane_store view))else low 64(Store.acc 26818%num(A.lane_store view)).
Proof. exact(mux_low 26803%num 26816%num 26818%num 26817%num ltac:(change(List.In lo_module_0_stmt_39383 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26817:
 low 64(Store.acc 26817%num(A.lane_store view))=
 if is_zero(Store.acc 26832%num(A.lane_store view))then low 64(Store.acc 26830%num(A.lane_store view))else low 64(Store.acc 26831%num(A.lane_store view)).
Proof. exact(mux_low 26817%num 26832%num 26831%num 26830%num ltac:(change(List.In lo_module_0_stmt_39369 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_26830:
 low 64(Store.acc 26830%num(A.lane_store view))=
 if is_zero(Store.acc 32743%num(A.lane_store view))then low 64(Store.acc 32746%num(A.lane_store view))else low 64(Store.acc 32747%num(A.lane_store view)).
Proof. exact(mux_low 26830%num 32743%num 32747%num 32746%num ltac:(change(List.In lo_module_0_stmt_32348 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32746:
 low 64(Store.acc 32746%num(A.lane_store view))=
 if is_zero(Store.acc 32768%num(A.lane_store view))then low 64(Store.acc 32771%num(A.lane_store view))else low 64(Store.acc 32772%num(A.lane_store view)).
Proof. exact(mux_low 32746%num 32768%num 32772%num 32771%num ltac:(change(List.In lo_module_0_stmt_32328 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32771:
 low 64(Store.acc 32771%num(A.lane_store view))=
 if is_zero(Store.acc 32793%num(A.lane_store view))then low 64(Store.acc 32796%num(A.lane_store view))else low 64(Store.acc 32797%num(A.lane_store view)).
Proof. exact(mux_low 32771%num 32793%num 32797%num 32796%num ltac:(change(List.In lo_module_0_stmt_32308 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32796:
 low 64(Store.acc 32796%num(A.lane_store view))=
 if is_zero(Store.acc 32818%num(A.lane_store view))then low 64(Store.acc 32821%num(A.lane_store view))else low 64(Store.acc 32822%num(A.lane_store view)).
Proof. exact(mux_low 32796%num 32818%num 32822%num 32821%num ltac:(change(List.In lo_module_0_stmt_32288 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32821:
 low 64(Store.acc 32821%num(A.lane_store view))=
 if is_zero(Store.acc 32843%num(A.lane_store view))then low 64(Store.acc 32846%num(A.lane_store view))else low 64(Store.acc 32847%num(A.lane_store view)).
Proof. exact(mux_low 32821%num 32843%num 32847%num 32846%num ltac:(change(List.In lo_module_0_stmt_32268 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32846:
 low 64(Store.acc 32846%num(A.lane_store view))=
 if is_zero(Store.acc 32868%num(A.lane_store view))then low 64(Store.acc 32871%num(A.lane_store view))else low 64(Store.acc 32872%num(A.lane_store view)).
Proof. exact(mux_low 32846%num 32868%num 32872%num 32871%num ltac:(change(List.In lo_module_0_stmt_32248 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32871:
 low 64(Store.acc 32871%num(A.lane_store view))=
 if is_zero(Store.acc 32893%num(A.lane_store view))then low 64(Store.acc 32960%num(A.lane_store view))else low 64(Store.acc 32961%num(A.lane_store view)).
Proof. exact(mux_low 32871%num 32893%num 32961%num 32960%num ltac:(change(List.In lo_module_0_stmt_32196 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32960:
 low 64(Store.acc 32960%num(A.lane_store view))=
 if is_zero(Store.acc 33018%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 33084%num(A.lane_store view)).
Proof. exact(mux_low 32960%num 33018%num 33084%num 14718%num ltac:(change(List.In lo_module_0_stmt_32075 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32872:
 low 64(Store.acc 32872%num(A.lane_store view))=
 if is_zero(Store.acc 32880%num(A.lane_store view))then low 64(Store.acc 32871%num(A.lane_store view))else low 64(Store.acc 32882%num(A.lane_store view)).
Proof. exact(mux_low 32872%num 32880%num 32882%num 32871%num ltac:(change(List.In lo_module_0_stmt_32242 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32882:
 low 64(Store.acc 32882%num(A.lane_store view))=
 if is_zero(Store.acc 32884%num(A.lane_store view))then low 64(Store.acc 32871%num(A.lane_store view))else low 64(Store.acc 32886%num(A.lane_store view)).
Proof. exact(mux_low 32882%num 32884%num 32886%num 32871%num ltac:(change(List.In lo_module_0_stmt_32238 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32847:
 low 64(Store.acc 32847%num(A.lane_store view))=
 if is_zero(Store.acc 32855%num(A.lane_store view))then low 64(Store.acc 32846%num(A.lane_store view))else low 64(Store.acc 32857%num(A.lane_store view)).
Proof. exact(mux_low 32847%num 32855%num 32857%num 32846%num ltac:(change(List.In lo_module_0_stmt_32262 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32857:
 low 64(Store.acc 32857%num(A.lane_store view))=
 if is_zero(Store.acc 32859%num(A.lane_store view))then low 64(Store.acc 32846%num(A.lane_store view))else low 64(Store.acc 32861%num(A.lane_store view)).
Proof. exact(mux_low 32857%num 32859%num 32861%num 32846%num ltac:(change(List.In lo_module_0_stmt_32258 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32822:
 low 64(Store.acc 32822%num(A.lane_store view))=
 if is_zero(Store.acc 32830%num(A.lane_store view))then low 64(Store.acc 32821%num(A.lane_store view))else low 64(Store.acc 32832%num(A.lane_store view)).
Proof. exact(mux_low 32822%num 32830%num 32832%num 32821%num ltac:(change(List.In lo_module_0_stmt_32282 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32832:
 low 64(Store.acc 32832%num(A.lane_store view))=
 if is_zero(Store.acc 32834%num(A.lane_store view))then low 64(Store.acc 32821%num(A.lane_store view))else low 64(Store.acc 32836%num(A.lane_store view)).
Proof. exact(mux_low 32832%num 32834%num 32836%num 32821%num ltac:(change(List.In lo_module_0_stmt_32278 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32772:
 low 64(Store.acc 32772%num(A.lane_store view))=
 if is_zero(Store.acc 32780%num(A.lane_store view))then low 64(Store.acc 32771%num(A.lane_store view))else low 64(Store.acc 32782%num(A.lane_store view)).
Proof. exact(mux_low 32772%num 32780%num 32782%num 32771%num ltac:(change(List.In lo_module_0_stmt_32322 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32782:
 low 64(Store.acc 32782%num(A.lane_store view))=
 if is_zero(Store.acc 32784%num(A.lane_store view))then low 64(Store.acc 32771%num(A.lane_store view))else low 64(Store.acc 32786%num(A.lane_store view)).
Proof. exact(mux_low 32782%num 32784%num 32786%num 32771%num ltac:(change(List.In lo_module_0_stmt_32318 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32797:
 low 64(Store.acc 32797%num(A.lane_store view))=
 if is_zero(Store.acc 32805%num(A.lane_store view))then low 64(Store.acc 32796%num(A.lane_store view))else low 64(Store.acc 32807%num(A.lane_store view)).
Proof. exact(mux_low 32797%num 32805%num 32807%num 32796%num ltac:(change(List.In lo_module_0_stmt_32302 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32807:
 low 64(Store.acc 32807%num(A.lane_store view))=
 if is_zero(Store.acc 32809%num(A.lane_store view))then low 64(Store.acc 32796%num(A.lane_store view))else low 64(Store.acc 32811%num(A.lane_store view)).
Proof. exact(mux_low 32807%num 32809%num 32811%num 32796%num ltac:(change(List.In lo_module_0_stmt_32298 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32747:
 low 64(Store.acc 32747%num(A.lane_store view))=
 if is_zero(Store.acc 32755%num(A.lane_store view))then low 64(Store.acc 32746%num(A.lane_store view))else low 64(Store.acc 32757%num(A.lane_store view)).
Proof. exact(mux_low 32747%num 32755%num 32757%num 32746%num ltac:(change(List.In lo_module_0_stmt_32342 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Lemma value_32757:
 low 64(Store.acc 32757%num(A.lane_store view))=
 if is_zero(Store.acc 32759%num(A.lane_store view))then low 64(Store.acc 32746%num(A.lane_store view))else low 64(Store.acc 32761%num(A.lane_store view)).
Proof. exact(mux_low 32757%num 32759%num 32761%num 32746%num ltac:(change(List.In lo_module_0_stmt_32338 B.nodes);unfold B.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)). Qed.
Definition taken_node n:VarOrder.T:=nth 0%num[::32880%num;32855%num;32830%num;32780%num;32805%num;32755%num]n.
Definition success_node n:VarOrder.T:=nth 0%num[::32884%num;32859%num;32834%num;32784%num;32809%num;32759%num]n.
Definition target_node n:VarOrder.T:=nth 0%num[::32886%num;32861%num;32836%num;32786%num;32811%num;32761%num]n.
Lemma selected_0:
 is_zero(Store.acc 32868%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32880%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32884%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32886%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 0 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 0 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 0 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 0 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 0 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 0 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 0 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 0 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 0 view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 0 view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 0 view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 0 view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 0 view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 0 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 0 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Lemma selected_1:
 is_zero(Store.acc 32843%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32855%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32859%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32861%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 1 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 1 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 1 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 1 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 1 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 1 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 1 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 1 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 1 view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 1 view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 1 view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 1 view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 1 view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 1 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 1 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32818 ?Z32868 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Lemma selected_2:
 is_zero(Store.acc 32818%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32830%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32834%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32836%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 2 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 2 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 2 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 2 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 2 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 2 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 2 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 2 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 2 view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 2 view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 2 view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 2 view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 2 view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 2 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 2 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32793 ?Z32843 ?Z32868 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Lemma selected_3:
 is_zero(Store.acc 32768%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32780%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32784%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32786%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 3 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 3 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 3 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 3 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 3 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 3 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 3 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 3 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 3 view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 3 view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 3 view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 3 view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 3 view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 3 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 3 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Lemma selected_4:
 is_zero(Store.acc 32793%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32805%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32809%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32811%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 4 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 4 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 4 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 4 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 4 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 4 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 4 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 4 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32743:=G.family_excludes 4 view Logic.eq_refl Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 4 view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 4 view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 4 view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 4 view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 4 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 4 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32743 ?Z32768 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Lemma selected_5:
 is_zero(Store.acc 32743%num(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc 32755%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc 32759%num(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc 32761%num(A.lane_store view)).
Proof.
 move=>Selected.
 have Z20870:=G.family_excludes 5 view Logic.eq_refl Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=G.family_excludes 5 view Logic.eq_refl Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z26682:=G.family_excludes 5 view Logic.eq_refl Selected 26682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 53 right;left;reflexivity])Logic.eq_refl.
 have Z26736:=G.family_excludes 5 view Logic.eq_refl Selected 26736%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 54 right;left;reflexivity])Logic.eq_refl.
 have Z26790:=G.family_excludes 5 view Logic.eq_refl Selected 26790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 55 right;left;reflexivity])Logic.eq_refl.
 have Z26805:=G.family_excludes 5 view Logic.eq_refl Selected 26805%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 56 right;left;reflexivity])Logic.eq_refl.
 have Z26816:=G.family_excludes 5 view Logic.eq_refl Selected 26816%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;right;left;reflexivity)Logic.eq_refl.
 have Z26832:=G.family_excludes 5 view Logic.eq_refl Selected 26832%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 57 right;left;reflexivity])Logic.eq_refl.
 have Z32768:=G.family_excludes 5 view Logic.eq_refl Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 have Z32793:=G.family_excludes 5 view Logic.eq_refl Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 have Z32818:=G.family_excludes 5 view Logic.eq_refl Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 have Z32843:=G.family_excludes 5 view Logic.eq_refl Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 have Z32868:=G.family_excludes 5 view Logic.eq_refl Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 have Z32893:=G.family_excludes 5 view Logic.eq_refl Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 have Z33018:=G.family_excludes 5 view Logic.eq_refl Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 repeat first[progress rewrite ?value_15239 ?value_20868 ?value_21068 ?value_26680 ?value_26734 ?value_26791 ?value_26803 ?value_26817 ?value_26830 ?value_32746 ?value_32771 ?value_32796 ?value_32821 ?value_32846 ?value_32871 ?value_32960 ?value_32872 ?value_32882 ?value_32847 ?value_32857 ?value_32822 ?value_32832 ?value_32772 ?value_32782 ?value_32797 ?value_32807 ?value_32747 ?value_32757 ?Selected ?Z20870 ?Z21070 ?Z26682 ?Z26736 ?Z26790 ?Z26805 ?Z26816 ?Z26832 ?Z32768 ?Z32793 ?Z32818 ?Z32843 ?Z32868 ?Z32893 ?Z33018|progress rewrite ?is_zero_singleton].
 reflexivity.
Qed.
Theorem selected_inner n:n<6 ->
 is_zero(Store.acc(ReferenceBranchSelection.ReferenceBranchSelection.guard n)(A.lane_store view))=false ->
 low 64(Store.acc 15239%num(A.lane_store view))=
 if is_zero(Store.acc(taken_node n)(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else
 if is_zero(Store.acc(success_node n)(A.lane_store view))then low 64(Store.acc 14718%num(A.lane_store view))else low 64(Store.acc(target_node n)(A.lane_store view)).
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact selected_0.
 - exact selected_1.
 - exact selected_2.
 - exact selected_3.
 - exact selected_4.
 - exact selected_5.
Qed.
End Actual.
Print Assumptions selected_inner.
End ReferenceBranchExplicitPC.
