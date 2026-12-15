From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts ReferenceArchitecturalPCNextTypes ReferenceJALGuardExclusion ReferenceJALRGuardExclusion TypeFlowCertificates ReferencePCExactNextPriority OriginalALUAssertion.

From NutProof Require ReferenceCBGuardExclusion ReferenceCBTargetArithmetic ReferenceCBDecision ReferenceBranchGuardExclusion ReferenceBranchSelection ReferenceBranchActualComparison.
Module ReferenceCBExplicitTarget.








Definition fields:seq VarOrder.T:=[::26747%num;26693%num;14718%num;20868%num;20869%num;21068%num;21069%num;26680%num;26681%num;26734%num;26735%num;26791%num;26792%num;26803%num;26804%num;26817%num;26818%num;26830%num;26831%num;32746%num;32747%num;32757%num;32761%num;32771%num;32772%num;32782%num;32786%num;32796%num;32797%num;32807%num;32811%num;32821%num;32822%num;32832%num;32836%num;32846%num;32847%num;32857%num;32861%num;32871%num;32872%num;32882%num;32886%num;32960%num;32961%num;33084%num].
Lemma flow:TypeFlowCertificates.check_type_targets fields(Fuint 64)(TypeFlowCertificates.propagate_node_types NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes(TypeFlowCertificates.frontier_type_table NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.



Definition output op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26735%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26681%num end.
Definition previous_target op:VarOrder.T:=match op with NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26734%num|NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26680%num end.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field id:List.In id fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(NutProof.ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types fields(Fuint 64)flow view id). Qed.
Lemma mux_low sink guard left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes ->
 List.In left fields ->List.In right fields ->
 low 64(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(if is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Member Left Right.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ ltac:(apply OriginalALUAssertion.snode_is_pending;exact(NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.member _ Member)).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field left Left)(field right Right)!zext0 in Value.
 rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 64)).
 case:(is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem branch_mux op:
 low 64(Store.acc(output op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 if is_zero(Store.acc(NutProof.ReferenceCBDecision.ReferenceCBDecision.condition op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(Store.acc(previous_target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else low 64(Store.acc(NutProof.ReferenceCBTargetArithmetic.ReferenceCBTargetArithmetic.target op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct op.
 - exact(mux_low 26735%num 26748%num 26747%num 26734%num ltac:(change(List.In lo_module_0_stmt_39449 NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes);unfold NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
 - exact(mux_low 26681%num 26694%num 26693%num 26680%num ltac:(change(List.In lo_module_0_stmt_39499 NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes);unfold NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes;repeat(first[left;reflexivity|right]))ltac:(cbn[fields List.In];tauto)ltac:(cbn[fields List.In];tauto)).
Qed.
End Actual.
Print Assumptions branch_mux.
End ReferenceCBExplicitTarget.
