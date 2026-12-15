From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates ReferenceAddPathTypeMembers TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations ReferenceArchitecturalPCNextTypes.
Module ReferenceMSequentialPCTypes.

Import NutProof.ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.
Lemma flow64:check_type_targets[::15240%num;15239%num;14811%num](Fuint 64)(propagate_node_types nodes(frontier_type_table fields))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma flow66:check_type_targets[::14812%num](Fuint 66)(propagate_node_types nodes(frontier_type_table fields))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending TE.vtyp.
Theorem actual_types targets typ
 (Check:check_type_targets targets typ(propagate_node_types nodes(frontier_type_table fields))=true)
 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id:
 List.In id targets -> TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. apply(checked_type_targets_sound fields nodes targets typ(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[identifier fieldtyp]FieldMember.
   have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types FieldMember.
   have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames FieldMember.
   cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
   exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier fieldtyp Initial Outside).
 - apply(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. move=>st NodeMember. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags NodeMember.
   have Actual:=member st NodeMember. destruct st;try discriminate Tag.
   apply(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply snode_is_pending. exact Actual.
 - exact Check.
 - exact Member.
Qed.
End ReferenceMSequentialPCTypes.
