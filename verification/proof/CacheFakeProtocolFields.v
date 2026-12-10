From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane ActualFlatEdgeView.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings.
Module CacheFakeProtocolFields.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(5591%num,Fuint 3);(5589%num,Fuint 1);(5587%num,Fuint 1);(5585%num,Fuint 1);(140%num,Fuint 2);(156%num,Fuint 1);(187%num,Fuint 1);(142%num,Fuint 1);(185%num,Fuint 1);(138%num,Fuint 1);(1409%num,Fuint 1);(1397%num,Fuint 1);(136%num,Fuint 1);(116%num,Fuint 1);(307%num,Fuint 1);(295%num,Fuint 1);(114%num,Fuint 1);(157%num,Fuint 1)].
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Print Assumptions field_type.

Definition connections : seq (nat*(VarOrder.T*VarOrder.T)) := [::(59226,(187%num,5597%num));(59227,(185%num,5596%num));(59231,(1409%num,5593%num));(59242,(307%num,5592%num));(65035,(136%num,135%num));(65046,(114%num,113%num))].
Lemma connection_rows : List.Forall(fun row=>( reference_type_position_statement (Nat.div row.1 128,Nat.modulo row.1 128))=@Sfcnct VarOrder.T row.2.1(@Eref VarOrder.T row.2.2))connections.
Proof. repeat constructor. Qed.
Lemma connection_positions : all(fun row=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div row.1 128,Nat.modulo row.1 128))connections=true.
Proof. vm_compute. reflexivity. Qed.
Lemma connection_filters : all(fun row=>~~(row.2.1 \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts))connections=true.
Proof. vm_compute. reflexivity. Qed.
Lemma connection_pending position sink source : List.In(position,(sink,source))connections ->
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Member.
 have Row:= (proj1 (List.Forall_forall _ _) connection_rows) _ Member.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ connection_positions Member.
 have Filter:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ connection_filters Member.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (Nat.div position 128,Nat.modulo position 128)Valid.
 rewrite Row in Actual. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. exact(conj Actual Filter).
Qed.
Print Assumptions connection_pending.
End CacheFakeProtocolFields.
