From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane ActualFlatEdgeView.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings.
Module FetchQueueFields.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(47263%num,Fuint 2);(47261%num,Fuint 2);(47259%num,Fuint 1);(46316%num,Fuint 1);(46398%num,Fuint 1);(46318%num,Fuint 1);(46587%num,Fuint 1);(46569%num,Fuint 1);(46399%num,Fuint 1);(46396%num,Fuint 64);(46394%num,Fuint 39);(46567%num,Fuint 64);(46568%num,Fuint 64);(46565%num,Fuint 39);(46566%num,Fuint 39);(47731%num,Fuint 64);(47614%num,Fuint 64);(47497%num,Fuint 64);(47380%num,Fuint 64);(47728%num,Fuint 39);(47611%num,Fuint 39);(47494%num,Fuint 39);(47377%num,Fuint 39)].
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

Definition connections : seq (nat*(VarOrder.T*VarOrder.T)) := [::(14656,(46587%num,47774%num));(14657,(46569%num,47773%num));(15767,(46316%num,46315%num));(15726,(46398%num,46397%num));(15766,(46318%num,46317%num));(15725,(46399%num,1343%num));(14658,(46567%num,47772%num));(15597,(46568%num,46567%num));(14659,(46565%num,47771%num));(15598,(46566%num,46565%num))].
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
From NutProof Require Import NutCoreStatic.
Definition registers := [::47263%num;47261%num;47259%num;47731%num;47614%num;47497%num;47380%num;47728%num;47611%num;47494%num;47377%num].
Lemma known_registers : all(fun id=>id \in nut_initial_known)registers=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque LoCircuit.LoCircuit.pending nut_initial_known.
Lemma register_pending_frame id : List.In id registers ->all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. intro Member. have Known:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ known_registers Member.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. intro Target.
 exact(nut_pending_targets_disjoint_initial_known id Target(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known)).
Qed.
Print Assumptions register_pending_frame.
End FetchQueueFields.

