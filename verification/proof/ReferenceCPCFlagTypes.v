From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates ReferenceAddPathTypeMembers TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ActualSelectedNodeEquations.
Module ReferenceCPCFlagTypes.


Definition fields:seq(VarOrder.T*fgtyp):=[::].
Definition positions:seq nat:=[::32036;32074;32157;32195;32237;32241;32247;32257;32261;32267;32277;32281;32287;32297;32301;32307;32317;32321;32327;32337;32341;32347;39368;39382;39392;39403;39448;39454;39498;39504;45326;45333;45552;45559;51134;51135;51139;51140;51141;51142;51146;51147;51151;51152;51153;51154;51155;51156;51157;51158].
Definition nodes:seq(LoCircuit.LoCircuit.stmt):=[::lo_module_0_stmt_32036;lo_module_0_stmt_32074;lo_module_0_stmt_32157;lo_module_0_stmt_32195;lo_module_0_stmt_32237;lo_module_0_stmt_32241;lo_module_0_stmt_32247;lo_module_0_stmt_32257;lo_module_0_stmt_32261;lo_module_0_stmt_32267;lo_module_0_stmt_32277;lo_module_0_stmt_32281;lo_module_0_stmt_32287;lo_module_0_stmt_32297;lo_module_0_stmt_32301;lo_module_0_stmt_32307;lo_module_0_stmt_32317;lo_module_0_stmt_32321;lo_module_0_stmt_32327;lo_module_0_stmt_32337;lo_module_0_stmt_32341;lo_module_0_stmt_32347;lo_module_0_stmt_39368;lo_module_0_stmt_39382;lo_module_0_stmt_39392;lo_module_0_stmt_39403;lo_module_0_stmt_39448;lo_module_0_stmt_39454;lo_module_0_stmt_39498;lo_module_0_stmt_39504;lo_module_0_stmt_45326;lo_module_0_stmt_45333;lo_module_0_stmt_45552;lo_module_0_stmt_45559;lo_module_0_stmt_51134;lo_module_0_stmt_51135;lo_module_0_stmt_51139;lo_module_0_stmt_51140;lo_module_0_stmt_51141;lo_module_0_stmt_51142;lo_module_0_stmt_51146;lo_module_0_stmt_51147;lo_module_0_stmt_51151;lo_module_0_stmt_51152;lo_module_0_stmt_51153;lo_module_0_stmt_51154;lo_module_0_stmt_51155;lo_module_0_stmt_51156;lo_module_0_stmt_51157;lo_module_0_stmt_51158].
Definition source_at position:=nth(@Sskip VarOrder.T)(segment_source_table(Nat.div position 128))(Nat.modulo position 128).
Lemma source_certificate:nodes=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid:all(fun position=>(Nat.modulo position 128<size(segment_source_table(Nat.div position 128)))&&type_source_has_leaf(Nat.div position 128)segment_source_tree)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets:seq VarOrder.T:=[::15246%num;15247%num;15248%num;15249%num;15250%num;20871%num;20872%num;21071%num;21072%num;26683%num;26684%num;26737%num;26738%num;26793%num;26806%num;26819%num;26833%num].
Lemma flow:check_type_targets targets(Fuint 1)(propagate_node_types nodes(frontier_type_table fields))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending TE.vtyp.
Lemma member st:List.In st nodes ->List.In st lo_module_0_stmts.
Proof.
 rewrite source_certificate. move=>Member. apply List.in_map_iff in Member as[position[Same Member]]. subst st.
 have/andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div position 128)Has).
 exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound).
Qed.
Theorem actual_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>TargetMember.
 apply(checked_type_targets_sound fields nodes targets(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[identifier typ]Member.
   have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
   have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
   cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
   exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
 - apply(formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. move=>st Member. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have Actual:=member st Member. destruct st;try discriminate Tag.
   apply(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply snode_is_pending. exact Actual.
 - exact flow.
 - exact TargetMember.
Qed.
Print Assumptions actual_type.
End ReferenceCPCFlagTypes.
