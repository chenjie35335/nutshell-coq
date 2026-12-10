From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers TypeFlowCertificates.
From NutProof Require ReferenceRFIndexedRead ReferenceRFSharedTypeCertificates OriginalX0Assertion.
Module ReferenceMemoryStoreDoubleDataTypes.
Definition positions:seq nat:=[::42503;41429;39356;38149;37447;35091;34771;34468;34763;34764;35064;35084;35384;35404;37740;37760;38442;39357;41722;42504;51674;51788;37446].
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_42503;lo_module_0_stmt_41429;lo_module_0_stmt_39356;lo_module_0_stmt_38149;lo_module_0_stmt_37447;lo_module_0_stmt_35091;lo_module_0_stmt_34771;lo_module_0_stmt_34468;lo_module_0_stmt_34763;lo_module_0_stmt_34764;lo_module_0_stmt_35064;lo_module_0_stmt_35084;lo_module_0_stmt_35384;lo_module_0_stmt_35404;lo_module_0_stmt_37740;lo_module_0_stmt_37760;lo_module_0_stmt_38442;lo_module_0_stmt_39357;lo_module_0_stmt_41722;lo_module_0_stmt_42504;lo_module_0_stmt_51674;lo_module_0_stmt_51788;lo_module_0_stmt_37446].
Definition source_at position:=nth(@Sskip VarOrder.T)(segment_source_table(Nat.div position 128))(Nat.modulo position 128).
Lemma rows:nodes=map source_at positions.
Proof. vm_compute;reflexivity. Qed.
Lemma positions_valid:all(fun position=>(Nat.modulo position 128<size(segment_source_table(Nat.div position 128))) && type_source_has_leaf(Nat.div position 128)segment_source_tree)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all OriginalX0Assertion.x0_pending_filter nodes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st nodes ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite rows in Member. apply List.in_map_iff in Member as[position[Same Member]]. subst st.
   have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
   rewrite <-segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div position 128)Has).
   exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Definition frontier:seq(VarOrder.T*fgtyp):=[::(22466%num,Fuint 64);(26845%num,Fuint 64);(23906%num,Fuint 64)].
Definition targets64:seq VarOrder.T:=[::22466%num;23904%num;24548%num;26843%num;28137%num;14680%num;30545%num;30546%num;30296%num;30297%num;28096%num;28097%num;27560%num;26842%num;24547%num;23903%num;14681%num;14542%num;10269%num;28340%num].
Definition targets32:seq VarOrder.T:=[::27561%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma certificate32:check_type_targets targets32(Fuint 32)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontiers:frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
Proof.
 unfold frontier_type_facts,frontier.
 repeat(apply List.Forall_cons;[apply ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type;apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;vm_compute;reflexivity|]);constructor.
Qed.
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)nodes ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(pending _ Member)). Qed.
Lemma type_equations:List.Forall(type_node_equation(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))nodes.
Proof.
 apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
 destruct st;try discriminate Tag. exact(equation _ _ Member).
Qed.
Local Opaque propagate_node_types frontier_type_table nodes frontier.
Lemma node64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound frontier nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate64 id). Qed.
Lemma node32 id:List.In id targets32 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. exact(checked_type_targets_sound frontier nodes targets32(Fuint 32)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate32 id). Qed.
End Actual.
Print Assumptions node64.
End ReferenceMemoryStoreDoubleDataTypes.
