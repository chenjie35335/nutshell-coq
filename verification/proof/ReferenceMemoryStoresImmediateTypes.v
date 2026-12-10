From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates ReferenceAddPathTypeMembers TypeFlowCertificates.
From NutProof Require ReferenceRFIndexedRead ReferenceRFSharedTypeCertificates OriginalX0Assertion.
From NutProof Require ReferenceMemoryInstructionView.
Module ReferenceMemoryStoresImmediateTypes.
Definition positions:seq nat:=[::24856;24857;24858;24859;24860;24861;24862;24863;24864;24865;24868;24871;24874;24877;24878;24879;24880;24881;24882;24883;24884;24887;24888;24867;24947;24950;24949;24948;24951;24942;24945;24944;24943;24946;24937;24940;24939;24938;24941].
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_24856;lo_module_0_stmt_24857;lo_module_0_stmt_24858;lo_module_0_stmt_24859;lo_module_0_stmt_24860;lo_module_0_stmt_24861;lo_module_0_stmt_24862;lo_module_0_stmt_24863;lo_module_0_stmt_24864;lo_module_0_stmt_24865;lo_module_0_stmt_24868;lo_module_0_stmt_24871;lo_module_0_stmt_24874;lo_module_0_stmt_24877;lo_module_0_stmt_24878;lo_module_0_stmt_24879;lo_module_0_stmt_24880;lo_module_0_stmt_24881;lo_module_0_stmt_24882;lo_module_0_stmt_24883;lo_module_0_stmt_24884;lo_module_0_stmt_24887;lo_module_0_stmt_24888;lo_module_0_stmt_24867;lo_module_0_stmt_24947;lo_module_0_stmt_24950;lo_module_0_stmt_24949;lo_module_0_stmt_24948;lo_module_0_stmt_24951;lo_module_0_stmt_24942;lo_module_0_stmt_24945;lo_module_0_stmt_24944;lo_module_0_stmt_24943;lo_module_0_stmt_24946;lo_module_0_stmt_24937;lo_module_0_stmt_24940;lo_module_0_stmt_24939;lo_module_0_stmt_24938;lo_module_0_stmt_24941].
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
Definition frontier:seq(VarOrder.T*fgtyp):=[::(14936%num,Fuint 32)].
Definition targets5:seq VarOrder.T:=[::39696%num;39746%num;39747%num;39748%num;39749%num;39750%num;39751%num;39752%num;39753%num;39754%num].
Lemma certificate5:check_type_targets targets5(Fuint 5)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets7:seq VarOrder.T:=[::39697%num;39759%num;39760%num;39761%num;39762%num;39763%num;39764%num;39765%num;39766%num;39767%num].
Lemma certificate7:check_type_targets targets7(Fuint 7)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets12:seq VarOrder.T:=[::39742%num;28343%num;39702%num;39698%num;39692%num].
Lemma certificate12:check_type_targets targets12(Fuint 12)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets32:seq VarOrder.T:=[::14936%num].
Lemma certificate32:check_type_targets targets32(Fuint 32)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets52:seq VarOrder.T:=[::39743%num;39703%num;39699%num;39693%num].
Lemma certificate52:check_type_targets targets52(Fuint 52)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Definition targets64:seq VarOrder.T:=[::39412%num;39438%num;39440%num;39442%num].
Lemma certificate64:check_type_targets targets64(Fuint 64)(propagate_node_types nodes(frontier_type_table frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma frontiers:frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontier.
Proof. constructor;[exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)|constructor]. Qed.
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)nodes ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _(pending _ Member)). Qed.
Lemma type_equations:List.Forall(type_node_equation(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))nodes.
Proof.
 apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st Member. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
 destruct st;try discriminate Tag. exact(equation _ _ Member).
Qed.
Local Opaque propagate_node_types frontier_type_table nodes frontier.
Lemma node5 id:List.In id targets5 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof. exact(checked_type_targets_sound frontier nodes targets5(Fuint 5)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate5 id). Qed.
Lemma node7 id:List.In id targets7 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
Proof. exact(checked_type_targets_sound frontier nodes targets7(Fuint 7)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate7 id). Qed.
Lemma node12 id:List.In id targets12 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. exact(checked_type_targets_sound frontier nodes targets12(Fuint 12)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate12 id). Qed.
Lemma node32 id:List.In id targets32 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. exact(checked_type_targets_sound frontier nodes targets32(Fuint 32)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate32 id). Qed.
Lemma node52 id:List.In id targets52 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 52.
Proof. exact(checked_type_targets_sound frontier nodes targets52(Fuint 52)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate52 id). Qed.
Lemma node64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. exact(checked_type_targets_sound frontier nodes targets64(Fuint 64)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)frontiers type_equations certificate64 id). Qed.
End Actual.
Print Assumptions node64.
End ReferenceMemoryStoresImmediateTypes.
