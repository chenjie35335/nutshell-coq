From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates TypeFlowCertificates ActualRegisterLane ActualFlatEdgeView.
Module ALUPredictionTypes.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17066;lo_module_0_stmt_17123;lo_module_0_stmt_17067;lo_module_0_stmt_17068;lo_module_0_stmt_17007;lo_module_0_stmt_17062;lo_module_0_stmt_17063;lo_module_0_stmt_17071;lo_module_0_stmt_17069;lo_module_0_stmt_17010;lo_module_0_stmt_16999;lo_module_0_stmt_17000;lo_module_0_stmt_17001;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17008;lo_module_0_stmt_17009;lo_module_0_stmt_17011;lo_module_0_stmt_17072;lo_module_0_stmt_17074;lo_module_0_stmt_17070;lo_module_0_stmt_17073;lo_module_0_stmt_17075;lo_module_0_stmt_17077;lo_module_0_stmt_17076;lo_module_0_stmt_17078;lo_module_0_stmt_17083;lo_module_0_stmt_17064;lo_module_0_stmt_17065;lo_module_0_stmt_17084;lo_module_0_stmt_17085;lo_module_0_stmt_17086;lo_module_0_stmt_17087;lo_module_0_stmt_17088;lo_module_0_stmt_17089;lo_module_0_stmt_17090].
Definition positions:seq nat:=[::17066;17123;17067;17068;17007;17062;17063;17071;17069;17010;16999;17000;17001;17002;17003;17004;17005;17006;17008;17009;17011;17072;17074;17070;17073;17075;17077;17076;17078;17083;17064;17065;17084;17085;17086;17087;17088;17089;17090].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41621%num,Fuint 1);(45637%num,Fuint 1);(45756%num,Fuint 1);(45575%num,Fuint 1);(45785%num,Fuint 1);(45784%num,Fuint 1);(45783%num,Fuint 1);(45787%num,Fuint 1);(45786%num,Fuint 1);(41782%num,Fuint 39);(41613%num,Fuint 39)].



Definition frontier:seq(VarOrder.T*fgtyp):=[::(41581%num,Fuint 4);(41613%num,Fuint 39);(41617%num,Fuint 7);(41618%num,Fuint 64);(41619%num,Fuint 64);(41621%num,Fuint 1);(41782%num,Fuint 39)].
Lemma frontier_initial:all(fun field=>TE.vtyp field.1(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==field.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frontier_frames:all(fun field=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside field.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17066;lo_module_0_stmt_17123;lo_module_0_stmt_17067;lo_module_0_stmt_17068;lo_module_0_stmt_17007;lo_module_0_stmt_17062;lo_module_0_stmt_17063;lo_module_0_stmt_17071;lo_module_0_stmt_17069;lo_module_0_stmt_17010;lo_module_0_stmt_16999;lo_module_0_stmt_17000;lo_module_0_stmt_17001;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17008;lo_module_0_stmt_17009;lo_module_0_stmt_17011;lo_module_0_stmt_17072;lo_module_0_stmt_17074;lo_module_0_stmt_17070;lo_module_0_stmt_17073;lo_module_0_stmt_17075;lo_module_0_stmt_17077;lo_module_0_stmt_17076;lo_module_0_stmt_17078;lo_module_0_stmt_17083;lo_module_0_stmt_17064;lo_module_0_stmt_17065;lo_module_0_stmt_17084;lo_module_0_stmt_17085;lo_module_0_stmt_17086;lo_module_0_stmt_17087;lo_module_0_stmt_17088;lo_module_0_stmt_17089;lo_module_0_stmt_17090].
Lemma nodes_members:List.Forall(fun st=>List.In st statements)nodes.
Proof. unfold nodes;repeat(apply List.Forall_cons;[cbn[statements List.In];tauto|]);constructor. Qed.
Lemma node_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Lemma checked_fields:all(fun item=>NutProof.TypeFlowCertificates.check_type_targets[::item.1]item.2(NutProof.TypeFlowCertificates.propagate_node_types nodes(NutProof.TypeFlowCertificates.frontier_type_table frontier)))fields=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontier_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)frontier ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frontier_initial Member.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frontier_frames Member.
 cbn[fst snd]in Initial,Frame. move/eqP:Initial=>Initial.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id typ Initial Frame).
Qed.
Lemma node_pending st:List.In st nodes ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. exact(pending st(proj1(List.Forall_forall _ _)nodes_members st Member)). Qed.
Lemma field_type {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. apply(NutProof.TypeFlowCertificates.checked_type_targets_sound frontier nodes[::id]typ(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key kind]InFront. exact(frontier_type view key kind InFront).
 - apply(NutProof.TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes node_tags node_pending).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ checked_fields Member).
 - left;reflexivity.
Qed.
End ALUPredictionTypes.
