From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates TypeFlowCertificates ActualRegisterLane ActualFlatEdgeView.
Module IBFBranchIndexSequentialTypes.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9832;lo_module_0_stmt_9833;lo_module_0_stmt_9834;lo_module_0_stmt_9835;lo_module_0_stmt_9836;lo_module_0_stmt_9837;lo_module_0_stmt_9852;lo_module_0_stmt_9853;lo_module_0_stmt_9854;lo_module_0_stmt_9857;lo_module_0_stmt_9858;lo_module_0_stmt_9859;lo_module_0_stmt_9860;lo_module_0_stmt_9861;lo_module_0_stmt_9862;lo_module_0_stmt_9875;lo_module_0_stmt_9876;lo_module_0_stmt_9877;lo_module_0_stmt_9878;lo_module_0_stmt_9879;lo_module_0_stmt_9880;lo_module_0_stmt_9904;lo_module_0_stmt_9905;lo_module_0_stmt_9911;lo_module_0_stmt_9915;lo_module_0_stmt_9922;lo_module_0_stmt_9931;lo_module_0_stmt_9940;lo_module_0_stmt_9949;lo_module_0_stmt_9947;lo_module_0_stmt_9948;lo_module_0_stmt_9735;lo_module_0_stmt_9950;lo_module_0_stmt_9951;lo_module_0_stmt_9952;lo_module_0_stmt_9955;lo_module_0_stmt_9956;lo_module_0_stmt_9957;lo_module_0_stmt_9958].
Definition positions:seq nat:=[::9832;9833;9834;9835;9836;9837;9852;9853;9854;9857;9858;9859;9860;9861;9862;9875;9876;9877;9878;9879;9880;9904;9905;9911;9915;9922;9931;9940;9949;9947;9948;9735;9950;9951;9952;9955;9956;9957;9958].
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
Definition fields:seq(VarOrder.T*fgtyp):=[::(51298%num,Fuint 39);(51299%num,Fuint 39);(51330%num,Fuint 39);(51332%num,Fuint 40);(51324%num,Fuint 1);(51329%num,Fuint 1);(51328%num,Fuint 1);(51323%num,Fuint 1);(51325%num,Fuint 1);(51322%num,Fuint 1);(51321%num,Fuint 1);(51296%num,Fuint 1)].



Definition frontier:seq(VarOrder.T*fgtyp):=[::(46564%num,Fuint 39);(46566%num,Fuint 39);(51286%num,Fuint 39);(51288%num,Fuint 39)].
Lemma frontier_initial:all(fun field=>TE.vtyp field.1(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==field.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frontier_frames:all(fun field=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside field.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9832;lo_module_0_stmt_9833;lo_module_0_stmt_9834;lo_module_0_stmt_9835;lo_module_0_stmt_9836;lo_module_0_stmt_9837;lo_module_0_stmt_9852;lo_module_0_stmt_9853;lo_module_0_stmt_9854;lo_module_0_stmt_9857;lo_module_0_stmt_9858;lo_module_0_stmt_9859;lo_module_0_stmt_9860;lo_module_0_stmt_9861;lo_module_0_stmt_9862;lo_module_0_stmt_9875;lo_module_0_stmt_9876;lo_module_0_stmt_9877;lo_module_0_stmt_9878;lo_module_0_stmt_9879;lo_module_0_stmt_9880;lo_module_0_stmt_9904;lo_module_0_stmt_9905;lo_module_0_stmt_9911;lo_module_0_stmt_9915;lo_module_0_stmt_9922;lo_module_0_stmt_9931;lo_module_0_stmt_9940;lo_module_0_stmt_9949;lo_module_0_stmt_9947;lo_module_0_stmt_9948;lo_module_0_stmt_9735;lo_module_0_stmt_9950;lo_module_0_stmt_9951;lo_module_0_stmt_9952;lo_module_0_stmt_9955;lo_module_0_stmt_9956;lo_module_0_stmt_9957;lo_module_0_stmt_9958].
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
End IBFBranchIndexSequentialTypes.
