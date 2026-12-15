From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates TypeFlowCertificates ActualRegisterLane ActualFlatEdgeView.
Module IBFOutputWordTypes.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9709;lo_module_0_stmt_9711;lo_module_0_stmt_9717;lo_module_0_stmt_9718;lo_module_0_stmt_9720;lo_module_0_stmt_9721;lo_module_0_stmt_9722;lo_module_0_stmt_9724;lo_module_0_stmt_9725;lo_module_0_stmt_9726;lo_module_0_stmt_9728;lo_module_0_stmt_9729;lo_module_0_stmt_9730;lo_module_0_stmt_9731;lo_module_0_stmt_9732;lo_module_0_stmt_9733].
Definition positions:seq nat:=[::9709;9711;9717;9718;9720;9721;9722;9724;9725;9726;9728;9729;9730;9731;9732;9733].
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
Definition fields:seq(VarOrder.T*fgtyp):=[::(51300%num,Fuint 32);(47213%num,Fuint 64)].



Definition frontier:seq(VarOrder.T*fgtyp):=[::(47213%num,Fuint 64);(51284%num,Fuint 16)].
Lemma frontier_initial:all(fun field=>TE.vtyp field.1(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==field.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frontier_frames:all(fun field=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside field.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9709;lo_module_0_stmt_9711;lo_module_0_stmt_9717;lo_module_0_stmt_9718;lo_module_0_stmt_9720;lo_module_0_stmt_9721;lo_module_0_stmt_9722;lo_module_0_stmt_9724;lo_module_0_stmt_9725;lo_module_0_stmt_9726;lo_module_0_stmt_9728;lo_module_0_stmt_9729;lo_module_0_stmt_9730;lo_module_0_stmt_9731;lo_module_0_stmt_9732;lo_module_0_stmt_9733].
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
End IBFOutputWordTypes.
