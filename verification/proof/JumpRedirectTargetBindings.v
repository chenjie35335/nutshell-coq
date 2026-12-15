From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts OriginalX0Assertion DUTAdd64Membership TLBRegisterProjection.
From NutProof Require ReferenceRFActiveEffectBindings ActualSelectedNodeEquations CSRReadPairCertificates TypeFlowCertificates ActualRegisterLane ActualFlatEdgeView.
Module JumpRedirectTargetBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21676;lo_module_0_stmt_21679;lo_module_0_stmt_21763;lo_module_0_stmt_55867;lo_module_0_stmt_56332;lo_module_0_stmt_56559;lo_module_0_stmt_64542;lo_module_0_stmt_15580;lo_module_0_stmt_56178].
Definition positions:seq nat:=[::21676;21679;21763;55867;56332;56559;64542;15580;56178].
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
Definition fields:seq(VarOrder.T*fgtyp):=[::(41782%num,Fuint 39);(41783%num,Fuint 39);(41778%num,Fuint 39);(41779%num,Fuint 39);(41701%num,Fuint 39);(8314%num,Fuint 39);(7560%num,Fuint 39);(7917%num,Fuint 39);(8161%num,Fuint 39);(1327%num,Fuint 39);(1328%num,Fuint 39);(46586%num,Fuint 39)].



Definition frontier:seq(VarOrder.T*fgtyp):=[::(41782%num,Fuint 39);(41783%num,Fuint 39);(41779%num,Fuint 39);(8314%num,Fuint 39);(7560%num,Fuint 39);(7917%num,Fuint 39);(8161%num,Fuint 39);(1327%num,Fuint 39);(1328%num,Fuint 39);(46586%num,Fuint 39)].
Lemma frontier_initial:all(fun field=>TE.vtyp field.1(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==field.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frontier_frames:all(fun field=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside field.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21676;lo_module_0_stmt_21679;lo_module_0_stmt_56178].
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


Definition decl_prefix:=take 56116 lo_module_0_stmts.
Definition decl_suffix:=drop 56117 lo_module_0_stmts.
Lemma decl_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 56116=(@Sreg VarOrder.T(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 7560%num 39 1298%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma decl_bound:56116<size lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_split:lo_module_0_stmts=decl_prefix++(@Sreg VarOrder.T(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register 7560%num 39 1298%num))::decl_suffix.
Proof. rewrite(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ decl_bound)decl_nth. reflexivity. Qed.
Definition drive_prefix:=take 56783 lo_module_0_stmts.
Definition drive_suffix:=drop 56784 lo_module_0_stmts.
Lemma drive_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 56783=(@Sfcnct VarOrder.T 7560%num(@Eref VarOrder.T 7559%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma drive_bound:56783<size lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma drive_split:lo_module_0_stmts=drive_prefix++(@Sfcnct VarOrder.T 7560%num(@Eref VarOrder.T 7559%num))::drive_suffix.
Proof. rewrite(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ drive_bound)drive_nth. reflexivity. Qed.
Lemma is_reg:7560%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_before:all(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 7560%num)decl_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_after:all(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 7560%num)decl_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma drive_after:all(register_outside 7560%num)drive_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_known:7560%num \in NutCoreStatic.nut_initial_known.
Proof. vm_compute;reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 7560%num)NutCoreStatic.nut_pending.
Proof.
 apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(NutCoreStatic.nut_pending_targets_disjoint_initial_known 7560%num Member(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ initial_known)).
Qed.
End JumpRedirectTargetBindings.
