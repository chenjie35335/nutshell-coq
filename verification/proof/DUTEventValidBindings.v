From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection.
From NutProof Require DUTFrontendOpcodeBindings ActualRegisterLane.
Module DUTEventValidBindings.

Definition reg(delay:bool):VarOrder.T:=if delay then 41925%num else 41924%num.
Definition source(delay:bool):VarOrder.T:=if delay then 41924%num else 41926%num.
Definition driver delay:fexpr VarOrder.T:=@Emux VarOrder.T(@Eref VarOrder.T 41544%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T(source delay)).
Definition positions:seq nat:=[::21384;21406;21852;55858;55948;56276;56674;20861;20862;20863;22013].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21384;lo_module_0_stmt_21406;lo_module_0_stmt_21852;lo_module_0_stmt_55858;lo_module_0_stmt_55948;lo_module_0_stmt_56276;lo_module_0_stmt_56674;lo_module_0_stmt_20861;lo_module_0_stmt_20862;lo_module_0_stmt_20863;lo_module_0_stmt_22013].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41924%num,Fuint 1);(41925%num,Fuint 1);(41544%num,Fuint 1);(8462%num,Fuint 1);(8918%num,Fuint 1)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition decl_index delay:=if delay then 20865 else 20864.
Definition drive_index delay:=if delay then 21501 else 21500.
Definition decl_prefix delay:=take(decl_index delay)lo_module_0_stmts.
Definition decl_suffix delay:=drop(decl_index delay).+1 lo_module_0_stmts.
Definition drive_prefix delay:=take(drive_index delay)lo_module_0_stmts.
Definition drive_suffix delay:=drop(drive_index delay).+1 lo_module_0_stmts.
Lemma decl_nth delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index delay)=@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg delay)1 41545%num).
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma drive_nth delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index delay)=@Sfcnct VarOrder.T(reg delay)(driver delay).
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma decl_bound delay:decl_index delay<size lo_module_0_stmts.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma drive_bound delay:drive_index delay<size lo_module_0_stmts.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma is_reg delay:reg delay \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma decl_before delay:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg delay))(decl_prefix delay)=true.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma decl_after delay:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(reg delay))(decl_suffix delay)=true.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma drive_after delay:all(register_outside(reg delay))(drive_suffix delay)=true.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Lemma pending_frame delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(reg delay))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. destruct delay;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma decl_split delay:lo_module_0_stmts=decl_prefix delay++(@Sreg VarOrder.T(LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(reg delay)1 41545%num))::decl_suffix delay.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(decl_bound delay))(decl_nth delay). reflexivity. Qed.
Lemma drive_split delay:lo_module_0_stmts=drive_prefix delay++(@Sfcnct VarOrder.T(reg delay)(driver delay))::drive_suffix delay.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _(drive_bound delay))(drive_nth delay). reflexivity. Qed.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>In. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types In)=>Found. exact Found.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames In).
Qed.
End DUTEventValidBindings.
