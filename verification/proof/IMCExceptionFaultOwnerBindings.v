From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
Module IMCExceptionFaultOwnerBindings.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module E:=LoRFRegisterFacts.LoRFRegisterFacts.
Module NF:=LoFormalNodeEquations.LoFormalNodeEquations.

(* Event payloads are two unconditional flops. Valid uses a reset mux
   and has its own existing DUTEventValidBindings. *)
Inductive kind := Cause | PC | Instruction.
Definition width k := match k with Cause=>4 | _=>64 end.
Definition origin k:VarOrder.T := match k with
 | Cause=>41920%num | PC=>41917%num | Instruction=>41537%num end.
Definition target k (delay:bool):VarOrder.T := match k,delay with
 | Cause,false=>41918%num | Cause,true=>41919%num
 | PC,false=>41915%num | PC,true=>41916%num
 | Instruction,false=>41913%num | Instruction,true=>41914%num end.
Definition source k (delay:bool) := if delay then target k false else origin k.
Definition driver k delay := @Eref VarOrder.T (source k delay).
Definition decl_index k (delay:bool) := match k,delay with
 | Cause,false=>20873 | Cause,true=>20874 | PC,false=>20879 | PC,true=>20880
 | Instruction,false=>20881 | Instruction,true=>20882 end.
Definition drive_index k (delay:bool) := match k,delay with
 | Cause,false=>21504 | Cause,true=>21505 | PC,false=>21506 | PC,true=>21507
 | Instruction,false=>21508 | Instruction,true=>21509 end.
Definition decl_prefix k delay:=take(decl_index k delay)lo_module_0_stmts.
Definition decl_suffix k delay:=drop(decl_index k delay).+1 lo_module_0_stmts.
Definition drive_prefix k delay:=take(drive_index k delay)lo_module_0_stmts.
Definition drive_suffix k delay:=drop(drive_index k delay).+1 lo_module_0_stmts.
Lemma decl_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k delay)=@Sreg VarOrder.T(E.inactive_self_register(target k delay)(width k) 41545%num).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k delay)=@Sfcnct VarOrder.T(target k delay)(driver k delay).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_bound k delay:decl_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_bound k delay:drive_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma is_reg k delay:target k delay \in C.reg_ids lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_before k delay:all(E.reg_outside(target k delay))(decl_prefix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_after k delay:all(E.reg_outside(target k delay))(decl_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_after k delay:all(register_outside(target k delay))(drive_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_split k delay:lo_module_0_stmts=decl_prefix k delay++(@Sreg VarOrder.T(E.inactive_self_register(target k delay)(width k) 41545%num))::decl_suffix k delay.
Proof. rewrite(E.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound k delay))(decl_nth k delay). reflexivity. Qed.
Lemma drive_split k delay:lo_module_0_stmts=drive_prefix k delay++(@Sfcnct VarOrder.T(target k delay)(driver k delay))::drive_suffix k delay.
Proof. rewrite(E.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound k delay))(drive_nth k delay). reflexivity. Qed.

Lemma pending_frame k delay:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(target k delay))(C.pending lo_module_0_stmts)=true.
Proof.
 apply NF.outside_targets_from_absent. move=> Bad.
 have Known : target k delay \in nut_initial_known.
 { unfold nut_initial_known. by rewrite mem_cat (is_reg k delay) orbT. }
 exact (nut_pending_targets_disjoint_initial_known _ Bad (NF.mem_to_list_in _ _ Known)).
Qed.
Definition positions : seq nat := [::21384;21406;21852;56276;56674;55858;55948;21386;21408;21854;56278;56676;55860;55950;21387;21409;21855;56279;56677;55861;55951;21388;21410;21856;56280;56678;55862;55952;21974;56475;21975;56476;20875;20876;20877;20878;20871;20872;20861;20862;20863;20154;20091;20187;20188;22013;21661;21660;21968;56473;64559;56238;56531;56106;56474].
Definition statements : seq C.stmt := [::lo_module_0_stmt_21384;lo_module_0_stmt_21406;lo_module_0_stmt_21852;lo_module_0_stmt_56276;lo_module_0_stmt_56674;lo_module_0_stmt_55858;lo_module_0_stmt_55948;lo_module_0_stmt_21386;lo_module_0_stmt_21408;lo_module_0_stmt_21854;lo_module_0_stmt_56278;lo_module_0_stmt_56676;lo_module_0_stmt_55860;lo_module_0_stmt_55950;lo_module_0_stmt_21387;lo_module_0_stmt_21409;lo_module_0_stmt_21855;lo_module_0_stmt_56279;lo_module_0_stmt_56677;lo_module_0_stmt_55861;lo_module_0_stmt_55951;lo_module_0_stmt_21388;lo_module_0_stmt_21410;lo_module_0_stmt_21856;lo_module_0_stmt_56280;lo_module_0_stmt_56678;lo_module_0_stmt_55862;lo_module_0_stmt_55952;lo_module_0_stmt_21974;lo_module_0_stmt_56475;lo_module_0_stmt_21975;lo_module_0_stmt_56476;lo_module_0_stmt_20875;lo_module_0_stmt_20876;lo_module_0_stmt_20877;lo_module_0_stmt_20878;lo_module_0_stmt_20871;lo_module_0_stmt_20872;lo_module_0_stmt_20861;lo_module_0_stmt_20862;lo_module_0_stmt_20863;lo_module_0_stmt_20154;lo_module_0_stmt_20091;lo_module_0_stmt_20187;lo_module_0_stmt_20188;lo_module_0_stmt_22013;lo_module_0_stmt_21661;lo_module_0_stmt_21660;lo_module_0_stmt_21968;lo_module_0_stmt_56473;lo_module_0_stmt_64559;lo_module_0_stmt_56238;lo_module_0_stmt_56531;lo_module_0_stmt_56106;lo_module_0_stmt_56474].
Definition fields : seq (VarOrder.T*nat) := [::(41924%num,1);(41925%num,1);(8462%num,1);(7770%num,1);(8217%num,1);(41665%num,1);(41544%num,1);(8010%num,1);(1297%num,1);(41496%num,1);(8009%num,1);(7951%num,1);(41918%num,4);(41919%num,4);(41536%num,39);(8007%num,39);(8458%num,64);(7766%num,64);(8215%num,64);(41663%num,64);(8456%num,64);(7764%num,64);(8214%num,64);(41662%num,64);(8454%num,64);(7762%num,64);(8213%num,64);(41661%num,64);(41916%num,64);(41914%num,64);(41537%num,64);(8008%num,64)].
Lemma types : all (fun f => TE.vtyp f.1 (C.type_env lo_module_0_ports nut_segment_declarations) == Fuint f.2) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma frames : all (fun f => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st:List.In st statements->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(NF.all_list_member _ _ _ _ bounds In).
 - exact(NF.all_list_member _ _ _ _ filtered Member).
Qed.

Local Opaque C.pending C.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states} (view:edge_view choices phase previous inputs states) id w :
 (id,w) \in fields -> TE.vtyp id (view_types view) = Fuint w.
Proof.
 move=> In. apply (lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP ((elimT allP types) (id,w) In)).
 - exact ((elimT allP frames) (id,w) In).
Qed.
Lemma statement n : n < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements n) (C.pending lo_module_0_stmts).
Proof. intro Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.

Lemma payload_step {choices p0 p1 older i0 s0 i1 s1}
 (before:edge_view choices p0 older i0 s0)
 (after:edge_view choices p1 s0 i1 s1) k delay :
 Store.acc (target k delay) (lane_store after) =
 C.fit (Fuint (width k)) (Store.acc (source k delay) (lane_store before)).
Proof.
 have [word [Value Next]] := lane_driver_value before (target k delay) (width k) 41545%num
   (decl_prefix k delay) (decl_suffix k delay) (drive_prefix k delay) (drive_suffix k delay)
   (driver k delay) (decl_split k delay) (drive_split k delay) (is_reg k delay)
   (decl_before k delay) (decl_after k delay) (drive_after k delay).
 change (Some (Store.acc (source k delay) (lane_store before)) = Some word) in Value.
 injection Value as Same.
 have Carry := lane_current_carry after (target k delay) (width k) 41545%num
   (decl_prefix k delay) (decl_suffix k delay) (view_state before) (view_root before)
   (decl_split k delay) (decl_after k delay) (pending_frame k delay).
 by rewrite Carry Next -Same.
Qed.
Theorem payload_delay {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 older i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2) k :
 Store.acc (target k true) (lane_store obs) =
 C.fit (Fuint (width k)) (Store.acc (origin k) (lane_store ex)).
Proof.
 rewrite (payload_step wb obs k true). cbn [source]. rewrite (payload_step ex wb k false).
 exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions payload_delay.
End IMCExceptionFaultOwnerBindings.
