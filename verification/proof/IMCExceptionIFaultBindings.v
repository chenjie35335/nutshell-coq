From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero .
From NutProof Require Import NutCoreStatic.
Module IMCExceptionIFaultBindings.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module E:=LoRFRegisterFacts.LoRFRegisterFacts.
Module NF:=LoFormalNodeEquations.LoFormalNodeEquations.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Inductive lane := F0 | F1 | F2 | F3 | Saved | Out | Tail.
Definition target (k:lane) : VarOrder.T := match k with
 | F0=>47677%num
 | F1=>47560%num
 | F2=>47443%num
 | F3=>47326%num
 | Saved=>51282%num
 | Out=>46276%num
 | Tail=>47261%num end.
Definition clock (k:lane) : VarOrder.T := match k with
 | F0=>46400%num
 | F1=>46400%num
 | F2=>46400%num
 | F3=>46400%num
 | Saved=>46572%num
 | Out=>1344%num
 | Tail=>46400%num end.
Definition width (k:lane) : nat := match k with
 | F0=>1
 | F1=>1
 | F2=>1
 | F3=>1
 | Saved=>1
 | Out=>1
 | Tail=>2 end.
Definition decl_index (k:lane) : nat := match k with
 | F0=>13630
 | F1=>13669
 | F2=>13708
 | F3=>13747
 | Saved=>9814
 | Out=>14884
 | Tail=>13769 end.
Definition drive_index (k:lane) : nat := match k with
 | F0=>14716
 | F1=>14755
 | F2=>14794
 | F3=>14833
 | Saved=>10025
 | Out=>15787
 | Tail=>14855 end.
Definition driver (k:lane) : fexpr VarOrder.T := match k with
 | F0=>(@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47676%num)) (@Eref VarOrder.T (47675%num)))
 | F1=>(@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47559%num)) (@Eref VarOrder.T (47558%num)))
 | F2=>(@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47442%num)) (@Eref VarOrder.T (47441%num)))
 | F3=>(@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Eref VarOrder.T (47325%num)) (@Eref VarOrder.T (47324%num)))
 | Saved=>(@Emux VarOrder.T (@Eref VarOrder.T (46571%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (51281%num)))
 | Out=>(@Eref VarOrder.T (46275%num))
 | Tail=>(@Emux VarOrder.T (@Eref VarOrder.T (46399%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (47260%num))) end.
Definition decl_prefix k:=take(decl_index k)lo_module_0_stmts.
Definition decl_suffix k:=drop(decl_index k).+1 lo_module_0_stmts.
Definition drive_prefix k:=take(drive_index k)lo_module_0_stmts.
Definition drive_suffix k:=drop(drive_index k).+1 lo_module_0_stmts.
Lemma decl_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k)=@Sreg VarOrder.T(E.inactive_self_register(target k)(width k) (clock k)).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_nth k:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k)=@Sfcnct VarOrder.T(target k)(driver k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_bound k:decl_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_bound k:drive_index k<size lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma is_reg k:target k \in C.reg_ids lo_module_0_stmts.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_before k:all(E.reg_outside(target k))(decl_prefix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_after k:all(E.reg_outside(target k))(decl_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma drive_after k:all(register_outside(target k))(drive_suffix k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma decl_split k:lo_module_0_stmts=decl_prefix k++(@Sreg VarOrder.T(E.inactive_self_register(target k)(width k) (clock k)))::decl_suffix k.
Proof. rewrite(E.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound k))(decl_nth k). reflexivity. Qed.
Lemma drive_split k:lo_module_0_stmts=drive_prefix k++(@Sfcnct VarOrder.T(target k)(driver k))::drive_suffix k.
Proof. rewrite(E.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound k))(drive_nth k). reflexivity. Qed.

Lemma known k:target k \in nut_initial_known.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma pending_frame k:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(target k))(C.pending lo_module_0_stmts)=true.
Proof.
 apply NF.outside_targets_from_absent. move=> Bad.
 exact (nut_pending_targets_disjoint_initial_known _ Bad (NF.mem_to_list_in _ _ (known k))).
Qed.
Definition positions : seq nat := [::13868;14048;14323;14479;13869;14049;14362;14518;13870;14050;14401;14557;13871;14051;14440;14596;14214;14215;14216;14217;14635;14676;15615;9865;9872;9896;9903;9927;9936;9945;9967;9968;9969;9970;9971;9998;14923].
Definition statements : seq C.stmt := [::lo_module_0_stmt_13868;
 lo_module_0_stmt_14048;
 lo_module_0_stmt_14323;
 lo_module_0_stmt_14479;
 lo_module_0_stmt_13869;
 lo_module_0_stmt_14049;
 lo_module_0_stmt_14362;
 lo_module_0_stmt_14518;
 lo_module_0_stmt_13870;
 lo_module_0_stmt_14050;
 lo_module_0_stmt_14401;
 lo_module_0_stmt_14557;
 lo_module_0_stmt_13871;
 lo_module_0_stmt_14051;
 lo_module_0_stmt_14440;
 lo_module_0_stmt_14596;
 lo_module_0_stmt_14214;
 lo_module_0_stmt_14215;
 lo_module_0_stmt_14216;
 lo_module_0_stmt_14217;
 lo_module_0_stmt_14635;
 lo_module_0_stmt_14676;
 lo_module_0_stmt_15615;
 lo_module_0_stmt_9865;
 lo_module_0_stmt_9872;
 lo_module_0_stmt_9896;
 lo_module_0_stmt_9903;
 lo_module_0_stmt_9927;
 lo_module_0_stmt_9936;
 lo_module_0_stmt_9945;
 lo_module_0_stmt_9967;
 lo_module_0_stmt_9968;
 lo_module_0_stmt_9969;
 lo_module_0_stmt_9970;
 lo_module_0_stmt_9971;
 lo_module_0_stmt_9998;
 lo_module_0_stmt_14923].
Definition fields : seq (VarOrder.T*nat) := [::(47677%num,1);(47560%num,1);(47443%num,1);(47326%num,1);(51282%num,1);(46276%num,1);(47261%num,2);(46531%num,1);(46532%num,1);(47235%num,1)].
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

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Lemma carry k prior : C.state_at [::] previous = Some prior ->
 Store.acc (target k) wires = Store.acc (target k) (C.next_registers prior).
Proof.
 move=> Root. exact (lane_current_carry view (target k) (width k) (clock k)
   (decl_prefix k) (decl_suffix k) prior Root (decl_split k) (decl_after k) (pending_frame k)).
Qed.
Lemma next_value k : Store.acc (target k) (C.next_registers (view_state view)) =
 C.fit (Fuint (width k)) (C.value (driver k) wires te).
Proof.
 have [word [Value Next]] := lane_driver_value view (target k) (width k) (clock k)
   (decl_prefix k) (decl_suffix k) (drive_prefix k) (drive_suffix k) (driver k)
   (decl_split k) (drive_split k) (is_reg k) (decl_before k) (decl_after k) (drive_after k).
 have Free : LoFormalExpr.LoFormalExpr.invalid_free (driver k)=true by destruct k.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver k) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody (target k)) wires te Free) in Value.
 injection Value as Same. by rewrite Next Same.
Qed.
End Actual.
Print Assumptions carry.
Print Assumptions next_value.
End IMCExceptionIFaultBindings.
