From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBDirtyTermCone.
Module ITLBDirtyTerm.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::95493;95494;95495].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95493;lo_module_0_stmt_95494;lo_module_0_stmt_95495].
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma member st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected_statements in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Lemma input_wire : check_wire S.table S.base 5762%num 4.
Proof. vm_compute; reflexivity. Qed.
Lemma comparison_member : List.In (@Snode VarOrder.T 7025%num
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 6612%num)(@Econst VarOrder.T(Fuint 1)[::false])))statements.
Proof. unfold statements; by left. Qed.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous -> Store.acc 7022%num(lane_store view)=[::false].
Proof.
 move=> Init Trace.
 have Command:=ITLBRequestCommandHistory.ITLBRequestCommandHistory.actual choices init start xs phase previous sample states view Init Trace.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have InputType:=wire Snap 5762%num 4 input_wire.
 have Counter:=view_nodes view 7025%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 6612%num)(@Econst VarOrder.T(Fuint 1)[::false]))(member _ comparison_member).
 have CounterType:=proj1 Counter.
 change(TE.vtyp 7025%num(view_types view)=Fuint 1)in CounterType.
 have[d Word]:=ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 7025%num
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 6612%num)(@Econst VarOrder.T(Fuint 1)[::false]))
 (member _ comparison_member) CounterType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)(ITLBDirtyTermCone.ITLBDirtyTermCone.frontier d).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ITLBDirtyTermCone.ITLBDirtyTermCone.frontier.
   constructor; first exact(conj InputType Command).
   constructor; last constructor. exact(conj CounterType Word). }
 have[_ Result]:=ITLBDirtyTermCone.ITLBDirtyTermCone.control_value view d 7022%num(Fuint 1)[::false]Front
 ltac:(unfold ITLBDirtyTermCone.ITLBDirtyTermCone.targets; by left).
 exact Result.
Qed.
Print Assumptions actual.
End ITLBDirtyTerm.
