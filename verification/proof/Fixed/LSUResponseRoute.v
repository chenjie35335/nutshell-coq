From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring.
Module LSUResponseRoute.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Import CheckerRows.CheckerRows.
Import ActualFlatEdgeView ActualRegisterLane.
Definition positions := [::18560;23521;94108;102449;93900;23198;18536;101623].
Definition statements : seq C.stmt := [::lo_module_0_stmt_18560;lo_module_0_stmt_23521;lo_module_0_stmt_94108;lo_module_0_stmt_102449;lo_module_0_stmt_93900;lo_module_0_stmt_23198;lo_module_0_stmt_18536;lo_module_0_stmt_101623].
Definition fields : seq VarOrder.T := [::80161%num;76062%num;8348%num;1068%num;93%num;8568%num;76383%num;80190%num].
Lemma wires : all (fun id=>check_wire S.table S.base id 1) fields.
Proof. vm_compute; reflexivity. Qed.
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma member st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold C.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id :
 List.In id fields -> TE.vtyp id (view_types view) = Fuint 1.
Proof.
 move=> Member. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id 1
 (N.all_list_member _ _ _ _ wires Member)).
Qed.
Lemma reference {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) sink source :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In sink fields ->
 Store.acc sink (lane_store view) = C.fit (Fuint 1) (Store.acc source (lane_store view)).
Proof.
 move=> Member Field. exact (lane_reference_connection view sink source 1
 (member _ Member) (typed view sink Field)).
Qed.
Ltac statement := unfold statements; cbn [List.In]; tauto.
Ltac field := unfold fields; cbn [List.In]; tauto.
Theorem ports {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80161%num (lane_store view) = [::true] ->
 Store.acc 80190%num (lane_store view) = [::true] ->
 Store.acc 1068%num (lane_store view) = [::true] /\
 Store.acc 93%num (lane_store view) = [::true].
Proof.
 move=> Valid Ready.
 have A:=reference view 80161%num 76062%num ltac:(statement) ltac:(field).
 have B:=reference view 76062%num 8348%num ltac:(statement) ltac:(field).
 have D:=reference view 8348%num 1068%num ltac:(statement) ltac:(field).
 have E:=reference view 1068%num 1067%num ltac:(statement) ltac:(field).
 split.
 - rewrite A B D !CheckerWiring.fitted_twice in Valid.
   rewrite E in Valid |- *. rewrite CheckerWiring.fitted_twice in Valid. exact Valid.
 - have F:=reference view 93%num 8568%num ltac:(statement) ltac:(field).
   have G:=reference view 8568%num 76383%num ltac:(statement) ltac:(field).
   have H:=reference view 76383%num 80190%num ltac:(statement) ltac:(field).
   rewrite F G H !CheckerWiring.fitted_twice Ready. reflexivity.
Qed.
Print Assumptions ports.
End LSUResponseRoute.
