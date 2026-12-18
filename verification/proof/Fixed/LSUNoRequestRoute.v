From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring LSUNoRequest.
Module LSUNoRequestRoute.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Import CheckerRows.CheckerRows.
Import ActualFlatEdgeView ActualRegisterLane.
Definition positions := [::18216;18530;23192;93894].
Definition statements : seq C.stmt := [::lo_module_0_stmt_18216;lo_module_0_stmt_18530;lo_module_0_stmt_23192;lo_module_0_stmt_93894].
Definition fields : seq VarOrder.T := [::80196%num;76389%num;8574%num;105%num].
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
Theorem waiting {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80458%num (lane_store view) = [::false;true] ->
 Store.acc 105%num (lane_store view) = [::false].
Proof.
 move=> State. have Zero:=LSUNoRequest.LSUNoRequest.waiting view State.
 have A:=reference view 80196%num 80470%num ltac:(statement) ltac:(field).
 have B:=reference view 76389%num 80196%num ltac:(statement) ltac:(field).
 have D:=reference view 8574%num 76389%num ltac:(statement) ltac:(field).
 have E:=reference view 105%num 8574%num ltac:(statement) ltac:(field).
 rewrite E D B A !CheckerWiring.fitted_twice Zero. reflexivity.
Qed.
Print Assumptions waiting.
End LSUNoRequestRoute.
