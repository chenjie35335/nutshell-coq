From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot LSUResponseStateTypes.
Module LSUResponseFields.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Import ActualFlatEdgeView ActualRegisterLane.
Definition positions := [::17927;17940;18216;18222;18559;18560;18564;18566].
Definition statements : seq C.stmt := [::lo_module_0_stmt_17927;lo_module_0_stmt_17940;lo_module_0_stmt_18216;lo_module_0_stmt_18222;lo_module_0_stmt_18559;lo_module_0_stmt_18560;lo_module_0_stmt_18564;lo_module_0_stmt_18566].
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
Lemma connection_bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id body :
 List.In (@Sfcnct VarOrder.T id body) statements ->
 List.In (id,Fuint 1) LSUResponseStateTypes.LSUResponseStateTypes.targets ->
 exists b, Store.acc id (lane_store view) = [::b].
Proof.
 move=> Present Typed.
 have Typ := LSUResponseStateTypes.LSUResponseStateTypes.typed
 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id (Fuint 1) Typed.
 have [word [Value Sink]] := view_connections view id body (member _ Present).
 rewrite Typ in Sink. rewrite Sink. exact (ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word).
Qed.
Lemma node_bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id body :
 List.In (@Snode VarOrder.T id body) statements ->
 List.In (id,Fuint 1) LSUResponseStateTypes.LSUResponseStateTypes.targets ->
 exists b, Store.acc id (lane_store view) = [::b].
Proof.
 move=> Present Typed.
 exact (ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view id body (member _ Present)
 (LSUResponseStateTypes.LSUResponseStateTypes.typed
 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id (Fuint 1) Typed)).
Qed.
Print Assumptions connection_bit.
Print Assumptions node_bit.
End LSUResponseFields.
