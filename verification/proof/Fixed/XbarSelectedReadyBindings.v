From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module XbarSelectedReadyBindings.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::94930;94931;94932;94933;94934;94968;94940;94941;94942;94958;95013;102833;94987].
Definition statements : seq C.stmt := [::lo_module_0_stmt_94930;lo_module_0_stmt_94931;lo_module_0_stmt_94932;lo_module_0_stmt_94933;lo_module_0_stmt_94934;lo_module_0_stmt_94968;lo_module_0_stmt_94940;lo_module_0_stmt_94941;lo_module_0_stmt_94942;lo_module_0_stmt_94958;lo_module_0_stmt_95013;lo_module_0_stmt_102833;lo_module_0_stmt_94987].
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env.
Lemma member st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold C.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected_statements in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Definition wires : seq (VarOrder.T * fgtyp) := [::(7276%num,Fuint 2);(7258%num,Fuint 2);(7198%num,Fuint 1);(7268%num,Fuint 1);(7241%num,Fuint 1);(91%num,Fuint 1);(92%num,Fuint 1)].
Lemma wires_checked : all (fun p=>match p.2 with Fuint w=>check_wire S.table S.base p.1 w|_=>false end) wires.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_type choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member. have Checked := N.all_list_member _ _ _ _ wires_checked Member.
 exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) identifier width Checked).
Qed.
Lemma nth_list_member (A:Type) (fallback:A) ss index : index < size ss -> List.In (nth fallback ss index) ss.
Proof. elim: ss index => [|head tail IH] [|index] //= Bound; first by left.
 right. apply IH. exact Bound. Qed.
Lemma statement_by_index index : index < size statements -> List.In(nth (@Sskip VarOrder.T) statements index)(C.pending lo_module_0_stmts).
Proof. intro Bound. apply member. exact(nth_list_member C.stmt (@Sskip VarOrder.T) statements index Bound). Qed.
End XbarSelectedReadyBindings.
