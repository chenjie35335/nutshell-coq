From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero CEBreakSystemFlag CSRInstructionValidPortGate CSROperand2Address ValueFlowCertificates ValueFlowTypedTargets.
Module IMCExceptionSystemFlags.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::19713;19714;19715;19716;19717;20093;20094;20095;19708;19709;19710;19711;19712;20092;19120;21972;22014].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19713;
 lo_module_0_stmt_19714;
 lo_module_0_stmt_19715;
 lo_module_0_stmt_19716;
 lo_module_0_stmt_19717;
 lo_module_0_stmt_20093;
 lo_module_0_stmt_20094;
 lo_module_0_stmt_20095;
 lo_module_0_stmt_19708;
 lo_module_0_stmt_19709;
 lo_module_0_stmt_19710;
 lo_module_0_stmt_19711;
 lo_module_0_stmt_19712;
 lo_module_0_stmt_20092;
 lo_module_0_stmt_19120;
 lo_module_0_stmt_21972;
 lo_module_0_stmt_22014].
Definition fields : seq (VarOrder.T*nat) := [::(41543%num,1);(41539%num,7);(41494%num,1);(41960%num,2)].
Lemma types : all (fun f => TE.vtyp f.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == Fuint f.2) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma frames : all (fun f => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filtered Member).
Qed.

Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states} (view:edge_view choices phase previous inputs states) id w :
 (id,w) \in fields -> TE.vtyp id (view_types view) = Fuint w.
Proof.
 move=> In. apply (lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP ((elimT allP types) (id,w) In)).
 - exact ((elimT allP frames) (id,w) In).
Qed.
Lemma statement n : n < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements n) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.

Definition address (breakpoint:bool) := if breakpoint then from_N 12 1 else from_N 12 0.
Definition inputs_for b : seq (VarOrder.T*(fgtyp*bits)) :=
 [::(43683%num,(Fuint 12,address b));(41539%num,(Fuint 7,zeros 7));
    (41494%num,(Fuint 1,[::false]));(41543%num,(Fuint 1,[::true]));
    (41960%num,(Fuint 2,from_nat 2 3))].
Definition local_flags := take 14 statements.
Lemma checked b :
 let result := ValueFlowCertificates.ValueFlowCertificates.run_value_flow (inputs_for b) local_flags in
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43311%num (Fuint 1) [::b] result=true /\
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43301%num (Fuint 1) [::~~b] result=true.
Proof. destruct b; vm_compute; split; reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Definition active :=
 Store.acc 8009%num wires=[::true] /\ Store.acc 7951%num wires=[::false] /\
 Store.acc 7967%num wires=from_nat 3 3 /\ Store.acc 7966%num wires=zeros 7.

Lemma ports : active ->
 Store.acc 41496%num wires=[::true] /\ Store.acc 41543%num wires=[::true] /\
 Store.acc 41539%num wires=zeros 7 /\ Store.acc 41494%num wires=[::false].
Proof.
 move=> [Valid [Flush [FU Fn]]].
 have Live : Store.acc 41496%num wires=[::true].
 { exact (CSRInstructionValidPortGate.CSRInstructionValidPortGate.values view true false true true false
      FU Valid Flush 41496%num [::true] (or_introl Logic.eq_refl)). }
 have CSR := CEBreakSystemFlag.CEBreakSystemFlag.active_unit3 view ltac:(by rewrite Live) FU.
 have [word [Eval Out]] := view_connections view 41494%num
   (@Econst VarOrder.T (Fuint 1) [::false]) (statement 16 Logic.eq_refl).
 change (Some [::false]=Some word) in Eval. injection Eval as Same.
 rewrite -Same (field_type view 41494%num 1 Logic.eq_refl) in Out.
 split; first exact Live. split; first exact CSR. split; last exact Out.
 by rewrite (lane_reference_connection view 41539%num 7966%num 7 (statement 15 Logic.eq_refl) (field_type view 41539%num 7 Logic.eq_refl)) Fn.
Qed.

(* Both ordinary and compressed break use immediate one. This branch
   is valid for all privilege modes, even with other faults present. *)
Theorem break_live :
 active -> low 12 (Store.acc 7572%num wires) = from_N 12 1 ->
 Store.acc 41496%num wires=[::true] /\ Store.acc 43311%num wires=[::true].
Proof.
 move=> On Immediate. have [Live [Valid [Fn Flush]]] := ports On.
 have Address : Store.acc 43683%num wires=from_N 12 1 :=
   Logic.eq_trans (CSROperand2Address.CSROperand2Address.actual_address view) Immediate.
 exact (conj Live (CEBreakSystemFlag.CEBreakSystemFlag.actual_flag view Address Fn Flush Valid)).
Qed.

Theorem machine_flags b :
 active -> low 12 (Store.acc 7572%num wires) = address b ->
 Store.acc 41960%num wires=from_nat 2 3 ->
 Store.acc 41496%num wires=[::true] /\
 Store.acc 43311%num wires=[::b] /\ Store.acc 43301%num wires=[::~~b].
Proof.
 move=> On Immediate Mode. have [Live [Valid [Fn Flush]]] := ports On.
 have Address : Store.acc 43683%num wires=address b :=
   Logic.eq_trans (CSROperand2Address.CSROperand2Address.actual_address view) Immediate.
 have T : TE.vtyp 43683%num te = Fuint 12 := proj1 (view_nodes view 43683%num (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T (41540%num))) (statement 14 Logic.eq_refl)).
 have Front : ValueFlowCertificates.ValueFlowCertificates.frontier_facts te wires (inputs_for b).
 { constructor; first exact (conj T Address).
   constructor; first exact (conj (field_type view 41539%num 7 Logic.eq_refl) Fn).
   constructor; first exact (conj (field_type view 41494%num 1 Logic.eq_refl) Flush).
   constructor; first exact (conj (field_type view 41543%num 1 Logic.eq_refl) Valid).
   constructor; first exact (conj (field_type view 41960%num 2 Logic.eq_refl) Mode).
   constructor. }
 have Eqs : List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation
   choices phase [::] te wires) local_flags.
 {
   constructor; first exact (view_nodes view 43695%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 0 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43694%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 1 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43693%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43695%num)) (@Eref VarOrder.T (43694%num))) (statement 2 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43692%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 3 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43319%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43693%num)) (@Eref VarOrder.T (43692%num))) (statement 4 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43325%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41960%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) (statement 5 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43324%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43325%num)) (@Eref VarOrder.T (41543%num))) (statement 6 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43301%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43324%num)) (@Eref VarOrder.T (43319%num))) (statement 7 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43699%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) (statement 8 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43698%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 9 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43697%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43699%num)) (@Eref VarOrder.T (43698%num))) (statement 10 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43696%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 11 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43326%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43697%num)) (@Eref VarOrder.T (43696%num))) (statement 12 Logic.eq_refl)).
   constructor; first exact (view_nodes view 43311%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (43326%num))) (statement 13 Logic.eq_refl)).
   constructor. }
 have [B E] := checked b.
 split; first exact Live. split.
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
     _ _ _ _ _ choices phase [::] te wires Front Eqs B)).
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
     _ _ _ _ _ choices phase [::] te wires Front Eqs E)).
Qed.
End Actual.
Print Assumptions break_live.
Print Assumptions machine_flags.
End IMCExceptionSystemFlags.
