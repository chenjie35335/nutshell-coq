From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero .
Module IMCExceptionIFaultWire.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module E:=LoRFRegisterFacts.LoRFRegisterFacts.
Module NF:=LoFormalNodeEquations.LoFormalNodeEquations.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::15659;13456].
Definition statements : seq C.stmt := [::lo_module_0_stmt_15659;
 lo_module_0_stmt_13456].
Definition fields : seq (VarOrder.T*nat) := [::(46465%num,1);(48372%num,1)].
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
Lemma output_zero :
 Store.acc 46276%num wires=[::false] -> Store.acc 48372%num wires=[::false].
Proof.
 move=> Z.
 by rewrite (lane_reference_connection view 48372%num 46465%num 1 (statement 1 Logic.eq_refl) (field_type view 48372%num 1 Logic.eq_refl))
   (lane_reference_connection view 46465%num 46276%num 1 (statement 0 Logic.eq_refl) (field_type view 46465%num 1 Logic.eq_refl)) Z.
Qed.
End Actual.
End IMCExceptionIFaultWire.

From NutProof Require DUTMemoryReportWidthOwnerExecution RFInitializationBase LoExecuteSamplesInversion LoExecuteLastEdge.
From NutProof Require IMCExceptionIFaultBindings IMCExceptionIFaultStep.
Module IMCExceptionIFaultRun.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionIFaultBindings.IMCExceptionIFaultBindings IMCExceptionIFaultStep.IMCExceptionIFaultStep.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition invariant (states:C.circuit_state) :=
 exists state, C.state_at [::] states=Some state /\
 safe (C.current_values state) /\ safe (C.next_registers state).

Lemma initial choices inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1
   [::lo_module_0] 0%num [::] [::] inputs true=Some states ->
 invariant states.
Proof.
 move=> Init.
 have Z k := RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices
   LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] inputs states
   lo_module_0_ports lo_module_0_stmts (target k) (width k) (clock k)
   (decl_prefix k) (decl_suffix k) Logic.eq_refl (decl_split k) (decl_after k) (pending_frame k) Init.
 have [state [Root _]] := Z Tail.
 exists state. split; first exact Root.
 split; move=> k; have [now [At [Cur Next]]] := Z k;
   rewrite Root in At; have Same := Some_inj At; subst now.
 - rewrite Cur. by destruct k.
 - rewrite Next. by destruct k.
Qed.

Lemma step {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 invariant previous -> invariant states.
Proof.
 move=> [prior [Root [_ Previous]]].
 have Current : safe (lane_store view).
 { move=> k. rewrite (carry view k prior Root). exact (Previous k). }
 exists (view_state view).
 exact (conj (view_root view) (conj Current (preserves view Current))).
Qed.

Theorem execute choices samples : forall k previous states,
 invariant previous ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] 0%num
   samples previous = Some states -> invariant states.
Proof.
 induction samples as [|sample samples IH]; move=> k previous states Old Run.
 - cbn [LoFormalCircuit.LoFormalCircuit.execute_samples] in Run.
   have Same := Some_inj Run. subst states. exact Old.
 - have [next [Eval Rest]] :=
     LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   exact (IH k.+1 next states (step view Old) Rest).
Qed.
Theorem current choices inputs first k samples final state :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1
   [::lo_module_0] 0%num [::] [::] inputs true=Some first ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] 0%num
   samples first = Some final ->
 C.state_at [::] final=Some state -> safe (C.current_values state).
Proof.
 move=> Init Run Root.
 have [now [At [Cur _]]] := execute choices samples k first final (initial _ _ _ Init) Run.
 rewrite Root in At. have Same := Some_inj At. subst now. exact Cur.
Qed.

Theorem frontend_zero choices inputs first k sample samples final state :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1
   [::lo_module_0] 0%num [::] [::] inputs true=Some first ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] 0%num
   (sample::samples) first = Some final ->
 C.state_at [::] final=Some state ->
 Store.acc 46532%num (C.current_values state)=[::false] /\
 Store.acc 51282%num (C.current_values state)=[::false] /\
 Store.acc 47235%num (C.current_values state)=[::false] /\
 Store.acc 46276%num (C.current_values state)=[::false].
Proof.
 move=> Init Run Root.
 have Safe := current _ _ _ _ _ _ _ Init Run Root.
 have [last [previous [input Eval]]] :=
   LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::lo_module_0] 0%num samples k sample first final Run.
 have [view _] := successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root view) in Root. have Same := Some_inj Root. subst state.
 split; first exact (proj2 (queue_output view Safe)).
 split; first exact (Safe Saved).
 split; first exact (proj2 (buffer_output view Safe)).
 exact (Safe Out).
Qed.
(* Any reached sample has this value. Its use by a particular
   decoder capture is independent of the invalid second lane. *)
Theorem reached_zero choices inputs first whole id source :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1
   [::lo_module_0] 0%num [::] [::] inputs true=Some first ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached
    choices first whole id source ->
 Store.acc 48372%num source=[::false].
Proof.
 move=> Init [prefix [suffix [states [state [_ [Length [Run [Root Same]]]]]]]].
 destruct prefix as [|sample samples]; first discriminate Length.
 have Safe := current _ _ _ _ _ _ _ Init Run Root.
 have [last [previous [input Eval]]] :=
   LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::lo_module_0] 0%num samples 0 sample first states Run.
 have [view _] := successful_edge_view _ _ _ _ _ Eval.
 subst source. rewrite (view_root view) in Root. have Equal := Some_inj Root. subst state.
 exact (IMCExceptionIFaultWire.output_zero view (Safe Out)).
Qed.
Print Assumptions reached_zero.
Print Assumptions initial.
Print Assumptions execute.
Print Assumptions frontend_zero.
End IMCExceptionIFaultRun.
