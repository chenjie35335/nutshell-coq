From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero CSROperand2Address.
From NutProof Require IMCExceptionSystemWinners IMCExceptionSystemCapture IMCExceptionFaultOwnerValid.
Module IMCExceptionSystemOwner.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionSystemCapture.IMCExceptionSystemCapture.
Import IMCExceptionSystemFlags.IMCExceptionSystemFlags.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::21972;56517;21980;56481;21982;56483;21981;56482;21992;56493;21983;56484].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21972;
 lo_module_0_stmt_56517;
 lo_module_0_stmt_21980;
 lo_module_0_stmt_56481;
 lo_module_0_stmt_21982;
 lo_module_0_stmt_56483;
 lo_module_0_stmt_21981;
 lo_module_0_stmt_56482;
 lo_module_0_stmt_21992;
 lo_module_0_stmt_56493;
 lo_module_0_stmt_21983;
 lo_module_0_stmt_56484].
Definition fields : seq (VarOrder.T*nat) := [::(41539%num,7);(7966%num,7);(41531%num,1);(8002%num,1);(41529%num,1);(8000%num,1);(41530%num,1);(8001%num,1);(41517%num,1);(7990%num,1);(41528%num,1);(7999%num,1)].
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

(* These are the projections of same_history_captured_fu and
   same_owner_immediate needed for a single first-lane system instruction.
   The capture and EX stores are shared by every projection. *)
Definition same_operand (source ex:Store.t) :=
 Store.acc 7967%num ex=LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num source) /\
 Store.acc 41539%num ex=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc 3346%num source) /\
 (Store.acc 3348%num source=[::true] ->
     Store.acc 43683%num ex=low 12 (Store.acc 3333%num source)).
Definition field_link (source ex:Store.t) i reg :=
 Store.acc reg ex=LoCircuit.LoCircuit.fit (Fuint 1)
   (Store.acc (CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field i) source).
Definition ecall_fields (source ex:Store.t) :=
 field_link source ex 15 7666%num /\ field_link source ex 13 7662%num /\
 field_link source ex 14 7664%num /\ field_link source ex 3 7642%num /\
 field_link source ex 12 7660%num.

Section Actual.
Context {choices p q previous a middle older b current}
 (capture:edge_view choices p previous a middle)
 (ex:edge_view choices q older b current).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).
Lemma port_function :
 Store.acc 41539%num d=Store.acc 7966%num d.
Proof.
 rewrite (lane_reference_connection ex 41539%num 7966%num 7 (statement 0 Logic.eq_refl) (field_type ex 41539%num 7 Logic.eq_refl))
   (lane_reference_connection ex 7966%num 7594%num 7 (statement 1 Logic.eq_refl) (field_type ex 7966%num 7 Logic.eq_refl)) fit_idempotent. reflexivity.
Qed.
Lemma prior_inputs :
 frontend_clear capture -> Store.acc 49924%num s=[::false] -> ecall_fields s d ->
 carried_clear ex.
Proof.
 move=> Clear Legal [L15 [L13 [L14 [L3 L12]]]].
 have Empty := input_clear capture Clear Legal.
 unfold field_link in L15,L13,L14,L3,L12.
 unfold carried_clear. repeat split.
 - by rewrite (lane_reference_connection ex 41531%num 8002%num 1 (statement 2 Logic.eq_refl) (field_type ex 41531%num 1 Logic.eq_refl))
      (lane_reference_connection ex 8002%num 7666%num 1 (statement 3 Logic.eq_refl) (field_type ex 8002%num 1 Logic.eq_refl)) L15 (Empty 15 Logic.eq_refl).
 - by rewrite (lane_reference_connection ex 41529%num 8000%num 1 (statement 4 Logic.eq_refl) (field_type ex 41529%num 1 Logic.eq_refl))
      (lane_reference_connection ex 8000%num 7662%num 1 (statement 5 Logic.eq_refl) (field_type ex 8000%num 1 Logic.eq_refl)) L13 (Empty 13 Logic.eq_refl).
 - by rewrite (lane_reference_connection ex 41530%num 8001%num 1 (statement 6 Logic.eq_refl) (field_type ex 41530%num 1 Logic.eq_refl))
      (lane_reference_connection ex 8001%num 7664%num 1 (statement 7 Logic.eq_refl) (field_type ex 8001%num 1 Logic.eq_refl)) L14 (Empty 14 Logic.eq_refl).
 - by rewrite (lane_reference_connection ex 41517%num 7990%num 1 (statement 8 Logic.eq_refl) (field_type ex 41517%num 1 Logic.eq_refl))
      (lane_reference_connection ex 7990%num 7642%num 1 (statement 9 Logic.eq_refl) (field_type ex 7990%num 1 Logic.eq_refl)) L3 (Empty 3 Logic.eq_refl).
 - by rewrite (lane_reference_connection ex 41528%num 7999%num 1 (statement 10 Logic.eq_refl) (field_type ex 41528%num 1 Logic.eq_refl))
      (lane_reference_connection ex 7999%num 7660%num 1 (statement 11 Logic.eq_refl) (field_type ex 7999%num 1 Logic.eq_refl)) L12 (Empty 12 Logic.eq_refl).
Qed.
Theorem hint_owner r :
 frontend_clear capture -> r \in IMCExceptionSystemClass.IMCExceptionSystemClass.hint_rows ->
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard r (Store.acc 3388%num s) ->
 Store.acc 7967%num d=LoCircuit.LoCircuit.fit (Fuint 3) (Store.acc 3347%num s) ->
 field_link s d 13 7662%num ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 Store.acc 43257%num d=[::false].
Proof.
 move=> Clear Row Guard Unit Ill Valid Flush.
 have [Legal FU] := hint_capture capture _ Row Guard Clear.
 rewrite FU in Unit. apply (hint_execute ex Valid Flush Unit).
 unfold field_link in Ill.
 by rewrite (lane_reference_connection ex 41529%num 8000%num 1 (statement 4 Logic.eq_refl) (field_type ex 41529%num 1 Logic.eq_refl))
    (lane_reference_connection ex 8000%num 7662%num 1 (statement 5 Logic.eq_refl) (field_type ex 8000%num 1 Logic.eq_refl)) Ill (input_clear capture Clear Legal 13 Logic.eq_refl).
Qed.
Definition dut_result (breakpoint:bool) :=
 Store.acc 41496%num d=[::true] /\ Store.acc 42038%num d=[::true] /\
 Store.acc 42653%num d=[::true] /\ Store.acc 42680%num d=[::true] /\
 dut_selected ex (if breakpoint then 13 else 8).

Theorem system_owner bp :
 frontend_clear capture -> system_payload capture bp ->
 same_operand s d ->
 (bp=false -> Store.acc 41960%num d=from_nat 2 3 /\ ecall_fields s d) ->
 Store.acc 8009%num d=[::true] -> Store.acc 7951%num d=[::false] ->
 dut_result bp.
Proof.
 move=> Clear [Legal [FU [Fn [Kind Imm]]]] [Unit [Function Address]] Call Valid Flush.
 rewrite FU in Unit. rewrite port_function Fn in Function.
 have On : active ex := conj Valid (conj Flush (conj Unit Function)).
 have Addr := Address Kind.
 rewrite (CSROperand2Address.CSROperand2Address.actual_address ex) Imm in Addr.
 have Hit : Store.acc 41496%num d=[::true] /\ Store.acc 42038%num d=[::true] /\
      dut_selected ex (if bp then 13 else 8).
 { destruct bp.
   - exact (breakpoint_selected ex On Addr).
   - have [Mode Link] := Call Logic.eq_refl.
     exact (machine_call_selected ex On Addr Mode (prior_inputs Clear Legal Link)). }
 have [Live [Fault Guard]] := Hit.
 have [_ [_ [Trap Sync]]] := IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.control ex.
 rewrite Live Fault in Trap,Sync.
 exact (conj Live (conj Fault (conj Sync (conj Trap Guard)))).
Qed.
End Actual.
Print Assumptions prior_inputs.
Print Assumptions hint_owner.
Print Assumptions system_owner.
End IMCExceptionSystemOwner.
