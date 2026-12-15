From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero DUTLSUCSRExceptionInactive CSRInstructionValidPortGate.
From NutProof Require IMCExceptionSystemVector IMCExceptionSystemFlags.
Module IMCExceptionSystemWinners.
Import IMCExceptionSystemVector.IMCExceptionSystemVector.
Import IMCExceptionSystemFlags.IMCExceptionSystemFlags.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::19309;19310;19313;19315;20104;20106;18086;18087].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_19309;
 lo_module_0_stmt_19310;
 lo_module_0_stmt_19313;
 lo_module_0_stmt_19315;
 lo_module_0_stmt_20104;
 lo_module_0_stmt_20106;
 lo_module_0_stmt_18086;
 lo_module_0_stmt_18087].
Definition fields : seq (VarOrder.T*nat) := [::(41539%num,7);(41526%num,1);(41523%num,1)].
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

Definition dut_guards : seq VarOrder.T := [::43276%num;43275%num;43273%num;43271%num;43269%num;43267%num;43265%num;43263%num;43261%num;43259%num;43257%num;43255%num;43253%num;43250%num].
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Definition dut_selected n :=
 is_zero (Store.acc (nth 0%num dut_guards n) wires)=false /\
 forall k, n<k -> k<14 -> is_zero (Store.acc (nth 0%num dut_guards k) wires)=true.
Definition carried_clear :=
 is_zero (Store.acc 41531%num wires)=true /\
 is_zero (Store.acc 41529%num wires)=true /\
 is_zero (Store.acc 41530%num wires)=true /\
 is_zero (Store.acc 41517%num wires)=true /\
 is_zero (Store.acc 41528%num wires)=true.
Definition calls_clear :=
 is_zero (Store.acc 41521%num wires)=true /\
 is_zero (Store.acc 41520%num wires)=true /\
 is_zero (Store.acc 41518%num wires)=true.
Lemma raise3 : Store.acc 43250%num wires=[::true] -> Store.acc 42038%num wires=[::true].
Proof.
 rewrite (guard3 view) (raised view).
 move=> Bit. case Zero : (is_zero (orB (internal view) (payload view)));last reflexivity.
 have Eq : extract 3 3 (orB (internal view) (payload view))=[::true] := Bit.
 have Len : size (orB (internal view) (payload view))= 16 by reflexivity.
 rewrite (is_zero_zeros Zero) Len in Eq. discriminate Eq.
Qed.
Lemma raise4 : Store.acc 43269%num wires=[::true] -> Store.acc 42038%num wires=[::true].
Proof.
 rewrite (guard4 view) (raised view).
 move=> Bit. case Zero : (is_zero (orB (internal view) (payload view)));last reflexivity.
 have Eq : extract 4 4 (orB (internal view) (payload view))=[::true] := Bit.
 have Len : size (orB (internal view) (payload view))= 16 by reflexivity.
 rewrite (is_zero_zeros Zero) Len in Eq. discriminate Eq.
Qed.
Lemma raise6 : Store.acc 43267%num wires=[::true] -> Store.acc 42038%num wires=[::true].
Proof.
 rewrite (guard6 view) (raised view).
 move=> Bit. case Zero : (is_zero (orB (internal view) (payload view)));last reflexivity.
 have Eq : extract 6 6 (orB (internal view) (payload view))=[::true] := Bit.
 have Len : size (orB (internal view) (payload view))= 16 by reflexivity.
 rewrite (is_zero_zeros Zero) Len in Eq. discriminate Eq.
Qed.
Lemma raise11 : Store.acc 43261%num wires=[::true] -> Store.acc 42038%num wires=[::true].
Proof.
 rewrite (guard11 view) (raised view).
 move=> Bit. case Zero : (is_zero (orB (internal view) (payload view)));last reflexivity.
 have Eq : extract 11 11 (orB (internal view) (payload view))=[::true] := Bit.
 have Len : size (orB (internal view) (payload view))= 16 by reflexivity.
 rewrite (is_zero_zeros Zero) Len in Eq. discriminate Eq.
Qed.

(* With either a zero CSR function or an idle CSR port the local
   illegal-instruction source is clear. No CSR permission assumptions. *)
Theorem local_legal :
 Store.acc 41539%num wires=zeros 7 \/ Store.acc 41543%num wires=[::false] ->
 Store.acc 43310%num wires=[::false].
Proof.
 move=> Either.
 have Entry : Store.acc 41543%num wires=[::false] \/ Store.acc 44045%num wires=[::false].
 { destruct Either as [Fn | Idle];last by left.
   right. have [_ V] := node_legacy choices phase [::] te wires _ _ (view_nodes view 44045%num (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 0 Logic.eq_refl)) Logic.eq_refl.
   rewrite value_binary value_ref value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in V. rewrite (field_type view 41539%num 7 Logic.eq_refl) Fn in V.
   exact V. }
 have Z44042 := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires 44042%num 41543%num 44045%num
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 41543%num Logic.eq_refl)
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 44045%num Logic.eq_refl)
   Entry (view_nodes view 44042%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (44045%num))) (statement 1 Logic.eq_refl)).
 have Z44040 := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires 44040%num 44042%num 44041%num
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 44042%num Logic.eq_refl)
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 44041%num Logic.eq_refl)
   (or_introl Z44042) (view_nodes view 44040%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44042%num)) (@Eref VarOrder.T (44041%num))) (statement 2 Logic.eq_refl)).
 have Z43314 := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires 43314%num 44040%num 44039%num
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 44040%num Logic.eq_refl)
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 44039%num Logic.eq_refl)
   (or_introl Z44040) (view_nodes view 43314%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44040%num)) (@Eref VarOrder.T (44039%num))) (statement 3 Logic.eq_refl)).
 have Z43313 := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires 43313%num 43315%num 43314%num
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 43315%num Logic.eq_refl)
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 43314%num Logic.eq_refl)
   (or_intror Z43314) (view_nodes view 43313%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43315%num)) (@Eref VarOrder.T (43314%num))) (statement 4 Logic.eq_refl)).
 have Z43310 := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires 43310%num 43313%num 43312%num
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 43313%num Logic.eq_refl)
   (DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.type1 view 43312%num Logic.eq_refl)
   (or_introl Z43313) (view_nodes view 43310%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43313%num)) (@Eref VarOrder.T (43312%num))) (statement 5 Logic.eq_refl)).
 exact Z43310.
Qed.

Theorem hint_execute :
 Store.acc 8009%num wires=[::true] -> Store.acc 7951%num wires=[::false] ->
 Store.acc 7967%num wires=from_nat 3 0 -> is_zero (Store.acc 41529%num wires)=true ->
 Store.acc 43257%num wires=[::false].
Proof.
 move=> Valid Flush Unit Carried.
 have Idle := CSRInstructionValidPortGate.CSRInstructionValidPortGate.values view
   true false false false false Unit Valid Flush 41543%num [::false] (or_intror (or_introl Logic.eq_refl)).
 by rewrite (guard2 view) /high (local_legal (or_intror Idle)) Carried.
Qed.

Theorem breakpoint_selected :
 active view -> low 12 (Store.acc 7572%num wires)=from_N 12 1 ->
 Store.acc 41496%num wires=[::true] /\ Store.acc 42038%num wires=[::true] /\ dut_selected 13.
Proof.
 move=> On Imm. have [Live Break] := break_live view On Imm.
 have Bit : Store.acc 43250%num wires=[::true] by rewrite (guard3 view) /high Break.
 split; first exact Live. split; first exact (raise3 Bit).
 split.
 - change (is_zero (Store.acc 43250%num wires)=false). by rewrite Bit.
 - move=> k Above Below. move/ltP:Above=>A;move/ltP:Below=>B;lia.
Qed.

Lemma above_calls :
 carried_clear -> Store.acc 43310%num wires=[::false] -> Store.acc 43311%num wires=[::false] ->
 forall k, 8<k -> k<14 -> is_zero (Store.acc (nth 0%num dut_guards k) wires)=true.
Proof.
 move=> [C0 [C2 [C1 [C12 C3]]]] IL BR k Above Below.
 have Cases : k= 9 \/ k= 10 \/ k= 11 \/ k= 12 \/ k= 13 by move/ltP:Above=>A;move/ltP:Below=>B;lia.
 destruct Cases as [A|[A|[A|[A|A]]]]; subst k.
 - change (is_zero (Store.acc 43259%num wires)=true). by rewrite (guard0 view) /high C0.
 - change (is_zero (Store.acc 43257%num wires)=true). by rewrite (guard2 view) /high IL C2.
 - change (is_zero (Store.acc 43255%num wires)=true). by rewrite (guard1 view) /high C1.
 - change (is_zero (Store.acc 43253%num wires)=true). by rewrite (guard12 view) /high C12.
 - change (is_zero (Store.acc 43250%num wires)=true). by rewrite (guard3 view) /high BR C3.
Qed.

Theorem machine_call_selected :
 active view -> low 12 (Store.acc 7572%num wires)=from_N 12 0 ->
 Store.acc 41960%num wires=from_nat 2 3 -> carried_clear ->
 Store.acc 41496%num wires=[::true] /\ Store.acc 42038%num wires=[::true] /\ dut_selected 8.
Proof.
 move=> On Imm Mode Clear. have [Live [BR EC]] := machine_flags view false On Imm Mode.
 have [_ [_ [Fn _]]] := ports view On.
 have Bit : Store.acc 43261%num wires=[::true] by rewrite (guard11 view) /high EC.
 split; first exact Live. split; first exact (raise11 Bit).
 split; last exact (above_calls Clear (local_legal (or_introl Fn)) BR).
 change (is_zero (Store.acc 43261%num wires)=false). by rewrite Bit.
Qed.

Lemma above_store :
 Store.acc 7967%num wires=from_nat 3 1 -> carried_clear -> calls_clear ->
 forall k, 5<k -> k<14 -> is_zero (Store.acc (nth 0%num dut_guards k) wires)=true.
Proof.
 move=> Unit Clear [C8 [C9 C11]] k Above Below.
 have [_ [IL [BR [EC [ES EU]]]]] := DUTLSUCSRExceptionInactive.DUTLSUCSRExceptionInactive.lsu_csr_exception_inactive view Unit.
 case: (ltnP 8 k)=> Test; first exact (above_calls Clear IL BR k Test Below).
 have Cases : k= 6 \/ k= 7 \/ k= 8 by move/ltP:Above=>A;move/leP:Test=>B;lia.
 destruct Cases as [A|[A|A]]; subst k.
 - change (is_zero (Store.acc 43265%num wires)=true). by rewrite (guard8 view) /high EU C8.
 - change (is_zero (Store.acc 43263%num wires)=true). by rewrite (guard9 view) /high ES C9.
 - change (is_zero (Store.acc 43261%num wires)=true). by rewrite (guard11 view) /high EC C11.
Qed.
Lemma linked4 b : Store.acc 44972%num wires=[::b] -> Store.acc 43269%num wires=[::b].
Proof.
 move=> Fault.
 rewrite (guard4 view) /high (lane_reference_connection view 41527%num 41526%num 1
    (IMCExceptionSystemVector.IMCExceptionSystemVector.statement 27 Logic.eq_refl)
    (IMCExceptionSystemVector.IMCExceptionSystemVector.field_type view 41527%num 1 Logic.eq_refl))
    (lane_reference_connection view 41526%num 44972%num 1 (statement 6 Logic.eq_refl) (field_type view 41526%num 1 Logic.eq_refl)) Fault.
 destruct b;reflexivity.
Qed.
Lemma linked6 b : Store.acc 44971%num wires=[::b] -> Store.acc 43267%num wires=[::b].
Proof.
 move=> Fault.
 rewrite (guard6 view) /high (lane_reference_connection view 41524%num 41523%num 1
    (IMCExceptionSystemVector.IMCExceptionSystemVector.statement 29 Logic.eq_refl)
    (IMCExceptionSystemVector.IMCExceptionSystemVector.field_type view 41524%num 1 Logic.eq_refl))
    (lane_reference_connection view 41523%num 44971%num 1 (statement 7 Logic.eq_refl) (field_type view 41523%num 1 Logic.eq_refl)) Fault.
 destruct b;reflexivity.
Qed.
Theorem store_selected :
 Store.acc 7967%num wires=from_nat 3 1 -> carried_clear -> calls_clear ->
 Store.acc 44971%num wires=[::true] ->
 Store.acc 42038%num wires=[::true] /\ dut_selected 5.
Proof.
 move=> Unit Clear Calls Fault. have Bit := linked6 true Fault.
 split; first exact (raise6 Bit). split; last exact (above_store Unit Clear Calls).
 change (is_zero (Store.acc 43267%num wires)=false). by rewrite Bit.
Qed.
Theorem load_selected :
 Store.acc 7967%num wires=from_nat 3 1 -> carried_clear -> calls_clear ->
 Store.acc 44972%num wires=[::true] -> Store.acc 44971%num wires=[::false] ->
 Store.acc 42038%num wires=[::true] /\ dut_selected 4.
Proof.
 move=> Unit Clear Calls Fault Other. have Bit := linked4 true Fault.
 split; first exact (raise4 Bit). split.
 - change (is_zero (Store.acc 43269%num wires)=false). by rewrite Bit.
 - move=> k Above Below. case: (ltnP 5 k)=> Test;first exact (above_store Unit Clear Calls k Test Below).
   have Eq : k= 5 by move/ltP:Above=>A;move/leP:Test=>B;lia.
   subst k. change (is_zero (Store.acc 43267%num wires)=true). by rewrite (linked6 false Other).
Qed.
End Actual.
Print Assumptions hint_execute.
Print Assumptions breakpoint_selected.
Print Assumptions machine_call_selected.
Print Assumptions store_selected.
Print Assumptions load_selected.
End IMCExceptionSystemWinners.
