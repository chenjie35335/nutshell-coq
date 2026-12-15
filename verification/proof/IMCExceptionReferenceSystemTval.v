From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require IMCExceptionPriorityPrefix IMCExceptionReferenceOriginWinning
 IMCExceptionReferenceTValPayload IMCExceptionReferenceTarget IMCExceptionSystemEvent.

Module IMCExceptionReferenceSystemTval.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionSystemEvent.IMCExceptionSystemEvent.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Local Notation member := IMCExceptionPriority.IMCExceptionPriority.member.
Local Notation fields := IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.fields.
Local Notation coded := IMCExceptionPriority.IMCExceptionPriority.coded.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoCircuit.LoCircuit.pending.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation saved := (LoCircuit.LoCircuit.next_registers (view_state view)).

(* Only the reference literal and the width of its fallback enter this equation. *)
Lemma cause_mux y h ry literal :
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T h)
   (@Econst VarOrder.T (Fuint 5) literal) (@Eref VarOrder.T ry)))
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 (ry,Fuint 6) \in fields ->
 Store.acc y s=if is_zero (Store.acc h s) then low 6 (Store.acc ry s) else coded 5 literal 6.
Proof.
 move=>At Member.
 have T:=IMCExceptionPriorityPrefix.IMCExceptionPriorityPrefix.field_type view ry 6 Member.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ At) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V.
 cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite T fit_uint_low in V.
 rewrite V. case:(is_zero (Store.acc h s)); last reflexivity.
 change (low 6 (zext 0 (Store.acc ry s))=low 6 (Store.acc ry s)).
 by rewrite zext0.
Qed.

Lemma last_mux :
 Store.acc 14917%num s=
 if is_zero (Store.acc 35015%num s) then low 6 (Store.acc 35014%num s) else from_nat 6 3.
Proof.
 exact (cause_mux 14917%num 35015%num 35014%num [::true;true;false;false;false]
   (member 27 Logic.eq_refl) Logic.eq_refl).
Qed.

Theorem ebreak_cause :
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc (key EBREAK) s)=false ->
 Store.acc 14917%num s=from_nat 6 3.
Proof.
 move=>Valid Active. change (is_zero (Store.acc 30289%num s)=false) in Active.
 by rewrite last_mux (guard_35015 view Valid) Active.
Qed.

(* ECALL selects position 8. Higher stages 9 through 13 pass the same
   six bits. Lower stages 0 through 7 may have arbitrary values. *)
Theorem ecall_cause :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc (key ECALL) s)=false ->
 Store.acc 14917%num s=from_nat 6 11.
Proof.
 move=>Machine Valid Active.
 have [On Higher]:=reference_selected view ECALL Machine Valid Active Machine.
 change (is_zero (Store.acc 36279%num s)=false) in On.
 have H9:=Higher 9 Logic.eq_refl Logic.eq_refl.
 have H10:=Higher 10 Logic.eq_refl Logic.eq_refl.
 have H11:=Higher 11 Logic.eq_refl Logic.eq_refl.
 have H12:=Higher 12 Logic.eq_refl Logic.eq_refl.
 have H13:=Higher 13 Logic.eq_refl Logic.eq_refl.
 cbn [reference_guards nth] in H9,H10,H11,H12,H13.
 rewrite last_mux H13
  (cause_mux 35014%num 35020%num 35019%num [::false;false;true;true;false]
   (member 25 Logic.eq_refl) Logic.eq_refl) H12
  (cause_mux 35019%num 35026%num 35025%num [::true;false;false;false;false]
   (member 23 Logic.eq_refl) Logic.eq_refl) H11
  (cause_mux 35025%num 35029%num 35028%num [::false;true;false;false;false]
   (member 21 Logic.eq_refl) Logic.eq_refl) H10
  (cause_mux 35028%num 36074%num 36073%num [::false;false;false;false;false]
   (member 19 Logic.eq_refl) Logic.eq_refl) H9
  (cause_mux 36073%num 36279%num 36278%num [::true;true;false;true;false]
   (member 17 Logic.eq_refl) Logic.eq_refl) On.
 reflexivity.
Qed.

Theorem system_cause (call:bool) :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key (system_instruction call)) s)=false ->
 Store.acc 14917%num s=from_nat 6 (if call then 11 else 3).
Proof.
 move=>Machine Valid. destruct call.
 - exact (ecall_cause Machine Valid).
 - exact (ebreak_cause Valid).
Qed.

Lemma machine_local :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 14872%num s)=true.
Proof.
 move=>Machine. apply (IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.machine_nondelegation view).
 have T:=IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.field_type view 9626%num (Fuint 2) ltac:(by left).
 have [_ V]:=node_legacy _ _ _ _ _ _ _
   (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view
     (178,12) 14667%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in V. by rewrite V T value_ref Machine.
Qed.

Theorem system_mtval (call:bool) :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key (system_instruction call)) s)=false ->
 Store.acc 14551%num s=from_nat 8 64 ->
 Store.acc 8981%num s=zeros 64.
Proof.
 move=>Machine Valid Active XLEN.
 have Event:is_zero (Store.acc 14810%num s)=false.
 { destruct call.
   - by rewrite (ecall_raises view Valid Active Machine).
   - by rewrite (ebreak_raises view Valid Active). }
 rewrite (IMCExceptionReferenceTValPayload.IMCExceptionReferenceTValPayload.machine_mtval
    view Valid Event (machine_local Machine) XLEN) (system_cause call Machine Valid Active).
 by destruct call.
Qed.

Theorem system_next (call:bool) :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc (key (system_instruction call)) s)=false ->
 Store.acc 14551%num s=from_nat 8 64 ->
 is_zero (Store.acc 8902%num s)=true ->
 Store.acc 9665%num saved=zeros 64.
Proof.
 move=>Machine Valid Active XLEN Reset.
 rewrite (proj2 (IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear view Reset)).
 exact (system_mtval call Machine Valid Active XLEN).
Qed.
End Actual.
Print Assumptions cause_mux.
Print Assumptions ebreak_cause.
Print Assumptions ecall_cause.
Print Assumptions system_cause.
Print Assumptions machine_local.
Print Assumptions system_mtval.
Print Assumptions system_next.
End IMCExceptionReferenceSystemTval.
