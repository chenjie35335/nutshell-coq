From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionWinningPriority IMCExceptionReferenceCode.
Module IMCExceptionWinningCause.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionWinningPriority.IMCExceptionWinningPriority.
Local Opaque TE.vtyp.

Inductive fault := breakpoint | machine_call | load_misaligned | store_misaligned.
Definition number f := match f with
 | breakpoint=>3 | machine_call=>11 | load_misaligned=>4 | store_misaligned=>6 end.
Definition index f := match f with
 | breakpoint=>13 | machine_call=>8 | load_misaligned=>4 | store_misaligned=>5 end.
Definition left_guards := map (@fst VarOrder.T VarOrder.T) guards.
Definition right_guards := map (@snd VarOrder.T VarOrder.T) guards.
Definition above (ids:seq VarOrder.T) (s:Store.t) i : Prop :=
 forall k,i<k -> k<14 -> is_zero (Store.acc (nth 0%num ids k) s)=true.
Definition selected (ids:seq VarOrder.T) (s:Store.t) f : Prop :=
 is_zero (Store.acc (nth 0%num ids (index f)) s)=false /\ above ids s (index f).
Section Pair.
Context {choices p q older dut_input s later j t}
 (dut:edge_view choices p older dut_input s)
 (reference:edge_view choices q later j t).
Local Notation d := (lane_store dut).
Local Notation r := (lane_store reference).
Definition both (x y:VarOrder.T) : Prop :=
 is_zero (Store.acc x d)=false /\ is_zero (Store.acc y r)=false.
Definition winning f : Prop :=
 match f with
 | breakpoint=>both 43250%num 35015%num
 | machine_call=>both 43261%num 36279%num /\ higher_clear dut reference 8
 | load_misaligned=>both 43269%num 36324%num /\ higher_clear dut reference 4
 | store_misaligned=>both 43267%num 36300%num /\ higher_clear dut reference 5
 end.

Lemma prefixes i :
 above left_guards d i -> above right_guards r i -> higher_clear dut reference i.
Proof.
 move=>Left Right k H K.
 have D:=Left k H K. have R:=Right k H K.
 unfold left_guards in D. unfold right_guards in R.
 rewrite (nth_map (0%num,0%num)) in D;last exact K.
 rewrite (nth_map (0%num,0%num)) in R;last exact K.
 exact (conj D R).
Qed.
Theorem join f :
 selected left_guards d f -> selected right_guards r f -> winning f.
Proof.
 move=>[D LowerD] [R LowerR]. have Both:=prefixes (index f) LowerD LowerR.
 destruct f.
 - exact (conj D R).
 - exact (conj (conj D R) Both).
 - exact (conj (conj D R) Both).
 - exact (conj (conj D R) Both).
Qed.

(* The same higher-priority prefix proves the event code comparison
   and selects the reference payload arm for saved trap-value updates. *)
Theorem priorities f :
 winning f ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)) /\
 Store.acc 14917%num r=from_nat 6 (number f).
Proof.
 destruct f.
 - move=>[D R]. exact(winning_3 dut reference D R).
 - move=>[[D R] Prefix]. exact(winning_11 dut reference D R Prefix).
 - move=>[[D R] Prefix]. exact(winning_4 dut reference D R Prefix).
 - move=>[[D R] Prefix]. exact(winning_6 dut reference D R Prefix).
Qed.

Theorem agreement f :
 is_zero (Store.acc 9772%num r)=false -> is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 winning f ->
 zext 60 (low 4 (Store.acc 42652%num d))=Store.acc 8912%num r /\
 Store.acc 14917%num r=from_nat 6 (number f).
Proof.
 move=>Valid Event Machine Xlen Selected.
 rewrite (IMCExceptionReferenceCode.IMCExceptionReferenceCode.reference_code reference Valid Event Machine Xlen).
 exact(priorities f Selected).
Qed.
End Pair.
Print Assumptions join.
Print Assumptions priorities.
Print Assumptions agreement.
End IMCExceptionWinningCause.
