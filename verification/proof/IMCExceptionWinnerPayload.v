From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryCanonicalAddress39.
From NutProof Require IMCExceptionWinnerRows IMCExceptionLSUWinners IMCExceptionInactiveLSU
 IMCExceptionMisalignmentWires IMCExceptionTvalStep IMCExceptionWriteback.
Module IMCExceptionWinnerPayload.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionWinningCause.IMCExceptionWinningCause.
Import IMCExceptionWriteback.IMCExceptionWriteback.
Local Opaque Store.acc TE.vtyp.

Definition address_fields (d r:Store.t) (store:bool) :=
 let addr:=Store.acc (if store then 15116%num else 15120%num) r in
 low 39(Store.acc 43615%num d)=low 39 addr /\
 MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical (low 64 addr).
Definition address_for d r f := match f with
 | machine_call | breakpoint => True
 | load_misaligned => address_fields d r false
 | store_misaligned => address_fields d r true end.

Section EX.
Context {choices k prev inputs states}
 (ex:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) prev inputs states).
Local Notation d := (lane_store ex).
Lemma load_trigger : dut_selected ex 4 -> is_zero(Store.acc 43598%num d)=false.
Proof.
 move=>[Load _]. change(is_zero(Store.acc 43269%num d)=false)in Load.
 have V:=wire_bits ex 44972%num 45248%num
   ltac:(cbn[IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.statements List.In];tauto) Logic.eq_refl.
 rewrite(linked4 ex _ V)in Load.
 rewrite(source_bits ex).
 case:(is_zero(Store.acc 44972%num d)) in Load|-*;first discriminate Load. reflexivity.
Qed.
Lemma store_trigger : dut_selected ex 5 -> is_zero(Store.acc 43598%num d)=false.
Proof.
 move=>[StoreBit _]. change(is_zero(Store.acc 43267%num d)=false)in StoreBit.
 have V:=wire_bits ex 44971%num 45247%num
   ltac:(cbn[IMCExceptionMisalignmentWires.IMCExceptionMisalignmentWires.statements List.In];tauto) Logic.eq_refl.
 rewrite(linked6 ex _ V)in StoreBit.
 rewrite(source_bits ex).
 case:(is_zero(Store.acc 44971%num d)) in StoreBit|-*;first discriminate StoreBit.
 by case:(is_zero(Store.acc 44972%num d)).
Qed.

(* An LSU fault cannot select the local breakpoint or machine call
   because the same captured LSU owner has no carried system guards. *)
Lemma system_quiet tokens stores owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 fault_owner d -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 41573%num d=[::Store.acc 7967%num d == from_nat 3 1] ->
 forall n,5<n -> n<14 -> dut_selected ex n -> is_zero(Store.acc 43598%num d)=true.
Proof.
 move=>History Slot Owner Idle Port n Lower Upper [On _].
 destruct Owner as [[FU _]|[FU _]].
 - have [Clear Calls]:=IMCExceptionLSUWinners.IMCExceptionLSUWinners.local_prefix
     ex tokens stores owner History Slot FU.
   have Off:=above_store ex FU Clear Calls n Lower Upper.
   by rewrite Off in On.
 - have [L S]:=IMCExceptionInactiveLSU.IMCExceptionInactiveLSU.inactive ex Idle
     ltac:(rewrite Port FU;reflexivity).
   by rewrite (source_bits ex) L S.
Qed.

Theorem active {p older later st} (obs:edge_view choices p older later st) f :
 (forall n,5<n -> n<14 -> dut_selected ex n -> is_zero(Store.acc 43598%num d)=true) ->
 dut_selected ex (index f) -> winning ex obs f -> address_for d (lane_store obs) f ->
 IMCExceptionTvalStep.IMCExceptionTvalStep.payload_condition ex obs.
Proof.
 move=>Quiet Selected Win Address.
 have [_ Code]:=priorities ex obs f Win.
 destruct f.
 - left. split;first exact(Quiet 13 Logic.eq_refl Logic.eq_refl Selected). right. by left.
 - left. split;first exact(Quiet 8 Logic.eq_refl Logic.eq_refl Selected). right. by right.
 - right. exists false. exact(conj (load_trigger Selected) (conj Code Address)).
 - right. exists true. exact(conj (store_trigger Selected) (conj Code Address)).
Qed.
End EX.
End IMCExceptionWinnerPayload.
