From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortActivity
 CSRPortDecode CSRPortTrapLogic CSRPortInvalidForms CSRPortRequestsTrap CSRPortSyncTrap CSRPortSyncGuard
 EventPortVector EventPortReferenceVector EventPortSources CSRPortCauseInput CSRPortOpcode
 FixedCSRAllowed CSRPortLegalBits CSRPortTrapPulse.
Module CSRPortSyncInput.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortSyncTrap.CSRPortSyncTrap EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition source x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.comparable x y /\
 Store.acc 77856%num x=[::false] /\ active x 77895%num=true /\
 raised (physical y)=true /\ active x 77999%num=active y 19152%num /\
 EventPortSources.EventPortSources.destination y /\ pc x y.
Lemma fields x y : source x y -> CSRPortSyncTrap.CSRPortSyncTrap.destination x y.
Proof.
 move=> [_ [_ [_ [_ [Agree [Dest _]]]]]].
 unfold EventPortSources.EventPortSources.destination in Dest.
 unfold CSRPortSyncTrap.CSRPortSyncTrap.destination. rewrite Agree /active.
 case D:(is_zero (Store.acc 19152%num y)) in Dest |- *;
   move:Dest=> [A [B C0]];rewrite A B C0;repeat split.
Qed.
Theorem actual {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 active x 76042%num=false -> is_zero (Store.acc 79019%num x)=true ->
 active y 11610%num=true -> CSRPortInvalidForms.CSRPortInvalidForms.disabled y ->
 source x y -> RequestsTrap.issue (Some x) y /\ RequestsGuard.issue (Some x) y.
Proof.
 move=> x y Reset Off Live Closed Source.
 have Target:=fields x y Source.
 have [Vec [Quiet [Trap [Raised [_ [_ PC]]]]]]:=Source.
 have Fault:active y 19315%num=true:=Logic.eq_trans (reference_decision u) Raised.
 have Ctrl:control x y:=conj Reset (conj Off (conj Trap (conj Live (conj Fault (conj Target PC))))).
 split;last exact (CSRPortSyncGuard.CSRPortSyncGuard.transition x y Closed Ctrl).
 apply (transition x y Closed Ctrl).
 have [m [Bits [_ Cause]]]:=Vec.
 have [A B]:=CSRPortCauseInput.CSRPortCauseInput.actual v m Bits Quiet.
 rewrite Cause in B.
 have [_ C0]:=EventPortReferenceVector.EventPortReferenceVector.priority u (physical y) (actual_flags u).
 unfold raw_cause,reference_cause,x,y. rewrite A B C0. exact (expansion _).
Qed.
Theorem illegal {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 active x 76042%num=false -> is_zero (Store.acc 79019%num x)=true ->
 active y 11610%num=true ->
 opcode (Store.acc 19145%num y)=CSRPortOpcode.CSRPortOpcode.literal32 f ->
 FixedCSRAllowed.FixedCSRAllowed.invalid y (CSRPortLegalBits.CSRPortLegalBits.mapped f) ->
 source x y -> RequestsTrap.issue (Some x) y /\ RequestsGuard.issue (Some x) y.
Proof.
 move=> x y Reset Off Live Code Invalid.
 exact (actual v u Reset Off Live (CSRPortInvalidForms.CSRPortInvalidForms.actual u f Code Invalid)).
Qed.
Print Assumptions actual.
Print Assumptions illegal.
End CSRPortSyncInput.
