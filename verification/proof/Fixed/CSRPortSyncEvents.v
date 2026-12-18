From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData
 CSRPortSyncInput CSRPortSyncIdle CSRPortRequestsTrap CSRPortPlainOther CSRPortInvalidForms
 CSRPortOpcode CSRPortDecode CSRPortTransaction CSRPortPlainAccess FixedCSRAllowed.
Module CSRPortSyncEvents.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition clear x y :=
 active x 77895%num=false /\ (active y 11610%num=true -> active y 19315%num=false).
Definition event x y := clear x y \/
 (active x 76042%num=false /\ active y 11610%num=true /\ CSRPortSyncInput.CSRPortSyncInput.source x y).
Definition blocked y := active y 11610%num=false \/ CSRPortInvalidForms.CSRPortInvalidForms.disabled y.
Definition both q y := RequestsTrap.issue q y /\ RequestsGuard.issue q y.
Theorem on_event {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 blocked y -> event x y -> both (Some x) y.
Proof.
 move=> x y Idle Block [[IdleX IdleY]|[Reset [Live Source]]].
 - have Quiet:CSRPortSyncIdle.CSRPortSyncIdle.quiet y.
   { case V:(active y 11610%num);last by left.
     right. split;last exact (IdleY V).
     case:Block=>[Off|Closed];last exact Closed. by rewrite V in Off. }
   have Off:CSRPortSyncIdle.CSRPortSyncIdle.off x.
   { case:Idle=>[Reset|D];[by left|right;exact (conj D IdleX)]. }
   exact (conj (CSRPortSyncIdle.CSRPortSyncIdle.Trap.silence x y Quiet Off)
      (CSRPortSyncIdle.CSRPortSyncIdle.Guard.silence x y Quiet Off)).
 - refine (CSRPortSyncInput.CSRPortSyncInput.actual v u Reset _ Live _ Source).
   + case:Idle=>[High|D];last exact D. by rewrite Reset in High.
   + case:Block=>[Off|Closed];last exact Closed. by rewrite Live in Off.
Qed.
Lemma unrelated y : CSRPortPlainOther.CSRPortPlainOther.unrelated y -> blocked y.
Proof.
 move=> [Off|Miss];first by left. right. move=> g. by rewrite (Miss g).
Qed.
Lemma invalid {choices phase states st te}
 (u:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in fetched f y ->
 FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f) -> blocked y.
Proof.
 move=> y [_ Code] Invalid. right.
 exact (CSRPortInvalidForms.CSRPortInvalidForms.actual u f Code Invalid).
Qed.
Print Assumptions on_event.
Print Assumptions unrelated.
Print Assumptions invalid.
End CSRPortSyncEvents.
