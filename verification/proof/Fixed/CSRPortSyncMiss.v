From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortActivity
 CSRPortDecode CSRPortTrapLogic CSRPortInvalidForms CSRPortRequestsTrap CSRPortSyncTrap CSRPortSyncGuard
 EventPortVector EventPortReferenceVector EventPortSources CSRPortCauseInput CSRPortOpcode
 FixedCSRAllowed CSRPortLegalBits.
From NutFixed Require Import CSRPortSyncInput CSRPortSelectors CSRPortIRQRoute CSRPortWritePolicy
 CSRPortGuardIntent CSRPortGuardPolicy CSRPortDeniedGuard CSRPortTrap CSRPortDeniedTrap.
Module CSRPortSyncMiss.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortSyncTrap.CSRPortSyncTrap EventPortVector.EventPortVector EventPortSources.EventPortSources
 CSRPortSyncInput.CSRPortSyncInput.
Module W:=CSRPortWritePolicy.CSRPortWritePolicy.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition addresses := [::321;322;834;774;833;773;771;770].
Definition outside y := forall n,List.In n addresses -> W.hit y n=false.
Lemma suppress x y w n :
 CSRPortSelectors.CSRPortSelectors.aligned x y -> outside y ->
 W.code w n -> List.In n addresses ->
 CSRPortIRQRoute.CSRPortIRQRoute.strobe x w n=false.
Proof.
 move=> [Same [Len Width]] Absent Code In.
 by rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select _ _ _ _ Code Width Len Same) (Absent _ In) andbF.
Qed.
Definition remote x y :=
 active x 76042%num=false /\ CSRPortSelectors.CSRPortSelectors.aligned x y /\ outside y /\
 active x 77895%num=true /\ active y 11610%num=true /\ active y 19315%num=true /\
 CSRPortSyncTrap.CSRPortSyncTrap.destination x y /\ pc x y.
Module TrapMiss.
Import CSRPortTrap.CSRPortTrapIntent CSRPortTrapRelaxed.
Lemma transition x y :
 CSRPortInvalidForms.CSRPortInvalidForms.disabled y -> remote x y ->
 raw_cause x=reference_cause y -> RequestsTrap.issue (Some x) y.
Proof.
 move=> Off [Reset [Align [Out [TrapBit [Enable [Fault [[Target Width] PC]]]]]]] Cause.
 have Q321:=suppress x y 9 321 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q322:=suppress x y 9 322 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q834:=suppress x y 10 834 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q774:=suppress x y 10 774 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 unfold CSRPortIRQRoute.CSRPortIRQRoute.strobe in Q321,Q322,Q834,Q774.
 unfold RequestsTrap.issue.
 rewrite (CSRPortDeniedTrap.CSRPortDeniedTrap.sepc y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.scause y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.mcause y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.mcounteren y Off).
 unfold CSRPortDeniedTrap.CSRPortDeniedTrap.sepc_rest,
   CSRPortDeniedTrap.CSRPortDeniedTrap.scause_rest,
   CSRPortDeniedTrap.CSRPortDeniedTrap.mcause_rest,branch.
 unfold raw_cause,reference_cause in Cause. unfold pc in PC.
 split;[left|split;[left|split;left]].
 all: unfold previous,sepc_issue,scause_issue,mcause_issue,mcounteren_issue,
          CSRPortTrapLogic.CSRPortTrapLogic.reset,choose;
   rewrite Reset ?TrapBit ?Enable ?Fault ?Target ?Q321 ?Q322 ?Q834 ?Q774 ?Cause;
   case Decision:(active x 77999%num) in Width PC |- *;
   destruct Width as [Low High];rewrite ?Low ?High ?PC;reflexivity.
Qed.
Print Assumptions transition.
End TrapMiss.
Module GuardMiss.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy.
Lemma transition x y :
 CSRPortInvalidForms.CSRPortInvalidForms.disabled y -> remote x y ->
 RequestsGuard.issue (Some x) y.
Proof.
 move=> Off [Reset [Align [Out [TrapBit [Enable [Fault [[Target Width] PC]]]]]]].
 have Q833:=suppress x y 10 833 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q773:=suppress x y 10 773 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q771:=suppress x y 10 771 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 have Q770:=suppress x y 10 770 Align Out ltac:(vm_compute;repeat split;reflexivity) ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right]).
 unfold CSRPortIRQRoute.CSRPortIRQRoute.strobe in Q833,Q773,Q771,Q770.
 unfold RequestsGuard.issue.
 rewrite (CSRPortDeniedGuard.CSRPortDeniedGuard.mepc y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.mtvec y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.mideleg y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.medeleg y Off).
 unfold CSRPortDeniedGuard.CSRPortDeniedGuard.mepc_rest,branch. unfold pc in PC.
 split;[left|split;[left|split;left]].
 all: unfold previous,mepc_issue,mtvec_issue,mideleg_issue,medeleg_issue,
          CSRPortTrapLogic.CSRPortTrapLogic.reset,choose;
   rewrite Reset ?TrapBit ?Enable ?Fault ?Target ?Q833 ?Q773 ?Q771 ?Q770;
   case Decision:(active x 77999%num) in Width PC |- *;
   destruct Width as [Low High];rewrite ?Low ?High ?PC;(split;[reflexivity|exact Logic.I]).
Qed.
Print Assumptions transition.
End GuardMiss.
Theorem actual {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 active x 76042%num=false -> CSRPortSelectors.CSRPortSelectors.aligned x y -> outside y ->
 active y 11610%num=true -> CSRPortInvalidForms.CSRPortInvalidForms.disabled y ->
 source x y -> RequestsTrap.issue (Some x) y /\ RequestsGuard.issue (Some x) y.
Proof.
 move=> x y Reset Align Out Live Closed Source.
 have Target:=fields x y Source.
 have [Vec [Quiet [Trap [Raised [_ [_ PC]]]]]]:=Source.
 have Fault:active y 19315%num=true:=Logic.eq_trans (reference_decision u) Raised.
 have Ctrl:remote x y:=conj Reset (conj Align (conj Out (conj Trap (conj Live (conj Fault (conj Target PC)))))).
 split;last exact (GuardMiss.transition x y Closed Ctrl).
 apply (TrapMiss.transition x y Closed Ctrl).
 have [m [Bits [_ Cause]]]:=Vec.
 have [A B]:=CSRPortCauseInput.CSRPortCauseInput.actual v m Bits Quiet.
 rewrite Cause in B.
 have [_ C0]:=EventPortReferenceVector.EventPortReferenceVector.priority u (physical y) (actual_flags u).
 unfold raw_cause,reference_cause,x,y. rewrite A B C0. exact (expansion _).
Qed.
Print Assumptions actual.
End CSRPortSyncMiss.
