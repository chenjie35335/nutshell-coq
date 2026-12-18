From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortTransaction CSRPortALU CSRPortOpcode CSRPortPlainFrame CSRPortPlainAccess CSRPortPlainEnable
 CSRPortWritePolicy CSRPortPlainMatch CSRPortIRQRoute CSRPortPermission CSRPortSelectors
 CSRPortIssueEnable CSRPortPrivCheck CSRPortInvalidForms CSRPortSilent FixedCSRAllowed.
From NutFixed Require Import CSRPortSoftware CSRPortTrap CSRPortTrapRoute CSRPortGuard CSRPortGuardIntent CSRPortGuardPolicy CSRPortGuardRoute CSRPortRequestsTrap.
From NutFixed Require Import CSRPortSyncCells CSRPortSyncEvents CSRPortPlainOther CSRPortActivity FixedCSRGuards.
From NutFixed Require Import CSRPortSyncFault CSRPortSyncMiss CSRPortSyncInput CSRPortSyncIdle CSRPortLegalBits.
Module CSRPortSyncControl.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortSyncCells.CSRPortSyncCells CSRPortSyncEvents.CSRPortSyncEvents.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition control x y :=
 event x y /\ (forall f,fetched f y ->
  FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false -> clear x y).
Lemma legal y f : selected y -> size (Store.acc 19671%num y) = 12 ->
 denied y=false -> FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)=false.
Proof.
 move=> [n [In Hit]] Len Ok.
 have Addr:=selected_address y n Len Hit.
 have /andP[Member Open]:=proj1 (supported _ In).
 rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid /FixedCSRAllowed.FixedCSRAllowed.absent
 /FixedCSRAllowed.FixedCSRAllowed.protected Addr Member (negbTE Open).
 rewrite andFb !orbF. exact Ok.
Qed.
Lemma both_groups x y f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 clear x y -> controls x y f -> prepared x y f -> both (Some x) y.
Proof.
 move=> Fetch Addr [Idle Good] Gates Safe. have No:=Good (proj1 Fetch).
 exact (conj (TrapCells.group x y f Fetch Addr Idle No Gates Safe)
  (GuardCells.group x y f Fetch Addr Idle No Gates Safe)).
Qed.
Section Snap.
Context {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2).
Local Notation x := (C.current_values st0).
Local Notation y := (C.current_values st2).
Lemma remote f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 control x y -> ~selected y -> both (Some x) y.
Proof.
 move=> Fetch Addr [Events Normal] Other.
 have [Gates Safe]:=outside x y f Other.
 case Bad:(FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f));last
   exact (both_groups x y f Fetch Addr (Normal f Fetch Bad) Gates Safe).
 case:Events=>[Clear|[Reset [Live Source]]];first exact (both_groups x y f Fetch Addr Clear Gates Safe).
 have Skip:CSRPortSyncMiss.CSRPortSyncMiss.outside y.
 { move=> n In. case E:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last reflexivity.
   exfalso. apply Other. exists n. exact (conj In E). }
 have Block:=CSRPortInvalidForms.CSRPortInvalidForms.actual u f (proj2 Fetch) Bad.
 exact (CSRPortSyncMiss.CSRPortSyncMiss.actual v u Reset Addr Skip Live Block Source).
Qed.
Lemma fault f :
 fetched f y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 control x y -> (selected y -> denied y=false -> requests_write f y=true -> False) ->
 both (Some x) y.
Proof.
 move=> Fetch Idle [Events Normal] Limit.
 case Bad:(FixedCSRAllowed.FixedCSRAllowed.invalid y (mapped f)).
 - exact (on_event v u Idle (invalid u f Fetch Bad) Events).
 have IdleBoth:=Normal f Fetch Bad.
 have Skip:=CSRPortSyncFault.CSRPortSyncFault.cutoff u f Limit.
 exact (conj (CSRPortSyncFault.CSRPortSyncFault.TrapFault.quiet x y f Fetch Idle IdleBoth Skip)
  (CSRPortSyncFault.CSRPortSyncFault.GuardFault.quiet x y f Fetch Idle IdleBoth Skip)).
Qed.
Lemma refuse f :
 CSRPortALU.CSRPortALU.operands x -> fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y -> privilege_prior x y -> denied y=true ->
 control x y -> both (Some x) y.
Proof.
 move=> Oper Fetch Addr [_ [_ [_ [_ [Width _]]]]] Priv Bad [Events _].
 have [Off Closed]:=CSRPortSoftware.CSRPortSoftware.denied_inputs v u f Oper Fetch (proj1 Addr) Width Priv Bad.
 exact (on_event v u (or_intror Off) (or_intror Closed) Events).
Qed.
Lemma access f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y -> control x y -> selected y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y -> reads f x y -> matched f x y ->
 privilege_prior x y -> denied y=false -> prior x y f -> both (Some x) y.
Proof.
 move=> Fetch Addr [_ Normal] Selected Frame Read Match Priv Good Safe.
 have Root:=S.root v.
 have [Gates Inputs]:=prepare u x f Frame Read Match Priv Good Safe.
 have Clear:=Normal f Fetch (legal y f Selected (proj1 (proj2 Addr)) Good).
 exact (both_groups x y f Fetch Addr Clear Gates Inputs).
Qed.
End Snap.
Print Assumptions remote.
Print Assumptions fault.
Print Assumptions refuse.
Print Assumptions access.
End CSRPortSyncControl.
