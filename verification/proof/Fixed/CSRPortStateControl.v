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
From NutFixed Require Import CSRPortSoftware CSRPortStateBranches CSRPortStatusPolicy
 CSRPortRequestsState FixedCSRGuards CSRPortLegalBits CSRPortIRQPolicy.
From NutFixed Require Import CSRPortStatePair CSRPortStateFault CSRPortTvalPrior CSRPortTvalCombined
 CSRPortTvalEvent CSRPortStatusEvent CSRPortSyncEvents CSRPortPlainOther.
From NutFixed Require Import CSRPortValueIntent CSRPortActiveState.
Module CSRPortStateControl.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches CSRPortStatePair.CSRPortStatePair.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition control x y :=
 (active y 11610%num=false -> active x 76042%num=false -> active x 77895%num=false /\
   Status.clear x /\ (Value.clear x \/ CSRPortValueInstructions.replayed x)) /\
 (active y 11610%num=true ->
  (CSRPortPlainOther.CSRPortPlainOther.unrelated y -> CSRPortTvalPrior.CSRPortTvalPrior.aligned y) /\
  (active y 19315%num=true -> CSRPortStatusEvent.CSRPortStatusEvent.trap x y /\ CSRPortTvalCombined.CSRPortTvalCombined.source x y) /\
  (active y 19315%num=false -> active x 76042%num=false /\ active x 77895%num=false /\
   Value.clear x /\ (CSRPortPlainOther.CSRPortPlainOther.unrelated y -> CSRPortStatusEvent.CSRPortStatusEvent.back x y) /\ (forall f,fetched f y -> Status.clear x))) /\
 (forall f,fetched f y -> selected y -> denied y=false -> active y 19315%num=false).
Section Snap.
Context {choices phase states st te} (u:S.snapshot choices phase states st te).
Local Notation y:=(C.current_values st).
Lemma exceptional x :
 CSRPortStatusEvent.CSRPortStatusEvent.trap x y -> CSRPortTvalCombined.CSRPortTvalCombined.source x y -> CSRPortTvalEvent.CSRPortTvalEvent.suppressed x ->
 CSRPortTvalCombined.CSRPortTvalCombined.no_software y -> both (Some x) y.
Proof.
 move=> Trap Source Quiet No. split;first exact (CSRPortStatusEvent.CSRPortStatusEvent.exception_commit x y Trap).
 have [R [T [L [F _]]]]:=Trap.
 exact (CSRPortTvalCombined.CSRPortTvalCombined.trap u x R T L F Quiet No Source).
Qed.
Lemma unrelated x :
 CSRPortPlainOther.CSRPortPlainOther.unrelated y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) -> control x y -> both (Some x) y.
Proof.
 move=> Other Idle [Off [On _]].
 case Live:(active y 11610%num).
 - have [Align [Exc Good]]:=On Live.
   have Block:CSRPortInvalidForms.CSRPortInvalidForms.disabled y.
   { case:(CSRPortSyncEvents.CSRPortSyncEvents.unrelated y Other)=>[N|N];last exact N.
     by rewrite Live in N. }
   have Skip:=CSRPortTvalCombined.CSRPortTvalCombined.rejected y Block (Align Other).
   case Fault:(active y 19315%num).
   + have [Trap Source]:=Exc Fault. refine (exceptional x Trap Source _ Skip).
     case:Idle=>[Reset|Disabled];last exact (CSRPortTvalCombined.CSRPortTvalCombined.inactive x Disabled).
     by rewrite (proj1 Trap) in Reset.
   have [Reset [NoTrap [Clear [Back _]]]]:=Good Fault.
   case:Idle=>[R|D];first by rewrite Reset in R.
   exact (conj (CSRPortStatusEvent.CSRPortStatusEvent.retire x y Reset NoTrap Live Fault D Block (Back Other))
     (CSRPortTvalCombined.CSRPortTvalCombined.hold x y Live Fault NoTrap Clear (CSRPortTvalCombined.CSRPortTvalCombined.inactive x D) Skip)).
 - split.
   + apply (CSRPortStatusEvent.CSRPortStatusEvent.uncommitted x y Live Idle). move=> Reset.
     have [No [Ret _]]:=Off Live Reset. exact (conj No Ret).
   + case Warm:(active x 76042%num).
     * apply (CSRPortTvalCombined.CSRPortTvalCombined.uncommitted x y Live Idle).
       by rewrite Warm.
     have [No [_ [Cl|[Sup Mach]]]]:=Off Live Warm.
     * apply (CSRPortTvalCombined.CSRPortTvalCombined.uncommitted x y Live Idle).
       exact (fun _=>conj No Cl).
     have RS:CSRPortValueInstructions.stval_reference y=None.
     { change (ActiveValue.stval_enabled y (active y 11610%num)=None). by rewrite Live. }
     have RM:CSRPortValueInstructions.mtval_reference y=None.
     { change (ActiveValue.mtval_enabled y (active y 11610%num)=None). by rewrite Live. }
     rewrite /RequestsValue.issue RS RM.
     exact (conj (CSRPortValueInstructions.replay_preserves _ _ _ Sup)
                 (CSRPortValueInstructions.replay_preserves _ _ _ Mach)).
Qed.
Lemma fault x f :
 fetched f y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) -> control x y ->
 (selected y -> denied y=false -> requests_write f y=true -> False) -> both (Some x) y.
Proof.
 move=> Fetch Idle [_ [On _]] Limit. have Live:=proj1 Fetch.
 have [_ [Exc Good]]:=On Live.
 have Cut:=CSRPortStateFault.CSRPortStateFault.cutoff u f Limit. have Skip:=CSRPortStateFault.CSRPortStateFault.omit u f Fetch Cut.
 case Fault:(active y 19315%num).
 - have [Trap Source]:=Exc Fault. refine (exceptional x Trap Source _ Skip).
   case:Idle=>[Reset|Disabled];last exact (CSRPortTvalCombined.CSRPortTvalCombined.inactive x Disabled).
   by rewrite (proj1 Trap) in Reset.
 have [Reset [NoTrap [Clear [_ Ret]]]]:=Good Fault.
 case:Idle=>[R|D];first by rewrite Reset in R.
 exact (conj (CSRPortStateFault.CSRPortStateFault.quiet u x f Fetch Cut (conj Reset (conj NoTrap (conj Live Fault))) (Ret f Fetch) D)
    (CSRPortTvalCombined.CSRPortTvalCombined.hold x y Live Fault NoTrap Clear (CSRPortTvalCombined.CSRPortTvalCombined.inactive x D) Skip)).
Qed.
Lemma remote x f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 control x y -> ~selected y -> both (Some x) y.
Proof.
 move=> Fetch Addr [_ [On _]] Other. have Live:=proj1 Fetch.
 have [_ [Exc Good]]:=On Live.
 case Fault:(active y 19315%num).
 - have [Trap Source]:=Exc Fault.
   exact (exceptional x Trap Source (CSRPortStateFault.CSRPortStateFault.suppress x y Addr Other) (CSRPortStateFault.CSRPortStateFault.omit u f Fetch (CSRPortStateFault.CSRPortStateFault.miss y f Other))).
 have [Reset [NoTrap [Clear [_ Ret]]]]:=Good Fault.
 apply (step u x f Fetch Addr (conj Reset (conj NoTrap (conj Live Fault))) (conj (Ret f Fetch) Clear)).
 move=> Inside. exact (False_rect _ (Other Inside)).
Qed.
Lemma access x f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y -> control x y -> selected y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y -> reads f x y -> matched f x y ->
 privilege_prior x y -> denied y=false -> safety x y f -> both (Some x) y.
Proof.
 move=> Fetch Addr [_ [On Safe]] Selected Frame Read Match Priv Good Prior.
 have Live:=proj1 Fetch. have Fault:=Safe f Fetch Selected Good.
 have [_ [_ Ok]]:=On Live. have [Reset [NoTrap [Clear [_ Ret]]]]:=Ok Fault.
 apply (step u x f Fetch Addr (conj Reset (conj NoTrap (conj Live Fault))) (conj (Ret f Fetch) Clear)).
 move=> _. exact (conj Frame (conj Read (conj Match (conj Priv (conj Good Prior))))).
Qed.
End Snap.
Lemma refuse {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 CSRPortALU.CSRPortALU.operands x -> fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y -> privilege_prior x y -> denied y=true ->
 control x y -> both (Some x) y.
Proof.
 move=> x y Oper Fetch Addr [_ [_ [_ [_ [Width _]]]]] Priv Bad Ctrl.
 have [Off _]:=CSRPortSoftware.CSRPortSoftware.denied_inputs v u f Oper Fetch (proj1 Addr) Width Priv Bad.
 apply (fault u x f Fetch (or_intror Off) Ctrl). by rewrite Bad.
Qed.
Print Assumptions access.
Print Assumptions refuse.
Print Assumptions unrelated.
Print Assumptions remote.
End CSRPortStateControl.
