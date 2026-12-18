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
From NutFixed Require Import CSRPortALU CSRPortOpcode CSRPortWritePolicy CSRPortLegalBits CSRPortIRQRoute CSRPortIRQPolicy
 CSRPortStatusRoute CSRPortValueRoute CSRPortBaseCommands CSRPortStatus CSRPortStatusIntent
 CSRPortDeniedStatus CSRPortStatusPolicy CSRPortValue CSRPortValuePolicy CSRPortValueIntent
 CSRPortDeniedValue CSRPortRequestsState CSRPortWindow.
From NutFixed Require Import CSRPortStateBranches CSRPortStatePair CSRPortTvalEvent CSRPortActivity FixedCSRGuards.
Module CSRPortStateFault.
Import CSRPortWindow.CSRPortWindow CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches CSRPortStatePair.CSRPortStatePair.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition excluded y f := forall n, List.In n addresses -> WP.hit y n = true -> WP.permit f y=false.
Lemma cutoff {choices phase states st te} (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 (selected y -> denied y=false -> requests_write f y=true -> False) -> excluded y f.
Proof.
 move=> y Limit n Member Hit.
 have Addr:=selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) Hit.
 have Write:=proj1 (supported _ Member).
 have P:WP.permit f y=(~~denied y && requests_write f y):=CSRPortPermission.CSRPortPermission.access snap f n Write Addr.
 rewrite P. case Bad:(denied y);first reflexivity.
 case Request:(requests_write f y);last reflexivity.
 exfalso. refine (Limit _ Bad Request). exists n. exact (conj Member Hit).
Qed.
Lemma miss y f : ~selected y -> excluded y f.
Proof. move=> Out n In Hit. exfalso. apply Out. exists n. exact (conj In Hit). Qed.
Lemma suppress x y : CSRPortSelectors.CSRPortSelectors.aligned x y ->
 ~selected y -> CSRPortTvalEvent.CSRPortTvalEvent.suppressed x.
Proof.
 move=> [Same [Len Width]] Out.
 have Abs n (In:List.In n addresses):WP.hit y n=false.
 { case Hit:(WP.hit y n);last reflexivity. exfalso. apply Out. exists n. exact (conj In Hit). }
 split.
 - rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select x y 9 323 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
   by rewrite (Abs 323 ltac:(do 2 right;by left)) ?andbF.
 - rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select x y 10 835 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
   by rewrite (Abs 835 ltac:(do 3 right;by left)) ?andbF.
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation y:=(C.current_values st).
Lemma blank f : excluded y f -> WP.permit f y=true -> forall n,List.In n addresses -> WP.hit y n=false.
Proof.
 move=> Skip Permit n In. case Hit:(WP.hit y n);last reflexivity.
 by rewrite (Skip _ In Hit) in Permit.
Qed.
Import CSRPortStatusInstructions CSRPortDeniedStatus.CSRPortDeniedStatus
 CSRPortStatusPolicy.CSRPortStatusPolicy CSRPortStatusRelaxed CSRPortStatusRoute.CSRPortStatusRoute.
Lemma quiet x f :
 fetched f y -> excluded y f -> regular x y -> Status.clear x ->
 is_zero (Store.acc 79019%num x)=true -> RequestsStatus.issue (Some x) y.
Proof.
 move=> [_ Code] Skip [Reset [Trap [Live NoFault]]] [U [S0 M]] Off.
 have [NoRet _]:=CSRPortBaseCommands.CSRPortBaseCommands.harmless snap f Code.
 have R:=status_ref y f Code. change (returns y=None) in NoRet.
 unfold status_rest,branch in R. rewrite Live NoFault NoRet in R.
 have Ref:status_reference y=None.
 { rewrite R /slot. case Permit:(WP.permit f y);last reflexivity.
   have Abs:=blank f Skip Permit.
   by rewrite (Abs 256 ltac:(by left)) (Abs 768 ltac:(right;by left)). }
 unfold RequestsStatus.issue. rewrite Ref. left. split;last exact Logic.I.
 change (status_issue x=None). unfold status_issue,CSRPortWindow.CSRPortWindow.reset,choose.
 by rewrite Reset Trap U S0 M !(CSRPortActivity.CSRPortActivity.disabled _ _ Off).
Qed.
Import CSRPortValueInstructions CSRPortValuePolicy CSRPortValueRoute.CSRPortValueRoute
 CSRPortDeniedValue.CSRPortDeniedValue.
Lemma omit f : fetched f y -> excluded y f ->
 stval_reference y=stval_rest y None /\ mtval_reference y=mtval_rest y None.
Proof.
 move=> [_ Code] Skip.
 have [_ NoBranch]:=CSRPortBaseCommands.CSRPortBaseCommands.harmless snap f Code.
 change (source_41194 y=None) in NoBranch.
 rewrite (stval_ref y f Code) (mtval_ref y f Code) NoBranch /slot.
 case Permit:(WP.permit f y);last by split.
 have Abs:=blank f Skip Permit.
 by rewrite (Abs 323 ltac:(do 2 right;by left)) (Abs 835 ltac:(do 3 right;by left)).
Qed.
End Snap.
Print Assumptions omit.
Print Assumptions quiet.
Print Assumptions suppress.
End CSRPortStateFault.
