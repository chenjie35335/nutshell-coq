From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortWindow CSRPortValueIntent CSRPortValuePolicy CSRPortValueRoute CSRPortDeniedValue
 CSRPortActiveState CSRPortRequestsState CSRPortTvalEvent CSRPortTvalDecode CSRPortTvalPrior
 EventPortVector EventPortReferenceVector EventPortSources CSRPortSyncTrap CSRPortInvalidForms
 CSRPortStateBranches CSRPortActivity.
Module CSRPortTvalCombined.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueInstructions CSRPortWindow.CSRPortWindow CSRPortValuePolicy
 CSRPortValueRoute.CSRPortValueRoute CSRPortDeniedValue.CSRPortDeniedValue
 CSRPortTvalEvent.CSRPortTvalEvent EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition no_software y :=
 stval_reference y=stval_rest y None /\ mtval_reference y=mtval_rest y None.
Lemma rejected y : CSRPortInvalidForms.CSRPortInvalidForms.disabled y ->
 CSRPortTvalPrior.CSRPortTvalPrior.aligned y -> no_software y.
Proof.
 move=> Block Aligned. split;first exact (stval y Block).
 by rewrite (mtval y Block) (CSRPortTvalPrior.CSRPortTvalPrior.omit y Aligned).
Qed.
Lemma inactive x :
 is_zero (Store.acc 79019%num x)=true -> suppressed x.
Proof.
 move=> Off. unfold suppressed,CSRPortIRQRoute.CSRPortIRQRoute.strobe.
 by rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Off).
Qed.
Lemma empty x y :
 stval_issue x=None -> mtval_issue x=None ->
 stval_reference y=None -> mtval_reference y=None -> RequestsValue.issue (Some x) y.
Proof.
 move=> DS DM RS RM. unfold RequestsValue.issue. rewrite RS RM.
 split;left;[exact DS|exact DM].
Qed.
Lemma hold x y :
 active y 11610%num=true -> active y 19315%num=false ->
 active x 77895%num=false -> CSRPortStateBranches.CSRPortStateBranches.Value.clear x ->
 suppressed x -> no_software y -> RequestsValue.issue (Some x) y.
Proof.
 move=> Live NoFault NoTrap [Page Mis] Quiet [RS RM].
 have [DS DM]:=quieter x Quiet.
 apply empty.
 - rewrite DS /stval_arbitration /choose NoTrap Page. by case:(reset x).
 - rewrite DM /mtval_arbitration /choose NoTrap Mis Page. by case:(reset x).
 - by rewrite RS /stval_rest /branch Live NoFault.
 - by rewrite RM /mtval_rest /branch Live NoFault.
Qed.
Lemma uncommitted x y :
 active y 11610%num=false ->
 (active x 76042%num=true \/ is_zero (Store.acc 79019%num x)=true) ->
 (active x 76042%num=false -> active x 77895%num=false /\ CSRPortStateBranches.CSRPortStateBranches.Value.clear x) ->
 RequestsValue.issue (Some x) y.
Proof.
 move=> Off Idle Clear.
 have RS:stval_reference y=None.
 { change (ActiveValue.stval_enabled y (active y 11610%num)=None). by rewrite Off. }
 have RM:mtval_reference y=None.
 { change (ActiveValue.mtval_enabled y (active y 11610%num)=None). by rewrite Off. }
 refine (empty x y _ _ RS RM).
 - unfold stval_issue,reset. case R:(active x 76042%num);first reflexivity.
   have [Trap [Page Mis]]:=Clear R. case:Idle=>[Z|V];first by rewrite R in Z.
   by rewrite /choose Trap Page !(CSRPortActivity.CSRPortActivity.disabled _ _ V).
 - unfold mtval_issue,reset. case R:(active x 76042%num);first reflexivity.
   have [Trap [Page Mis]]:=Clear R. case:Idle=>[Z|V];first by rewrite R in Z.
   by rewrite /choose Trap Mis Page !(CSRPortActivity.CSRPortActivity.disabled _ _ V).
Qed.
Definition source x y :=
 CSRPortSyncTrap.CSRPortSyncTrap.destination x y /\ agreement x y (cause (physical y)).
Theorem trap {choices phase states st te} (snap:S.snapshot choices phase states st te) x :
 let y:=C.current_values st in
 active x 76042%num=false -> active x 77895%num=true ->
 active y 11610%num=true -> active y 19315%num=true ->
 suppressed x -> no_software y -> source x y ->
 RequestsValue.issue (Some x) y.
Proof.
 move=> y Reset Trap Live Faulted Quiet [RS RM] [Dest Agree].
 have [S0 M]:=CSRPortTvalDecode.CSRPortTvalDecode.values snap (physical y) x
   (actual_flags snap) Logic.eq_refl Live Faulted Dest.
 have [DS DM]:=quieter x Quiet.
 have [ST MT]:=CSRPortTvalEvent.CSRPortTvalEvent.resolve x y _ Reset Trap Agree.
 unfold RequestsValue.issue. rewrite RS RM. split;left.
 - exact (Logic.eq_trans DS (Logic.eq_trans ST (Logic.eq_sym (S0 None)))).
 - exact (Logic.eq_trans DM (Logic.eq_trans MT (Logic.eq_sym (M None)))).
Qed.
Print Assumptions trap.
Print Assumptions hold.
Print Assumptions uncommitted.
End CSRPortTvalCombined.
