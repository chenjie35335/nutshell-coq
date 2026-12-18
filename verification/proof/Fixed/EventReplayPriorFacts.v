From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutProof Require Import LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 RFPortRun RFPortObservation RFPortStorage RFPortJointWindow CSRPortPlainWalk CSRPortModeTime
 CSRPortEventTrace CSRPortEventPacket CSRPortEventPacked CSRPortEventQueueRead
 CSRPortEventRequests CSRPortData CSRPortOpcode CSRPortLog CSRPortLegalBits CSRPortThreeView
 EventPortCommit EventPortVector EventPortSources CSRPortFetchPage
 MemoryPayloadRetire EventReplayHeads EventReplayPacket EventReplayProgram EventReplayOpcodes
 EventReplayPriorTag.
Module EventReplayPriorFacts.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation signals:=CSRPortEventRequests.CSRPortEventRequests.signals.
Definition inst x past:=CSRPortThreeView.CSRPortThreeView.payload
 (C.fit (Fuint 64) (EventReplayPacket.inst x past)).
Definition breaks word:=EventReplayOpcodes.selected 53958%num word || EventReplayOpcodes.selected 59878%num word.
Lemma illegal m:b3 m=false ->b12 m=false ->b1 m=false ->
 (cause m==2)=b2 m.
Proof.
 move=> B P A. rewrite /cause B P A. case:(b2 m);first reflexivity.
 case:(b0 m);first reflexivity. case:(b11 m);first reflexivity.
 case:(b9 m);first reflexivity. case:(b8 m);first reflexivity.
 case:(b6 m);first reflexivity. case:(b4 m);first reflexivity.
 case:(b15 m);first reflexivity. case:(b13 m);first reflexivity.
 case:(b7 m);first reflexivity. by case:(b5 m).
Qed.
Lemma lower a b:cause a=cause b ->b3 b=false ->b12 b=false ->b1 b=false ->b2 a=b2 b.
Proof.
 move=> Eq B P A.
 have [Page Access]:=EventReplayHeads.page _ _ Eq B.
 have Break:b3 a=false.
 { have H:=f_equal (fun n:nat=>n==3) Eq.
   have Test m:(cause m==3)=b3 m.
   { have T:=f_equal (fun h:bool*bool*bool=>h.1.1) (EventReplayHeads.above m). exact T. }
   change ((cause a==3)=(cause b==3)) in H. by rewrite !Test B in H. }
 rewrite -(illegal a Break (Logic.eq_trans Page P) (Logic.eq_trans (Access P) A)).
 by rewrite Eq (illegal b B P A).
Qed.
Lemma decoded y word:EventReplayProgram.breakpoint y word=breaks word.
Proof.
 change ((if EventReplayOpcodes.selected 53958%num word then true else
   if EventReplayOpcodes.selected 59878%num word then true else false)=breaks word).
 rewrite /breaks. case:(EventReplayOpcodes.selected 53958%num word);first reflexivity. by case:(EventReplayOpcodes.selected 59878%num word).
Qed.
Lemma fetch {choices phase states state te} (snap:S.snapshot choices phase states state te) x d:
 let y:=C.current_values state in active y 11610%num=true ->
 value Flag15 d=false -> cause (signals x d)=cause (physical y) ->
 active y 75730%num=true.
Proof.
 move=> y Live Tag Eq.
 case N:(Store.acc 19145%num y==from_nat 32 19);last exact (negbT (CSRPortFetchPage.CSRPortFetchPage.fetch snap (negbTE Live) (elimF eqP N))).
 have B:b3 (physical y)=EventReplayProgram.breakpoint y (Store.acc 19145%num y):=EventReplayHeads.observed snap Live.
 rewrite (eqP N) EventReplayHeads.nop in B.
 have P:=proj1 (EventReplayHeads.page _ _ Eq B).
 change (value Flag15 d=active y 65828%num) in P.
 have F:active y 65828%num=(active y 11610%num && ~~active y 75730%num):=CSRPortFetchPage.CSRPortFetchPage.actual snap.
 rewrite -P Tag Live andTb in F. by case:(active y 75730%num) in F |- *.
Qed.
Section Trace.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma at_window start xs i j k rest older s0 s1 s2
 (v:edge_view choices (F.Cycle (size xs)) older i s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 j s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 k s2)
 q past:
 let x:=lane_store v in let y:=lane_store u in
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs (i::j::k::rest) -> ProtocolRun.execute choices start xs older ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] older i false=Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 j false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 k false=Some s2 ->
 RFObservation.logged choices start (rcons (rcons (rcons xs i) j) k) s2 (y::q::x::past) ->
 active y 11610%num=true ->
 cause (signals x (origin past))=cause (physical y) ->
 RFObservation.logged choices start xs older past /\
 Store.acc 8408%num x=EventReplayPacket.inst x past /\
 value Flag15 (origin past)=false /\ active y 75730%num=true /\
 (CSRPortEventRequests.CSRPortEventRequests.reaches_illegal y ->
  b2 (signals x (origin past))=b2 (physical y)) /\
 (breaks (inst x past)=false ->value Flag26 (origin past)=false).
Proof.
 move=> x y Init Cut Trace EX Mid WB Log Live Cause.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [previous [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Eq:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D.
 have Prior:past=previous:=f_equal (fun h:seq Store.t=>behead (behead (behead h))) Eq.
 subst previous.
 have [I _]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Tag:=EventReplayIPFWires.visible choices inputs result Run start xs i j k rest older s0 s1 s2 past
    v w u Init Cut Old EX Live.
 have Snap:=RFStorage.snapshot u.
 have Fetch:active y 75730%num=true:=fetch Snap _ _ Live Tag Cause.
 have Word:Store.acc 19145%num y=inst x past.
 { have Code:=MemoryPayloadRetire.actual v w u (negbTE Live).
   rewrite /MemoryPayloadRetire.instruction I in Code.
   change (Store.acc 19145%num y=(if is_zero (Store.acc 75730%num y) then from_nat 32 19 else inst x past)) in Code.
   by rewrite (negbTE Fetch) in Code. }
 have Break:b3 (physical y)=breaks (inst x past).
 { rewrite -Word -(decoded y _). exact (EventReplayHeads.observed Snap Live). }
 refine (conj Old (conj I (conj Tag (conj Fetch (conj _ _))))).
 - move=> [Br P]. exact (lower _ _ Cause Br P Logic.eq_refl).
 move=> T. have NoBreak:=Logic.eq_trans Break T.
 have Off:active y 65828%num=false.
 { have H:active y 65828%num=(active y 11610%num && ~~active y 75730%num):=
     CSRPortFetchPage.CSRPortFetchPage.actual Snap. by rewrite H Live Fetch. }
 exact (proj2 (EventReplayHeads.page _ _ Cause NoBreak) Off).
Qed.
End Trace.
Print Assumptions at_window.
End EventReplayPriorFacts.
