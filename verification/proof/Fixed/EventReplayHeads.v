From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import EventReplayFlags EventReplaySelectors EventReplayOpcodes
 CSRPortFetchPage ForwardNodes.
From NutFixed Require Import EventReplayProgram RFPortJointSignature RFPortJointSignatureMask CSRPortOpcode.
From NutProof Require DecoderMaskDisjoint.
Module EventReplayHeads.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortSources.EventPortSources
 RFJointSignature RFJointSignatureMask CSRPortOpcode.CSRPortOpcode.
Local Notation opcode:=CSRPortDecode.CSRPortDecode.opcode.
Local Notation active:=CSRPortData.CSRPortData.active.
Local Notation csrMask:=(from_nat 32 28799).
Definition apart f g k:=(gate k!=g) ||
 ((size (padded (pattern_bits k))==32) &&
 (andB (literal32 f) (padded (pattern_bits k))!=andB (padded (RFJointSignature.literal k)) csrMask)).
Lemma certified f:all (apart f 59878%num) EventReplayOpcodes.data /\
 all (apart f 53958%num) EventReplayOpcodes.data.
Proof. destruct f;vm_compute;split;reflexivity. Qed.
Lemma excludes f word g:
 all (apart f g) EventReplayOpcodes.data -> opcode word=literal32 f ->
 EventReplayOpcodes.selected g word=false.
Proof.
 move=> All Eq.
 have Code:literal32 f==low 32 (andB word csrMask).
 { change (C.fit (Fuint 32) (andB (zext 0 word) csrMask)=literal32 f) in Eq.
   rewrite zext0 fit_uint_low in Eq. exact (introT eqP (Logic.eq_sym Eq)). }
 rewrite /EventReplayOpcodes.selected.
 move:All. generalize EventReplayOpcodes.data.
 elim=>[|k tl IH] //= /andP[H Rest]. rewrite (IH Rest) orbF.
 case E:(gate k==g);last reflexivity.
 rewrite /apart E in H.
 change (is_true ((size (padded (pattern_bits k))==32) && (andB (literal32 f) (padded (pattern_bits k))!=andB (padded (RFJointSignature.literal k)) csrMask))) in H.
 have /andP[/eqP W N]:=H.
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 word _ _ _ _
   (size_from_nat 32 28799) W N Code.
 rewrite /EventReplayOpcodes.measure /RFJointSignatureMask.pattern (negbTE No). reflexivity.
Qed.
Lemma nop s:EventReplayProgram.breakpoint s (from_nat 32 19)=false.
Proof. vm_compute;reflexivity. Qed.
Lemma csr s f word:opcode word=literal32 f -> EventReplayProgram.breakpoint s word=false.
Proof.
 move=> Eq. have [A B]:=certified f.
 change ((if EventReplayOpcodes.selected 53958%num word then true else
     if EventReplayOpcodes.selected 59878%num word then true else false)=false).
 by rewrite (excludes _ _ _ A Eq) (excludes _ _ _ B Eq).
Qed.
Definition leading (n:nat):=(n==3,n==12,n==1).
Definition trio (a b c:bool):=(a,~~a && b,~~a && ~~b && c).
Lemma above m:leading (cause m)=trio (b3 m) (b12 m) (b1 m).
Proof.
 rewrite /cause /trio. case:(b3 m);first reflexivity.
 case:(b12 m);first reflexivity. case:(b1 m);first reflexivity.
 case:(b2 m);first reflexivity. case:(b0 m);first reflexivity.
 case:(b11 m);first reflexivity. case:(b9 m);first reflexivity.
 case:(b8 m);first reflexivity. case:(b6 m);first reflexivity.
 case:(b4 m);first reflexivity. case:(b15 m);first reflexivity.
 case:(b13 m);first reflexivity. case:(b7 m);first reflexivity.
 by case:(b5 m).
Qed.
Lemma firsts a b c d e:trio a b c=trio false d e ->b=d /\ (d=false -> c=e).
Proof. destruct a,b,c,d,e;cbv;intros;try discriminate;split;intros;congruence. Qed.
Lemma page x y:cause x=cause y -> b3 y=false ->
 b12 x=b12 y /\ (b12 y=false -> b1 x=b1 y).
Proof.
 move=> E Quiet. have A:=f_equal leading E. rewrite !above Quiet in A. exact (firsts _ _ _ _ _ A).
Qed.
Lemma clear m:raised m=false ->b1 m=false /\ b2 m=false /\ b12 m=false.
Proof.
 move=> H. have Off:forall n,List.In n (vector m) -> n=false.
 { move=> [|] I;last reflexivity.
   have X:=CSRPortEventRequests.CSRPortEventRequests.member_raises _ I.
   rewrite /raised X in H. discriminate H. }
 split;first by apply Off;right;left.
 split;apply Off;[do 2 right;by left|do 12 right;by left].
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma observed:active s 11610%num=true ->
 b3 (physical s)=EventReplayProgram.breakpoint s (Store.acc 19145%num s).
Proof. move=> Live. rewrite (EventReplayProgram.actual snap (negbTE Live)). reflexivity. Qed.
End Snapshot.
Print Assumptions observed.
Print Assumptions csr.
Print Assumptions page.
Print Assumptions clear.
End EventReplayHeads.
