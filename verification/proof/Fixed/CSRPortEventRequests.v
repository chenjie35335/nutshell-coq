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
Module CSRPortEventRequests.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace EventPortVector.EventPortVector EventPortSources.EventPortSources
 CSRPortSystemActive.CSRPortSystemActive.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition line x n:=~~is_zero (C.fit (Fuint 1) (Store.acc n x)).
Definition illegal x:=CSRPortIllegal.CSRPortIllegal.flag x
 (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request x)).
Definition signals x d:=Mask false (value Flag26 d) (illegal x || value Flag25 d) (breakpoint x)
 (line x 80463%num) false (line x 80462%num) false
 (ecall x 1 0) (ecall x 1 1) false (ecall x 2 3)
 (value Flag15 d) (line x 4302%num) false (line x 4300%num).
Lemma expanded {choices phase states sample final} (v:edge_view choices phase states sample final):
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 forall d,ex (lane_store v) d=signals (lane_store v) d.
Proof.
 move=> Eval d.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have Word:=proj1 (proj1 Good).
 rewrite /ex /signals /illegal /lane_store (CSRPortIllegal.CSRPortIllegal.actual Snap)
  (a78526 Snap) (a78517 Snap) (a78518 Snap) (a78516 Snap) Word.
 by rewrite /active /line (path_value Snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.load)
  (path_value Snap _ _ _ _ CSRPortIdleControl.CSRPortIdleControl.store)
  (path_value Snap _ _ _ _ CSRPortIdleWiring.CSRPortIdleWiring.w76022)
  (path_value Snap _ _ _ _ CSRPortIdleWiring.CSRPortIdleWiring.w76025).
Qed.
(* No claim of equality between unused low-priority request bits. If the
   current instruction takes an illegal-instruction or fetch exception,
   the two encoders skip all three ECALL request bits. *)
Definition high_quiet y := (active y 65837%num || active y 65828%num)=false.
Lemma member_raises bs : List.In true bs -> foldr orb false bs=true.
Proof.
 induction bs as [|a rest IH];first by [].
 move=> [E|In];first by rewrite E.
 by rewrite /= (IH In) orbT.
Qed.
(* The two highest synchronous bits already determine both observable
   quantities. Keep the raw page and access flags, IRQ and memory paths
   explicit: this lemma concerns the encoder, not a TVAL write enable. *)
Definition reaches_illegal y :=
 active y 65822%num=false /\ active y 65828%num=false.
Lemma first_two (l r:EventPortVector.EventPortVector.mask) :
 b3 l=b3 r -> b12 l=b12 r -> (b3 r || b12 r)=true ->
 raised l=raised r /\ cause l=cause r.
Proof.
 move=> Break Page Win.
 have Live (m:EventPortVector.EventPortVector.mask) :
   (b3 m || b12 m)=true -> raised m=true.
 { move/orP=>[B|P];unfold raised;apply member_raises;cbn [vector].
   - do 3 right;left;exact B.
   do 12 right;left;exact P. }
 have Left:(b3 l || b12 l)=true by rewrite Break Page;exact Win.
 split;first by rewrite (Live l Left) (Live r Win).
 rewrite /cause Break Page.
 move/orP:Win=>[B|P];[by rewrite B|by rewrite P].
Qed.
Lemma dominates (a b c d e f g h i j k l m:bool) :
 (a || b)=true ->
 let left:=Mask false false a c d false e false f g false h b i false j in
 let right:=Mask false false a c d false e false k l false m b i false j in
 raised left=raised right /\ cause left=cause right.
Proof.
 move=> High left right.
 have Present (p q r:bool):raised (Mask false false a c d false e false p q false r b i false j)=true.
 { unfold raised. apply member_raises. move/orP:High=>[A|B].
   - rewrite A. do 2 right;by left.
   rewrite B. do 12 right;by left. }
 split;first by rewrite /left /right !Present.
 unfold left,right,cause. by destruct c,b,a;try discriminate.
Qed.
Definition checked x y d :=
 (active y 11610%num=true ->
    active y 70270%num=false /\ value Flag26 d=false /\
    (reaches_illegal y -> (illegal x || value Flag25 d)=active y 65837%num) /\ breakpoint x=active y 65822%num /\
    line x 80463%num=active y 70649%num /\ line x 80462%num=active y 70629%num /\
    (high_quiet y -> ecall x 1 0=active y 70621%num) /\ (high_quiet y -> ecall x 1 1=active y 70614%num) /\
    (high_quiet y -> ecall x 2 3=active y 70608%num) /\ value Flag15 d=active y 65828%num /\
    line x 4302%num=active y 72336%num /\ line x 4300%num=active y 70675%num) /\
 (active x 75994%num=true -> silent d /\
    (active y 11610%num=false -> raised (signals x d)=false)).
Lemma priority x y d :
 checked x y d -> active y 11610%num=true ->
 raised (signals x d)=raised (physical y) /\ cause (signals x d)=cause (physical y).
Proof.
 move=> [Flags _] Live.
 have [Z [Acc [I [Br [Ld [St [U [Sup [M [Page [LP SP]]]]]]]]]]]:=Flags Live.
 case Top:(active y 65822%num || active y 65828%num).
 - exact (first_two (signals x d) (physical y) Br Page Top).
 have Eq:=I (proj1 (Bool.orb_false_iff _ _) Top).
 rewrite /signals Acc Eq Br Ld St Page LP SP.
 case H:(active y 65837%num || active y 65828%num).
 - unfold active in Z,H |- *. rewrite /physical Z. exact (dominates _ _ _ _ _ _ _ _ _ _ _ _ _ H).
 rewrite (U H) (Sup H) (M H). unfold active in Z |- *. by rewrite /physical Z;split.
Qed.
Print Assumptions first_two.
Print Assumptions priority.
Definition conditions choices start path (_ _:C.circuit_state) final x y :=
 forall w past, RFObservation.logged choices start path final (y::w::x::past) -> checked x y (origin past).
Definition aligned (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y.
Theorem derive choices inputs:
 windows choices inputs (conditions choices) -> windows choices inputs aligned.
Proof.
 move=> Raw start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Run EX Mid WB.
 have Need:=Raw _ _ _ _ _ _ _ _ _ _ v w u Init Split Run EX Mid WB.
 unfold ProtocolRun.initial_run in Init.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Run.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [Flags Async]:=Need (lane_store w) past D.
 have Sync:=@synchronous _ _ _ _ _ _ Init Log _ _ _ v.
 rewrite (expanded v EX) in Sync.
 split.
 - move=> Live.
   exists (signals (lane_store v) (origin past)). split;first exact Sync.
   exact (priority _ _ _ (conj Flags Async) Live).
 move=> On. have [Quiet Off]:=Async On.
 have Q:=@asynchronous _ _ _ _ _ _ Init Log _ _ _ v Quiet.
 split;first by rewrite /CSRPortTrapPulse.CSRPortTrapPulse.irq Q.
 by rewrite /CSRPortTrapPulse.CSRPortTrapPulse.sync Sync.
Qed.
Print Assumptions derive.
End CSRPortEventRequests.
