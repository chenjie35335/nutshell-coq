From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
Module RFJointIRQOperands.
Import RFJointIRQRules.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions RFJointIRQLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
(* Only the latest operand on the specific bit matters.  An S access
   leaves machine-only bits untouched.  A reset supplies a false bit and
   terminates the search, whereas a cycle without a write is skipped. *)
Definition operand i (c:command) :=
 match c with
 | Access Supervisor op=>supervisor_rule i (data op)
 | Access _ op=>Some (nth false (data op) i)
 end.
Definition source i a := option_bind a (fun q=>
 match q with None=>Some false | Some c=>operand i c end).
Lemma normalized b i c:i<64 -> common b i -> member b (Some c) ->
 local_bit i c=operand i c /\ checked_bit i c=operand i c.
Proof.
 move=> N Good Class.
 rewrite (common_command _ _ _ N Good Class).
 have [Lo Rule]:=proj2 (proj2 (partitions i N)) b Good.
 have Machine:machine_write i.
 { clear Class. case:b Good Rule=> G E.
   - move:G. rewrite /common !in_cons in_nil orbF.
     by move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/eqP->]]].
   exact (Logic.eq_sym E). }
 move:Class=> [Bad|[op [E|E]]];first discriminate.
 - injection E as Eq. subst c. by rewrite (proj1 (proj2 (table _ op N))).
 injection E as Eq. subst c.
 rewrite (proj2 (proj2 (proj2 (table _ op N)) b)) /machine_rule Machine.
 by destruct b.
Qed.
Lemma locally b i x:i<64 -> common b i ->
 dport b i x=source i (left_action b x).
Proof.
 move=> N Good. rewrite decode_d /source /left_action.
 have Class:=issuer b x.
 case:(reset x);first reflexivity.
 move:Class. case E:(issued b x)=>[c|] Class;last reflexivity.
 exact (proj1 (normalized _ _ _ N Good Class)).
Qed.
Lemma remotely b i y:i<64 -> common b i ->
 rport b i y=source i (right_action b y).
Proof.
 move=> N Good. rewrite decode_r /source /right_action.
 have Class:=reporter b y.2.
 case:(y.1 && _);first reflexivity.
 move:Class. case E:(reported b y.2)=>[c|] Class;last reflexivity.
 exact (proj2 (normalized _ _ _ N Good Class)).
Qed.
Definition latest b i xs ys:=
 first (fun x=>source i (left_action b x)) xs=
 first (fun y=>source i (right_action b y)) ys.
Lemma respect {X:Type} (f g:X->option bool) xs:
 (forall z,f z=g z) -> first f xs=first g xs.
Proof.
 move=> Eq. elim:xs=> [|x xs IH];first reflexivity.
 by rewrite !apply_first Eq IH.
Qed.
Theorem original b i xs ys:i<64 -> common b i ->
 (required b i xs ys <-> latest b i xs ys).
Proof.
 move=> N Good. refine (iff_trans (iff_sym (RFJointIRQRules.simplify _ _ _ _ N)) _).
 refine (iff_trans (iff_sym (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)) _).
 change (first (dport b i) xs=first (rport b i) ys <-> latest b i xs ys).
 rewrite (respect _ _ xs (fun x=>locally b i x N Good))
         (respect _ _ ys (fun y=>remotely b i y N Good)).
 reflexivity.
Qed.
Local Notation low_bit:=CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Definition bit i a:=nth false a i.
Definition result_bit i op :=
 match op with
 | Inactive=>false
 | Replace x=>bit i x
 | SetBits prior_word x=>bit i prior_word || bit i x
 | ClearBits prior_word x=>bit i prior_word && ((i<size x) && ~~bit i x)
 end.
Lemma normal i a:i<64 -> bit i (norm a)=bit i a.
Proof. move=> N. by rewrite /bit /norm ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_bit _ _ _ N). Qed.
Lemma either i a b:i<64 -> bit i (union a b)=(bit i a || bit i b).
Proof. move=> N. rewrite /union (normal _ _ N). exact (RFJointScoreBits.nth_or _ _ _). Qed.
Lemma operation_bit i op:i<64 -> bit i (evaluate op)=result_bit i op.
Proof.
 move=> N. case:op=> [|x|a x|a x].
 - exact (reset_zero i).
 - exact (normal i x N).
 - rewrite /evaluate (normal _ _ N). exact (either i a x N).
 rewrite /evaluate (normal _ _ N).
 change (bit i (inter a (invert x))=bit i a && ((i<size x) && ~~bit i x)).
 rewrite /inter (normal _ _ N) /bit RFJointScoreBits.nth_and /invert.
 have H:=normal i (invB x) N. rewrite /bit in H. rewrite H.
 case L:(i<size x);first by rewrite (RFJointScoreBits.nth_inverse x i L).
 have Zero:nth false (invB x) i=false.
 { apply nth_default. by rewrite /invB size_map leqNgt L. }
 by rewrite Zero.
Qed.
Definition requested i r:=
 match r with Slots a b c d e f=>
 result_bit i a || result_bit i b || result_bit i c ||
 result_bit i d || result_bit i e || result_bit i f end.
Lemma request_bit i r:i<64 -> bit i (data r)=requested i r.
Proof.
 move=> N. case:r=>a b c d e f.
 rewrite /data /requested (normal _ _ N) !(either _ _ _ N).
 by rewrite !(operation_bit _ _ N).
Qed.
Lemma unchanged i old src:i<size src -> bit i src=false ->
 result_bit i (SetBits old src)=bit i old /\
 result_bit i (ClearBits old src)=bit i old.
Proof. move=> L Z. rewrite /result_bit L Z. by case:(bit i old). Qed.
Lemma forced i old src:bit i src=true ->
 result_bit i (SetBits old src)=true /\
 result_bit i (ClearBits old src)=false.
Proof. move=> H. rewrite /result_bit H. by case:(bit i old);case:(i<size src). Qed.
Lemma high_imm i x:size x= 5 -> 5<=i -> i<64 -> bit i (expand x)=false.
Proof.
 move=> Width Above N.
 change (bit i (norm (x++zeros 59))=false).
 rewrite (normal _ _ N) /bit nth_cat Width ltnNge Above.
 by rewrite /zeros nth_nseq;case:(i-5<59).
Qed.
Lemma immediate_hold i x old:size x= 5 -> 5<=i -> i<64 ->
 result_bit i (SetBits old (expand x))=bit i old /\
 result_bit i (ClearBits old (expand x))=bit i old.
Proof.
 move=> Width Above N. apply unchanged.
 - change (i<size (norm (x++zeros 59))). by rewrite CSRPortArithmetic.CSRPortArithmetic.width.
 exact (high_imm _ _ Width Above N).
Qed.
Definition projected i a:=option_bind a (fun c=>
 match c with
 | None=>Some false
 | Some (Access Supervisor op)=>if supervisor_write i then Some (requested i op) else None
 | Some (Access _ op)=>Some (requested i op)
 end).
Lemma same_source i a:i<64 -> source i a=projected i a.
Proof.
 move=> N. destruct a as [[[kind op]|]|];try reflexivity.
 have P:=request_bit i op N. rewrite /bit in P.
 destruct kind;unfold source,projected,option_bind,operand,supervisor_rule;by rewrite P.
Qed.
Definition agreed b i xs ys :=
 first (fun x=>projected i (left_action b x)) xs=
 first (fun y=>projected i (right_action b y)) ys.
Theorem per_bit b i xs ys:i<64 -> common b i ->
 (required b i xs ys <-> agreed b i xs ys).
Proof.
 move=> N Good. refine (iff_trans (original _ _ _ _ N Good) _).
 unfold latest,agreed.
 rewrite (respect _ _ xs (fun x=>same_source i (left_action b x) N))
         (respect _ _ ys (fun y=>same_source i (right_action b y) N)).
 reflexivity.
Qed.
End RFJointIRQOperands.

From NutFixed Require Import RFPortJointPC CSRPortModeTime.
From NutFixed Require Import CSRPortIRQFields CSRPortIRQExposure CSRPortViews CSRPortPlainRead
 FixedCSRXLen FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires FixedCSRPresence CSRPortOldBank.
Module RFJointIRQPrior.
Import LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation read:=CSRPortData.CSRPortData.read.
Local Notation low_bit:=CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Local Notation sie:=CSRPortViews.CSRPortViews.Sie.
Local Notation mie:=CSRPortIRQFields.CSRPortIRQFields.MIE.
Local Notation sip:=CSRPortIRQFields.CSRPortIRQFields.SIP.
Local Notation mip:=CSRPortIRQFields.CSRPortIRQFields.MIP.
Definition addr (b sup:bool):=
 if b then CSRPortIRQFields.CSRPortIRQFields.addr (if sup then sip else mip)
 else if sup then CSRPortViews.CSRPortViews.addr sie else CSRPortIRQFields.CSRPortIRQFields.addr mie.
Definition exposed (b sup:bool) w:=
 if b then CSRPortIRQFields.CSRPortIRQFields.exposed (if sup then sip else mip) w
 else if sup then CSRPortViews.CSRPortViews.project sie w else w.
Definition projected (b sup:bool) w:=
 if b then CSRPortIRQFields.CSRPortIRQFields.project (if sup then sip else mip) w
 else if sup then CSRPortViews.CSRPortViews.project sie w else CSRPortIRQFields.CSRPortIRQFields.project mie w.
Section Actual.
Context {choices init start xs final x past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs final (x::past)).
Lemma old b : read x (dut b)=core b past /\ read x (physical b)=spec b past.
Proof.
 have [prefix [prev [sample [v [Tail [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [[D [_ S0]] _]]]:=history b _ _ _ _ _ _ Init Tail.
 rewrite X /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm.
 have Carry: Store.acc (dut b) (lane_store v)=Store.acc (dut b) (C.next_registers st) /\
             Store.acc (physical b) (lane_store v)=Store.acc (physical b) (C.next_registers st).
 { destruct b.
   - have [U [_ V]]:=sip_carry v Eval st Root. exact (conj U V).
   have [U [_ V]]:=sie_carry v Eval st Root. exact (conj U V). }
 rewrite (proj1 Carry) (proj2 Carry) D S0.
 exact (conj (Logic.eq_sym (canon _ (core_size b past))) (Logic.eq_sym (canon _ (spec_size b past)))).
Qed.
Theorem issued_old b sup: Store.acc 78898%num x=addr b sup ->
 Store.acc 76944%num x=exposed b sup (core b past).
Proof.
 move=> Addr. rewrite -(proj1 (old b)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 rewrite X in Addr |- *. unfold lane_store in Addr |- *.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual Snap) /RFPortCSRBinding.CSRBinding.choice Addr.
 destruct b,sup.
 - exact (CSRPortIRQExposure.CSRPortIRQExposure.dut Snap sip).
 - exact (CSRPortIRQExposure.CSRPortIRQExposure.dut Snap mip).
 - exact (CSRPortViews.CSRPortViews.dut Snap sie).
 exact (CSRPortIRQExposure.CSRPortIRQExposure.dut Snap mie).
Qed.
Theorem reported_old b sup k: Store.acc 19671%num x=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 x ->
 Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) x=projected b sup (spec b past).
Proof.
 move=> Addr Mode. rewrite -(proj2 (old b)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Key:addr b sup \in FixedCSRPresence.FixedCSRPresence.keys by destruct b,sup;vm_compute;reflexivity.
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr b sup)=false by destruct b,sup;vm_compute;reflexivity.
 rewrite -Addr in Key Other.
 rewrite X in Addr Mode Key Other |- *. unfold lane_store in Addr, Mode, Key, Other |- *.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual Snap k Mode (CSRPortOldBank.CSRPortOldBank.member _ _ Key) Other) Addr.
 destruct b,sup.
 - exact (CSRPortIRQFields.CSRPortIRQFields.reference Snap sip).
 - exact (CSRPortIRQFields.CSRPortIRQFields.reference Snap mip).
 - exact (CSRPortViews.CSRPortViews.reference Snap sie).
 exact (CSRPortIRQFields.CSRPortIRQFields.reference Snap mie).
Qed.
End Actual.
Definition selected (b sup:bool) i:=common b i && (~~sup || supervisor_write i).
Lemma low_common b sup i : i<64 -> selected b sup i -> i<12.
Proof.
 move=> N /andP[G _]. have [L _]:=proj2 (proj2 (partitions _ N)) b G.
 exact (leq_trans L (leq_addr 2 10)).
Qed.
Lemma projections b sup i w:i<64 -> selected b sup i ->
 bit i (exposed b sup w)=bit i w /\ bit i (projected b sup w)=bit i w.
Proof.
 move=> N G. have L:=low_common _ _ _ N G.
 have K:bit i (CSRPortIRQFields.CSRPortIRQFields.bits64 (if sup then sip else mip))=true.
 { move:G. destruct b,sup;case:i N L=> [|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]] N L G;
   try discriminate G;try discriminate L;reflexivity. }
 have SMask:sup=true -> bit i CSRPortIRQFields.CSRPortIRQFields.supervisor=true.
 { move=> S0. move:G. rewrite S0. destruct b;case:i N L K=> [|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]] N L K G;
   try discriminate G;try discriminate L;reflexivity. }
 have R:forall m,bit i m=true -> bit i (low 64 (andB w m))=bit i w.
 { move=> m. rewrite /bit (low_bit _ _ _ N) RFJointScoreBits.nth_and => H. by rewrite H andbT. }
 have Z:forall a,bit i (zext 52 (low 12 a))=bit i a.
 { move=> a. by rewrite /bit /zext nth_cat size_low L (low_bit _ _ _ L). }
 destruct b,sup;split.
 - change (bit i (zext 52 (low 12 (andB (low 12 w) CSRPortIRQFields.CSRPortIRQFields.supervisor)))=bit i w).
   have T:=SMask Logic.eq_refl.
   rewrite Z /bit RFJointScoreBits.nth_and (low_bit _ _ _ L). by rewrite /bit in T;rewrite T andbT.
 - exact (R _ K).
 - exact (Z w).
 - exact (R _ K).
 - exact (R _ K).
 - exact (R _ K).
 - reflexivity.
 exact (R _ K).
Qed.
(* At y the reference RMW consumes only reports strictly older than y.
   At x the DUT consumes only issues strictly older than x. *)
Theorem prior_bits b sup i k choices init start xs final y w x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> i<64 -> selected b sup i ->
 (bit i (Store.acc 76944%num x)=bit i (Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) y)
  <-> first (dport b i) past = first (rport b i) (tagged (w::x::past))).
Proof.
 move=> Init Log D R0 Mode N Good.
 have [prefix [prev [sample [u [Earlier _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p [st [j [v [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 rewrite (issued_old Init Before b sup D) (reported_old Init Log b sup k R0 Mode).
 rewrite (proj1 (projections _ _ _ _ N Good)) (proj2 (projections _ _ _ _ N Good)).
 rewrite /bit (dut_bit _ _ _ N) (ref_bit _ _ _ N). reflexivity.
Qed.
Definition covered b i ss:=
 first (dport b i) (behead (behead ss))=first (rport b i) (samples_at_output ss).
Section Prefix.
Context {choices inputs result start xs final y w x past rest}
 (Run:generated_lo_run choices inputs=Some result)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma warm : CSRPortData.CSRPortData.active w 10444%num=false.
Proof.
 have [p [s0 [j [u [Earlier [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s1 [k [v [Before [W [X Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have Split:samples inputs=q++k::j::rest.
 { by rewrite At Y X !cat_rcons. }
 have High:=proj2 (CSRPortModeTime.CSRPortModeTime.sampled v q (j::rest) Run Split Eval).
 rewrite -W (RFJointPC.length _ _ _ _ _ Before) in High.
 exact High.
Qed.
Lemma shifted b i:covered b i (w::x::past) ->
 first (dport b i) past=first (rport b i) (tagged (w::x::past)).
Proof.
 change (first (dport b i) past=first (rport b i) ((false,w)::tagged (x::past)) ->
         first (dport b i) past=first (rport b i) ((true,w)::tagged (x::past))).
 rewrite !apply_first.
 have H:rport b i (true,w)=rport b i (false,w).
 { change ((if CSRPortData.CSRPortData.active w 10444%num then Some false
            else pulse (checked_bit i) (reported b w))=pulse (checked_bit i) (reported b w)).
   by rewrite warm. }
 by rewrite H.
Qed.
Theorem induction_read b sup i k init :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> i<64 -> selected b sup i ->
 covered b i (w::x::past) ->
 bit i (Store.acc 76944%num x)=bit i (Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) y).
Proof.
 move=> Init D Y Mode N Sel Shorter.
 exact (proj2 (prior_bits _ _ _ _ _ _ _ _ _ _ _ _ _ Init Log D Y Mode N Sel) (shifted _ _ Shorter)).
Qed.
End Prefix.
End RFJointIRQPrior.

From NutFixed Require Import RFPortJointOperands RFPortJointBus RFPortProduct RFPortJoint RFPortStorage CSRPortRS1Prior DUTAdd64Cone.
From NutFixed Require Import CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim
 CSRPortPlainMatch CSRPortWritePolicy CSRPortLocal CSRPortIssueEnable CSRPortThreeView.
Module RFJointIRQStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortData.CSRPortData CSRPortIRQPolicy.CSRPortIRQPolicy
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation writing:=CSRPortIRQRoute.CSRPortIRQRoute.writing.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation fetched:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation packet:=CSRPortTransactionSlim.CSRPortTransactionSlim.packet.
Local Notation immediate:=CSRPortDecode.CSRPortDecode.immediate.
Definition input i f x y:Prop:=
 match f with RW|RS|RC=>bit i (Store.acc 76039%num x)=bit i (Store.acc 30773%num y)
 | _=>True end.
Definition consumed i f x y:Prop:=
 match FixedCSRReadPorts.FixedCSRReadPorts.operand
   (match f with
    | RW=>FixedCSRCommon.FixedCSRCommon.RW | RS=>FixedCSRCommon.FixedCSRCommon.RS
    | RC=>FixedCSRCommon.FixedCSRCommon.RC | RWI=>FixedCSRCommon.FixedCSRCommon.RWI
    | RSI=>FixedCSRCommon.FixedCSRCommon.RSI | RCI=>FixedCSRCommon.FixedCSRCommon.RCI end)
 with
 | Some k=>bit i (Store.acc 76944%num x)=bit i (Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) y)
 | None=>True end.
Lemma request_agrees i f x y:
 Store.acc 76037%num x=from_nat 7 (f3 f) ->
 Store.acc 26367%num y=immediate (Store.acc 76035%num x) ->
 size (Store.acc 76039%num x)= 64 -> size (Store.acc 30773%num y)= 64 ->
 input i f x y -> consumed i f x y ->
 requested i (ex_request x)=requested i (CSRPortOpcode.CSRPortOpcode.drive f y).
Proof.
 move=> Op Imm Left Right Src Old.
 unfold ex_request. rewrite Op.
 destruct f;cbn [input consumed FixedCSRReadPorts.FixedCSRReadPorts.operand
   FixedCSRReadPorts.FixedCSRReadPorts.result] in Src, Old.
 - change (bit i (Store.acc 76039%num x) || false || false || false || false || false =
           bit i (Store.acc 30773%num y) || false || false || false || false || false).
   by rewrite Src.
 - change ((bit i (Store.acc 76944%num x) || bit i (Store.acc 76039%num x)) || false || false || false || false =
           (bit i (Store.acc 45407%num y) || bit i (Store.acc 30773%num y)) || false || false || false || false).
   by rewrite Old Src.
 - change ((bit i (Store.acc 76944%num x) && ((i<size (Store.acc 76039%num x)) && ~~bit i (Store.acc 76039%num x))) || false || false || false =
           (bit i (Store.acc 46612%num y) && ((i<size (Store.acc 30773%num y)) && ~~bit i (Store.acc 30773%num y))) || false || false || false).
   by rewrite Old Src Left Right.
 - by rewrite /CSRPortOpcode.CSRPortOpcode.drive /op3 Imm.
 - rewrite /CSRPortOpcode.CSRPortOpcode.drive /op4 Imm.
   change ((bit i (Store.acc 76944%num x) || bit i (expand (immediate (Store.acc 76035%num x)))) || false =
           (bit i (Store.acc 47823%num y) || bit i (expand (immediate (Store.acc 76035%num x)))) || false).
   by rewrite Old.
 rewrite /CSRPortOpcode.CSRPortOpcode.drive /op5 Imm.
 set z:=expand (immediate (Store.acc 76035%num x)).
 change (bit i (Store.acc 76944%num x) && ((i<size z) && ~~bit i z) =
         bit i (Store.acc 49028%num y) && ((i<size z) && ~~bit i z)).
 by rewrite Old.
Qed.
Definition kind (b sup:bool):=if sup then Supervisor else level b.
Definition route (b:bool) y r:=if b then CSRPortIRQRoute.CSRPortIRQRoute.sip_slot y r None
 else CSRPortIRQRoute.CSRPortIRQRoute.sie_slot y r None.
Lemma found b sup y r:Store.acc 19671%num y=addr b sup ->
 route b y r=Some (Access (kind b sup) r).
Proof.
 move=> E. rewrite /route /CSRPortIRQRoute.CSRPortIRQRoute.sip_slot
 /CSRPortIRQRoute.CSRPortIRQRoute.sie_slot /CSRPortIRQRoute.CSRPortIRQRoute.switch
 /CSRPortWritePolicy.CSRPortWritePolicy.hit E.
 destruct b,sup;reflexivity.
Qed.
Lemma dut_route b sup x y:
 size (Store.acc 79019%num x)= 1 ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 19671%num y=addr b sup ->
 issued b x=if writing x then Some (Access (kind b sup) (ex_request x)) else None.
Proof.
 move=> W M Same A.
 have L:size (Store.acc 19671%num y)= 12 by rewrite A;destruct b,sup.
 rewrite -(found _ _ _ _ A).
 destruct b.
 - exact (CSRPortIRQRoute.CSRPortIRQRoute.sip_dut _ _ W L Same M).
 exact (CSRPortIRQRoute.CSRPortIRQRoute.sie_dut _ _ W L Same M).
Qed.
Lemma ref_route b sup f y:
 fetched f y -> Store.acc 19671%num y=addr b sup ->
 reported b y=if permit f y then Some (Access (kind b sup) (CSRPortOpcode.CSRPortOpcode.drive f y)) else None.
Proof.
 move=> [Live Code] A. rewrite -(found _ _ _ _ A).
 destruct b.
 - exact (CSRPortIRQRoute.CSRPortIRQRoute.sip_ref _ _ Live Code).
 exact (CSRPortIRQRoute.CSRPortIRQRoute.sie_ref _ _ Live Code).
Qed.
Lemma bit_write b sup i r:i<64 -> selected b sup i ->
 local_bit i (Access (kind b sup) r)=Some (requested i r) /\
 checked_bit i (Access (kind b sup) r)=Some (requested i r).
Proof.
 move=> N /andP[G S0].
 have K:member b (Some (Access (kind b sup) r)).
 { right. exists r. by destruct sup;[left|right]. }
 have [D R0]:=normalized b _ _ N G K.
 rewrite D R0 -(request_bit _ _ N) /bit.
 destruct b,sup;try by split.
 all: change (supervisor_write i=true) in S0;by rewrite /operand /kind /supervisor_rule S0.
Qed.
Definition remains (old fresh issue report:bool):Prop:=
 issue=report \/ fresh=old.
Lemma resolve (old fresh issue report:bool):
 ((if issue then fresh else old)=(if report then fresh else old) <->
  remains old fresh issue report).
Proof. by unfold remains;destruct old,fresh,issue,report;intuition discriminate. Qed.
Theorem aligned b sup i f x y w past:
 i<64 -> selected b sup i -> (active x 76042%num=true -> past=[::]) ->
 issued b x=(if writing x then Some (Access (kind b sup) (ex_request x)) else None) ->
 reported b y=(if permit f y then Some (Access (kind b sup) (CSRPortOpcode.CSRPortOpcode.drive f y)) else None) ->
 requested i (ex_request x)=requested i (CSRPortOpcode.CSRPortOpcode.drive f y) ->
 first (dport b i) past=first (rport b i) (tagged (w::x::past)) ->
 (covered b i (y::w::x::past) <->
  remains (first (dport b i) past) (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) (writing x) (permit f y)).
Proof.
 move=> N Good Warm D R0 Value Prior.
 have L:update_bit (dport b i x) (first (dport b i) past)=
      (if writing x then requested i (CSRPortOpcode.CSRPortOpcode.drive f y) else first (dport b i) past).
 { rewrite /dport /CSRPortWindow.CSRPortWindow.reset D.
   case Reset:(active x 76042%num).
   - have Empty:=Warm Reset. rewrite Empty /writing Reset. reflexivity.
   case:(writing x);last reflexivity.
   rewrite -Value. change (update_bit (local_bit i (Access (kind b sup) (ex_request x))) (first (dport b i) past)=requested i (ex_request x)).
   by rewrite (proj1 (bit_write _ _ _ _ N Good)). }
 have R1:rport b i (false,y)=(if permit f y then Some (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) else None).
 { change (pulse (checked_bit i) (reported b y)=if permit f y then Some (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) else None). rewrite R0.
   case:(permit f y);last reflexivity. exact (proj2 (bit_write _ _ _ _ N Good)). }
 change (first (dport b i) (x::past)=first (rport b i) ((false,y)::tagged (w::x::past)) <-> remains (first (dport b i) past) (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) (writing x) (permit f y)).
 rewrite (apply_first (dport b i) x past) (apply_first (rport b i) (false,y) (tagged (w::x::past))) L R1 -Prior.
 refine (iff_trans _ (resolve _ _ _ _)).
 by case:(writing x);case:(permit f y).
Qed.
Lemma actions {choices p prev a states} (v:edge_view choices p prev a states):
 R.eval_module choices p 1 [::lo_module_0] 0%num [::] prev a false=Some states ->
 operands (lane_store v).
Proof.
 move=> Eval. have G:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in G. exact (proj1 G).
Qed.
Section History.
Context {choices inputs result start xs final y w x past rest}
 (Run:generated_lo_run choices inputs=Some result)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma initial_ex:active x 76042%num=true -> past=[::].
Proof.
 have [p [st [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [m [Prior [_ [W _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [Z Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have Split:samples inputs=z++k::j::a::rest by rewrite At Y W Z !cat_rcons.
 have Reset:=proj1 (CSRPortModeTime.CSRPortModeTime.sampled v z (j::a::rest) Run Split Eval).
 rewrite -X (RFJointPC.length _ _ _ _ _ Tail) in Reset. rewrite Reset.
 by destruct past.
Qed.
Theorem step b sup i f init:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 fetched f y -> packet f x -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 input i f x y -> i<64 -> selected b sup i ->
 covered b i (w::x::past) ->
 (covered b i (y::w::x::past) <->
  remains (first (dport b i) past) (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) (writing x) (permit f y)).
Proof.
 move=> Init Fetch [Src Func] Address Mode Input N Good Earlier.
 have [p [st [a [u [Before [Y [_ EvY]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [j [m [Prior [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have Y0:=actions u EvY. have X0:=actions v EvX.
 have FY:=Fetch. rewrite Y in FY.
 have [_ [Addr [Imm _]]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u f Y0 FY.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [Root [Left Op]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
 have [En Mirror]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
 change (Store.acc 76037%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Op.
 change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
 fold (lane_store v) in Root, En, Mirror.
 rewrite -X in Root Left Op X0 En Mirror. rewrite -Y -X in Addr Imm. rewrite -Y in Y0.
 have Same:Store.acc 78898%num x=Store.acc 19671%num y.
 { by rewrite Root Src CSRPortTransactionSlim.CSRPortTransactionSlim.projected Addr. }
 have D:Store.acc 78898%num x=addr b sup by rewrite Same.
 have Tag:Store.acc 76037%num x=from_nat 7 (f3 f) by rewrite Op Func;destruct f.
 have Len:size (Store.acc 76039%num x)= 64 by rewrite Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low size_low.
 have Width:size (Store.acc 30773%num y)= 64.
 { rewrite (proj1 (proj2 Y0)) /data. exact (CSRPortArithmetic.CSRPortArithmetic.width _). }
 have Size:size (Store.acc 79019%num x)= 1.
 { rewrite En (proj1 X0). exact (CSRPortPlainMatch.CSRPortPlainMatch.control_width x). }
 have Old:consumed i f x y.
 { have T:=fun port=>induction_read Run At Log b sup i port init Init D Address Mode N Good Earlier.
   unfold consumed. destruct f;try exact Logic.I;apply T. }
 exact (aligned _ _ _ _ _ _ _ _ N Good initial_ex (dut_route b sup x y Size Mirror Same Address)
   (ref_route b sup f y Fetch Address) (request_agrees _ _ _ _ Tag Imm Len Width Input Old)
   (shifted Run At Log b i Earlier)).
Qed.
Definition source_window f:Prop:=match f with
 | RW|RS|RC=>RFJointOperands.issued false y w [::] x past
 | _=>True end.
Lemma register_bit accept (Valid:RFJoint.proved accept) init i f:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 source_window f -> input i f x y.
Proof.
 move=> Init Earlier.
 have Bank:RFJointOperands.issued false y w [::] x past ->
   Store.acc 76039%num x=Store.acc 30773%num y.
 { move=> Issue.
   have Ref:=RFJointOperands.operand accept Valid choices init start xs final y w [::] x past false false Init Log Earlier Issue.
   have [p [st [a [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [t [j [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
   have [z [r [k [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have [_ [Left _]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
   have Cut:=RFJointBus.value Snap false false.
   change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
   change (Store.acc 76117%num (lane_store v)=low 64 (Store.acc 8356%num (lane_store v))) in Cut.
   change (Store.acc 30773%num y=Store.acc 76117%num x) in Ref.
   rewrite Ref X Cut Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
   by rewrite low_low. }
 destruct f;try exact (fun _=>Logic.I);move=> Access;exact (f_equal (bit i) (Bank Access)).
Qed.
Theorem transition accept (Valid:RFJoint.proved accept) b sup i f init:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 fetched f y -> packet f x -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 source_window f -> i<64 -> selected b sup i ->
 covered b i (w::x::past) ->
 (covered b i (y::w::x::past) <->
  remains (first (dport b i) past) (requested i (CSRPortOpcode.CSRPortOpcode.drive f y)) (writing x) (permit f y)).
Proof.
 move=> Init Fetch Packet Addr Mode Earlier Window.
 exact (step b sup i f init Init Fetch Packet Addr Mode
   (register_bit _ Valid init i f Init Earlier Window)).
Qed.
End History.
End RFJointIRQStep.

Definition irq_step_audit :=
 (@RFJointIRQOperands.normalized,
  @RFJointIRQOperands.original,
  @RFJointIRQOperands.operation_bit,
  @RFJointIRQOperands.request_bit,
  @RFJointIRQOperands.unchanged,
  @RFJointIRQOperands.forced,
  @RFJointIRQOperands.immediate_hold,
  @RFJointIRQOperands.per_bit,
  @RFJointIRQPrior.old,
  @RFJointIRQPrior.issued_old,
  @RFJointIRQPrior.reported_old,
  @RFJointIRQPrior.projections,
  @RFJointIRQPrior.prior_bits,
  @RFJointIRQPrior.warm,
  @RFJointIRQPrior.shifted,
  @RFJointIRQPrior.induction_read,
  @RFJointIRQStep.request_agrees,
  @RFJointIRQStep.dut_route,
  @RFJointIRQStep.ref_route,
  @RFJointIRQStep.bit_write,
  @RFJointIRQStep.aligned,
  @RFJointIRQStep.initial_ex,
  @RFJointIRQStep.step,
  @RFJointIRQStep.register_bit,
  @RFJointIRQStep.transition).
Print Assumptions irq_step_audit.
