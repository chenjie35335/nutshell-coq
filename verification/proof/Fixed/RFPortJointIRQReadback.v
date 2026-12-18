From NutFixed Require Import RFPortJointIRQSpecialRead.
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
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointIRQInduction FixedCSRReadPorts FixedCSRXLen CSRPortPlainFrame CSRPortLegalBits.
From NutFixed Require Import CSRPortPermission CSRPortPlainEnable CSRPortIssueEnable CSRPortThreeView.
From NutFixed Require Import RFPortJointIRQOrigin RFPortJointIRQDispatch RFPortJointProjection RFPortJointCSR RFPortJointCSRPrefix
 CSRPortIRQExposure CSRPortIRQFields CSRPortViews FixedCSRReadResult FixedCSRPresence FixedCSRPrefixWires
 CSRPortOldBank CSRPortStatusPolicy RFPortJointScoreBits RFPortJointCycle RFPortJoint CSRPortPlainWalk CSRPortEventRequests.
From NutFixed Require Import CSRPortLog RFPortJointThree CSRPortPlainIdle PCPortRegisters CSRPortEventOwnership CSRPortNoForeign.
Module RFJointIRQReadback.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior RFJointIRQStep RFJointIRQInduction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation low_bit:=CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Local Notation sie:=CSRPortViews.CSRPortViews.Sie.
Local Notation mie:=CSRPortIRQFields.CSRPortIRQFields.MIE.
Local Notation sip:=CSRPortIRQFields.CSRPortIRQFields.SIP.
Local Notation mip:=CSRPortIRQFields.CSRPortIRQFields.MIP.
Lemma padded i w:
 bit i (zext 52 (low 12 w))=if i<12 then bit i w else false.
Proof.
 rewrite /bit /zext nth_cat size_low.
 case L:(i<12);first by rewrite (low_bit _ _ _ L).
 by rewrite /zeros nth_nseq;case:(i-12<52).
Qed.
Lemma masks_supervisor i:
 i<64 -> bit i (CSRPortViews.CSRPortViews.bits64 sie)=supervisor_write i /\
 bit i (CSRPortIRQFields.CSRPortIRQFields.bits64 sip)=supervisor_write i /\
 bit i CSRPortIRQFields.CSRPortIRQFields.supervisor=supervisor_write i.
Proof.
 have Cert:all (fun j=>
  (bit j (CSRPortViews.CSRPortViews.bits64 sie)==supervisor_write j) &&
  ((bit j (CSRPortIRQFields.CSRPortIRQFields.bits64 sip)==supervisor_write j) &&
   (bit j CSRPortIRQFields.CSRPortIRQFields.supervisor==supervisor_write j))) (iota 0 64)
   by vm_compute.
 move=> N. have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have H:=allP Cert i In. move/andP:H=>[/eqP A /andP[/eqP B /eqP D]].
 exact (conj A (conj B D)).
Qed.
Lemma supervisor_off b i x y:i<64 -> supervisor_write i=false ->
 bit i (exposed b true x)=bit i (projected b true y).
Proof.
 move=> N Off. have [A [B D]]:=masks_supervisor i N. rewrite Off in A. rewrite Off in B. rewrite Off in D.
 have masked:forall w m,bit i m=false ->bit i (low 64 (andB w m))=false.
 { move=> w m E. unfold bit in E. by rewrite /bit (low_bit _ _ _ N) RFJointScoreBits.nth_and E andbF. }
 destruct b.
 - change (bit i (zext 52 (low 12 (andB (low 12 x) CSRPortIRQFields.CSRPortIRQFields.supervisor)))=
    bit i (low 64 (andB y (CSRPortIRQFields.CSRPortIRQFields.bits64 sip)))).
   rewrite (masked _ _ B) padded. case:(i<12);last reflexivity.
   unfold bit in D. by rewrite /bit RFJointScoreBits.nth_and D andbF.
 change (bit i (low 64 (andB x (CSRPortViews.CSRPortViews.bits64 sie)))=
         bit i (low 64 (andB y (CSRPortViews.CSRPortViews.bits64 sie)))).
 by rewrite !(masked _ _ A).
Qed.
Lemma machine_view b i xs ys:i<64 ->
 bit i (exposed b false (core b xs))=first (dport b i) xs /\
 bit i (projected b false (spec b ys))=first (rport b i) (tagged ys).
Proof.
 move=> N. split.
 - destruct b;last exact (dut_bit _ _ _ N).
   change (bit i (zext 52 (low 12 (core true xs)))=first (dport true i) xs).
   rewrite padded. case L:(i<12);first exact (dut_bit _ _ _ N).
   have Outside:dut_zero true i.
   { have Low:(i<11)=false.
     { case H:(i<11);last reflexivity. have K:i<12:=leq_trans H (Logic.eq_refl true:11<=12). by rewrite L in K. }
     by rewrite /dut_zero /pending_write Low. }
   exact (Logic.eq_sym (dut_constant _ _ _ N Outside)).
 have Mask:=proj1 (proj2 (proj2 (proj2 (masks i N)))).
 have Project:forall p a,projected p false a=low 64 (andB a CSRPortIRQMasks.CSRPortIRQMasks.machine_mask)
   by move=> [] a;reflexivity.
 rewrite Project.
 rewrite /bit (low_bit _ _ _ N) RFJointScoreBits.nth_and Mask.
 case M:(machine_write i).
 - rewrite andbT. exact (ref_bit _ _ _ N).
 rewrite andbF. exact (Logic.eq_sym (ref_constant _ _ _ N (negbT M))).
Qed.
Definition mixed (b:bool) i xs ys :=
 if b then
   if i \in [::7;11] then first (rport true i) ys=false
   else if i \in [::0;2;4;6;8;10] then first (dport true i) xs=false
   else True
 else if i==11 then first (dport false i) xs=first (rport false i) ys
      else first (dport false i) xs=false.
Lemma remaining_rule b i xs ys:i<64 ->common b i=false ->
 (RFJointIRQRules.required b i xs ys <-> mixed b i xs ys).
Proof.
 have T:all (fun j=> ~~ common b j ==>
   if b then
     if j \in [::7;11] then dut_zero true j && ~~ref_zero j
     else if j \in [::0;2;4;6;8;10] then ~~dut_zero true j && ref_zero j
     else dut_zero true j && ref_zero j
   else ref_zero j == (j!=11)) (iota 0 64) by destruct b;vm_compute.
 move=> N Off. have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have H:=elimT implyP (allP T i In) (negbT Off).
 rewrite /RFJointIRQRules.required /mixed. destruct b.
 - case R0:(i \in [::7;11]) in H |- *.
   + move/andP:H=>[D /negbTE R1]. by rewrite D R1.
   case D0:(i \in [::0;2;4;6;8;10]) in H |- *.
   + move/andP:H=>[/negbTE D R1]. by rewrite D R1.
   move/andP:H=>[D R1]. by rewrite D R1.
 move/eqP:H=>H. rewrite H /dut_zero. by case:(i==11).
Qed.
Definition residual (b sup:bool) (xs ys:seq Store.t) :=
 if sup then True else forall i,i<64 -> common b i=false ->
 RFJointIRQRules.required b i xs (tagged ys).
Lemma selected_supervisor b i : i<64 -> supervisor_write i -> selected b true i.
Proof.
 have T:all (fun j=>supervisor_write j ==> selected b true j) (iota 0 64)
   by destruct b;vm_compute.
 move=> N. have H:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 exact (elimT implyP (allP T i H)).
Qed.
Lemma comparison b sup xs ys:
 (forall i,i<64 -> common b i -> first (dport b i) xs=first (rport b i) (tagged ys)) ->
 (exposed b sup (core b xs)=projected b sup (spec b ys) <-> residual b sup xs ys).
Proof.
 move=> Shared.
 have W:size (exposed b sup (core b xs))= 64.
 { destruct b,sup.
   - change (size (zext 52 (low 12 (andB (low 12 (core true xs)) CSRPortIRQFields.CSRPortIRQFields.supervisor)))= 64).
     by rewrite size_zext size_low.
   - change (size (zext 52 (low 12 (core true xs)))= 64). by rewrite size_zext size_low.
   - exact (size_low _ _).
   exact (core_size _ _). }
 have V:size (projected b sup (spec b ys))= 64 by destruct b,sup;exact (size_low _ _).
 split.
 - destruct sup;first by move=> _.
   move=> Eq i N Out. have [D R0]:=machine_view b i xs ys N.
   have B:first (dport b i) xs=first (rport b i) (tagged ys) by rewrite -D -R0 Eq.
   exact (proj1 (RFJointIRQRules.simplify _ _ _ _ N)
      (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) B)).
 move=> Needed. apply (@eq_from_nth _ false);first by rewrite W V.
 move=> i. rewrite W. move=> N.
 change (bit i (exposed b sup (core b xs))=bit i (projected b sup (spec b ys))).
 destruct sup.
 - case S0:(supervisor_write i);last exact (supervisor_off _ _ _ _ N S0).
   have Sel:=selected_supervisor b i N S0.
   rewrite (proj1 (projections _ _ _ _ N Sel)) (proj2 (projections _ _ _ _ N Sel)).
   rewrite /bit (dut_bit _ _ _ N) (ref_bit _ _ _ N).
   exact (Shared i N (proj1 (andP Sel))).
 have [D R0]:=machine_view b i xs ys N. rewrite D R0.
 case G:(common b i);first exact (Shared i N G).
 exact (proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
    (proj2 (RFJointIRQRules.simplify _ _ _ _ N) (Needed i N G))).
Qed.
Section Read.
Context {choices inputs result start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:initial_run choices inputs start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Theorem source b sup:
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 (forall i,i<64 ->common b i ->covered b i (w::x::past)) ->
 residual b sup past (w::x::past) -> RFJointCSR.sources y x.
Proof.
 move=> D A Mode Short Cond.
 have Same:Store.acc 19671%num y=Store.acc 78898%num x by rewrite A D.
 have K:addr b sup \in FixedCSRPresence.FixedCSRPresence.keys by destruct b,sup;vm_compute;reflexivity.
 have O:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr b sup)=false by destruct b,sup;vm_compute;reflexivity.
 apply RFJointProjection.source.
 - exact Same.
 - exact Mode.
 - rewrite A. exact (CSRPortOldBank.CSRPortOldBank.member _ _ K).
 - by rewrite /RFJointCSRPrefix.special A O.
 have [p [prev [a [u [Earlier [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [st [j [m [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Earlier.
 have [z [s [t [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have Old:=proj2 (comparison b sup past (w::x::past)
   (fun i N G=>shifted Run At Log b i (Short i N G))) Cond.
 rewrite -(proj1 (RFJointIRQPrior.old Init Before b)) -(proj2 (RFJointIRQPrior.old Init Log b)) in Old.
 rewrite A X Y. rewrite X Y in Old.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 destruct b,sup.
 - exact (Logic.eq_trans (CSRPortIRQExposure.CSRPortIRQExposure.dut SV sip)
    (Logic.eq_trans Old (Logic.eq_sym (CSRPortIRQFields.CSRPortIRQFields.reference SU sip)))).
 - exact (Logic.eq_trans (CSRPortIRQExposure.CSRPortIRQExposure.dut SV mip)
    (Logic.eq_trans Old (Logic.eq_sym (CSRPortIRQFields.CSRPortIRQFields.reference SU mip)))).
 - exact (Logic.eq_trans (CSRPortViews.CSRPortViews.dut SV sie)
    (Logic.eq_trans Old (Logic.eq_sym (CSRPortViews.CSRPortViews.reference SU sie)))).
 exact (Logic.eq_trans (CSRPortIRQExposure.CSRPortIRQExposure.dut SV mie)
    (Logic.eq_trans Old (Logic.eq_sym (CSRPortIRQFields.CSRPortIRQFields.reference SU mie)))).
Qed.
End Read.
Import RFJointIRQClosure RFJointIRQOrigin.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Modes:windows choices inputs (mode choices accept).
Theorem local_decode start xs final rest y w x past :
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) -> decoded accept y w x past.
Proof.
 move=> Init Full Log Earlier.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Full Log.
 subst x w y.
 have [Translation Active]:=CSRPortEventOwnership.CSRPortEventOwnership.derive _ _ Events
   _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu.
 split.
 - move=> Other. apply (CSRPortPlainIdle.CSRPortPlainIdle.idle (PCPortRegisters.PCPortRegisters.snap v)).
   exact (CSRPortNoForeign.CSRPortNoForeign.inactive v wv uv inputs result start p rest
     Run Along Init Seq Exec Ew Translation Other).
 move=> f Fetch.
 have NZ:Store.acc 8366%num (lane_store v)<>zeros 7 by rewrite (Active f Fetch);destruct f;discriminate.
 have [Bound [At _]]:=CSRPortPlainWalk.CSRPortPlainWalk.timing _ _ _ _ _ _ Run Seq.
 have [Frame [Aligned Packet]]:=packed_frame v wv uv inputs result _ start p f
   Run Init Exec Bound At Ev Ew Eu Fetch NZ.
 have D:=RFObservation.append _ _ _ _ _ c final _ Tail ltac:(by rewrite !size_rcons) (view_root uv).
 have Prev:RFJointIRQClosure.before choices accept start (rcons (rcons (rcons p a) b) c) final.
 { move=> head prior L. have Eq:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ D L.
   injection Eq as H T. by rewrite -T. }
 have Rel:=Modes _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu Prev (proj1 Fetch).
 refine (conj Packet (conj Frame (conj Aligned (conj Rel _)))).
 move=> _. split.
 - have H:=RFJointMode.startup _ _ _ Run.
   rewrite Full in H. have Prior:RFJointMode.high xs.
   { destruct xs;first exact Logic.I. exact H. }
   exact (proj2 (proj1 (RFJointMode.history _ _ _ _ _ _ Init Log Prior)) ltac:(discriminate)).
 exact Earlier.
Qed.

Theorem checked_prefix b i start:
 initial_run choices inputs start -> i<64 -> common b i ->
 forall stores xs final rest,
 RFObservation.logged choices start xs final stores -> samples inputs=xs++rest ->
 RFJointCycle.all_before accept stores -> progress accept b i stores.
Proof.
 move=> Init N G. elim=>[|y stores IH] xs final rest Log At Earlier;first exact Logic.I.
 destruct stores as [|w [|x past]];try exact Logic.I.
 have [p [prev [a [u [Older [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Short:RFJointCycle.all_before accept (w::x::past) by move=> e E;exact (proj1 (Earlier e E)).
 have Tail:=IH p prev (a::rest) Older Split Short.
 split;last exact Tail.
 have Policy:=local_decode _ _ _ _ _ _ _ _ Init At Log Short.
 exact (route_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Init At Log N G Policy
    (sound _ Valid _ _ _ _ _ _ _ Run Init N _ _ _ _ Older Split Tail)).
Qed.
Theorem consumed b sup start xs final rest y w x past:
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 residual b sup past (w::x::past) -> RFJointCSR.sources y x.
Proof.
 move=> Init At Log Earlier D A Mode Cond.
 refine (source Run Init At Log b sup D A Mode _ Cond).
 move=> i N G.
 have [p [prev [a [u [Older [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Ready:=checked_prefix _ _ _ Init N G _ _ _ _ Older Split Earlier.
 exact (sound _ Valid _ _ _ _ _ _ _ Run Init N _ _ _ _ Older Split Ready).
Qed.
End Actual.
End RFJointIRQReadback.

From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointDispatch RFPortJointWindow RFPortJointThree
 RFPortJointSelectedAddress RFPortJointCSR RFPortJointOldState RFPortJointWriteAtEX CSRPortPlainRead.
From NutFixed Require Import RFPortJointCSROwner RFPortJointUniform RFPortJointPlainRequest
 CSRPortStored CSRPortUniform.
From NutFixed Require Import RFPortJointSharedOwner RFPortJointVisible.
From NutFixed Require Import RFPortJointAdditional RFPortJointCSRBranch RFPortJointEight
 RFPortJointMisa RFPortJointIdentity RFPortJointIds RFPortJointScope RFPortJointAccess
 CSRPortViews CSRPortIRQFields CSRPortGuardMasks CSRPortPhysical CSRPortEventRequests CSRPortPlainWalk
 RFPortJointIRQOrigin RFPortJointIRQStep.
From NutFixed Require Import RFPortJointCovered RFPortJointInterior RFPortJointTicket RFPortJointSharedOwner.
Module RFJointIRQConsumer.
Import LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
(* All source clauses are indexed by the address actually selected at WB.
   The real CSR data route, rd write and enabled reference row guard the call. *)
Definition demand (u w x:Store.t) (past:seq Store.t):=
 (Store.acc 19671%num u=from_nat 12 384 -> RFJointIRQSpecialRead.translation past (w::x::past)) /\
 (Store.acc 19671%num u=from_nat 12 769 -> RFJointIRQSpecialRead.architecture past) /\
 (forall b,Store.acc 19671%num u=RFJointIRQPrior.addr b false ->
    RFJointIRQReadback.residual b false past (w::x::past)).
Definition requested choices inputs:=
 forall start xs states u w x older rest,
 initial_run choices inputs start -> samples inputs=xs++rest ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x -> Store.acc 75994%num x=[::true] ->
 forall f lane k,RFJointTicket.footprint u x f -> index lane=RFJointTicket.rd u f -> List.In lane lanes -> selected lane u=Some (RFJointCSR.output k) ->
 wrote (index lane) w=true -> demand u w x older.
Lemma requested_cut choices inputs small rest :
 samples inputs=cat (samples small) rest ->
 (forall start,initial_run choices small start <-> initial_run choices inputs start) ->
 requested choices inputs -> requested choices small.
Proof.
 move=> Cut Init Need start xs st u w x older tail Begin Split Log Live Fire Own EX.
 refine (Need _ _ _ _ _ _ _ (cat tail rest) (proj1 (Init start) Begin) _ Log Live Fire Own EX).
 by rewrite Cut Split -catA.
Qed.
Definition keep z x:=match z with
 | RFJointAdditional.Banked (RFJointEight.Trap t) => RFJointCSRBranch.masked x t=false
 | _=>True end.
Definition banked e u x:=exists k z,selected e u=Some (RFJointCSR.output k) /\
 Store.acc 19671%num u=RFJointAdditional.addr z /\ keep z x.
Lemma partition {choices phase states state te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) k e w x older:
 let u:=C.current_values state in
 selected e u=Some (RFJointAccess.output k) ->
 RFJointVisible.known e u w (x::older) \/ banked e u x \/ RFJointCSRBranch.pending x u.
Proof.
 move=> u Sel.
 have [_ [Seen|Rest]]:=RFJointScope.classify snap k e Sel.
 - have [[a|b|i|r] Eq]:=Seen.
   + left. exists k. split;first exact Sel. left. exists a. exact Eq.
   + left. exists k. split;first exact Sel. right. exists b. exact Eq.
   + right. left. exists k,(RFJointAdditional.Identifier i). exact (conj Sel (conj Eq Logic.I)).
   + right. destruct r as [v|t|p].
     * left. exists k,(RFJointAdditional.Banked (RFJointEight.View v)). exact (conj Sel (conj Eq Logic.I)).
     * case Bit:(RFJointCSRBranch.masked x t).
       -- right. right. exists t. exact (conj Eq Bit).
       -- left. exists k,(RFJointAdditional.Banked (RFJointEight.Trap t)). exact (conj Sel (conj Eq Bit)).
     * left. exists k,(RFJointAdditional.Banked (RFJointEight.IRQ p)). exact (conj Sel (conj Eq Logic.I)).
 - right. right. left. exact Rest.
Qed.
Section Derive.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (effects:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Valid:RFJoint.proved effects.
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices effects).
Hypothesis Rules:RFJointOtherPrior.rules choices effects inputs.
Section Local.
Context {start xs states u w x older rest}
 (Init:initial_run choices inputs start)
 (Seq:samples inputs=xs++rest)
 (Log:logged choices start xs states (u::w::x::older))
 (Prior:RFJointCycle.all_before effects (w::x::older))
 (Warm:CSRPortData.CSRPortData.active x 76042%num=false)
 (Aligned:Store.acc 78898%num x=Store.acc 19671%num u)
 (Mode:FixedCSRXLen.FixedCSRXLen.rv64 u)
 (Need:demand u w x older).
Lemma interrupts b sup:
 Store.acc 19671%num u=RFJointIRQPrior.addr b sup ->RFJointCSR.sources u x.
Proof.
 move=> Adr. refine (RFJointIRQReadback.consumed _ _ _ _ Run Along Events Valid Modes _ _ _ _ _ _ _ _ _ _
   Init Seq Log Prior (Logic.eq_trans Aligned Adr) Adr Mode _).
 destruct sup;first exact Logic.I. exact (proj2 (proj2 Need) b Adr).
Qed.
Lemma additional z:
 Store.acc 19671%num u=RFJointAdditional.addr z ->keep z x -> RFJointCSR.sources u x.
Proof.
 move=> Adr Bound. destruct z as [i|r].
 - unfold initial_run in Init. exact (RFJointIdentity.source _ _ _ _ _ _ _ _ i
    (RFJointIds.initialized _ _ _ Init) Log Adr Aligned Mode).
 have Hist:=RFJointMisa.retained _ _ _ _ _ _ _ _ _ _ Run Init Seq Log.
 have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
   RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
 have Ready:RFJointOtherPrior.other (RFJointEight.row r) ->RFJointCSR.sources u x.
 { move=> Supported. have Link:=RFJointOtherPrior.live choices effects inputs result (RFJointEight.row r)
     start p a b (c::rest) prev s0 s1 _ Run Rules Supported Init Full Exec Ev Ew Tail Prior.
   have Guard:RFJointEight.condition r x.
   { destruct r as [q|t|[| | |]];try exact Logic.I;try exact Bound;discriminate Supported. }
   rewrite U X.
   exact (RFJointEight.source v wv uv r Link ltac:(rewrite -X;exact Warm) Eu
     ltac:(rewrite -U;exact Adr) ltac:(rewrite -X -U;exact Aligned)
     ltac:(rewrite -U;exact Hist) ltac:(rewrite -X;exact Guard)). }
 destruct r as [[|]|t|[| | |]].
 - exact (Ready Logic.eq_refl).
 - exact (interrupts false true Adr).
 - apply Ready. by destruct t.
 - exact (RFJointIRQSpecialRead.misa_source Run Init Seq Log Adr (Logic.eq_trans Aligned Adr) Mode Warm
     (proj1 (proj2 Need) Adr)).
 - exact (interrupts false false Adr).
 - exact (interrupts true true Adr).
 exact (interrupts true false Adr).
Qed.
Lemma uniform r:
 Store.acc 19671%num u=CSRPortUniform.CSRPortUniform.addr r ->RFJointCSR.sources u x.
Proof.
 move=> Adr.
 have Ready:RFJointOtherPrior.other (CSRPortUniform.CSRPortUniform.row r) ->RFJointCSR.sources u x.
 { move=> Supported.
   have [p [prev [a [s0 [b [s1 [c [v [wv [uv [X [W [U [Full [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ Seq Log.
   have Link:=RFJointOtherPrior.live choices effects inputs result (CSRPortUniform.CSRPortUniform.row r)
      start p a b (c::rest) prev s0 s1 _ Run Rules Supported Init Full Exec Ev Ew Tail Prior.
   rewrite U X. exact (RFJointUniform.source v wv uv r Link ltac:(rewrite -X;exact Warm) Eu
     ltac:(rewrite -U;exact Adr) ltac:(rewrite -X Aligned;exact Adr) ltac:(rewrite -U;exact Mode)). }
 destruct r;try exact (Ready Logic.eq_refl).
 exact (RFJointIRQSpecialRead.satp_source Init Log Adr (Logic.eq_trans Aligned Adr) Mode (proj1 Need Adr)).
Qed.
End Local.
Definition request base loads:=RFJointOldState.guarded
 (RFJoint.union base (RFJoint.union loads (RFJoint.union RFJointCovered.residual RFJointInterior.csr))) effects.
Theorem transfer base loads:
 RFJointSharedOwner.owners choices inputs ->
 requested choices inputs ->
 RFJointDispatch.single choices inputs (request base loads) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded (RFJointOldState.requests base loads) effects).
Proof.
 move=> Owners Needed Ledger.
 apply (RFJointPlainRequest.reduce _ _ _ _ _ _ Run).
 move=> start xs states u w x older rest Init Seq Log Live Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|[[_ [_ Csr]]|[k [y [tail [Eq [Sel Clear]]]]]]]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - by right;left.
 - by right;right;left.
 injection Eq as X Y. subst y tail.
 have [Warm [Unit NZ]]:=RFJointSharedOwner.recovered _ _ _ _ _ _ _ _ _ _ _ lane k
    Run Owners Init Seq Log In Sel Fire.
 have Aligned:=RFJointSelectedAddress.aligned _ _ _ _ _ _ _ _ _ _ _ lane k Run Init Seq Log Sel NZ.
 have Need:=Needed _ _ _ _ _ _ _ _ Init Seq Log Live Fire Own EX f lane k Common Index In Sel Hit.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Cases:RFJointVisible.known lane u w (x::older) \/ banked lane u x \/ RFJointCSRBranch.pending x u.
 { rewrite U in Sel |- *. exact (partition (RFStorage.snapshot uv) k lane w x older Sel). }
 right. right.
 case:Cases=>[[op [Selected [[r Adr]|[r Adr]]]]|[[op [z [Selected [Adr Bound]]]]|Other]].
 - right. exists op,r. exact (conj Selected (conj Unit (conj Adr NZ))).
 - left. split;first by move=> q;rewrite Adr;exact (RFJointVisible.distinct r q).
   have Source:=uniform Init Seq Log Prior Warm Aligned Mode Need r Adr.
   exact (RFJointCSR.commit _ _ _ _ op x Selected Hit Own Unit Source).
 - left. split;first by move=> q;rewrite Adr;exact (RFJointAdditional.different z q).
   have Source:=additional Init Seq Log Prior Warm Aligned Mode Need z Adr Bound.
   exact (RFJointCSR.commit _ _ _ _ op x Selected Hit Own Unit Source).
 exact (False_ind _ (Clear Other)).
Qed.
End Derive.
End RFJointIRQConsumer.


Definition irq_readback_audit :=
 (@RFJointIRQReadback.padded,
  @RFJointIRQReadback.masks_supervisor,
  @RFJointIRQReadback.supervisor_off,
  @RFJointIRQReadback.machine_view,
  @RFJointIRQReadback.remaining_rule,
  @RFJointIRQReadback.selected_supervisor,
  @RFJointIRQReadback.comparison,
  @RFJointIRQReadback.source,
  @RFJointIRQReadback.local_decode,
  @RFJointIRQReadback.checked_prefix,
  @RFJointIRQReadback.consumed,
  @RFJointIRQConsumer.requested_cut,
  @RFJointIRQConsumer.partition,
  @RFJointIRQConsumer.interrupts,
  @RFJointIRQConsumer.additional,
  @RFJointIRQConsumer.uniform,
  @RFJointIRQConsumer.transfer).
Print Assumptions irq_readback_audit.
