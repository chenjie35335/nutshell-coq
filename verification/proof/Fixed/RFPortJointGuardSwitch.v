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
From NutFixed Require Import RFPortJointIRQVisible RFPortJointIRQStep RFPortJointIRQInduction RFPortJointIRQDispatch
 RFPortJointIRQOrigin RFPortJointGuardOrigin RFPortJointGuardVisible RFPortJointThree RFPortJointScoreBits
 RFPortJoint RFPortJointCycle RFPortCSRBinding CSRPortArithmetic CSRPortALU CSRPortOpcode CSRPortDecode
 CSRPortGuardIntent CSRPortGuardMasks CSRPortGuardRoute CSRPortGuardPolicy CSRPortTrapLogic CSRPortSilent
 CSRPortTransactionSlim CSRPortWritePolicy CSRPortIssueEnable CSRPortThreeView CSRPortRS1Prior
 CSRPortPlainRead CSRPortPlainIdle CSRPortPlainFrame CSRPortPlainEnable CSRPortPlainWalk CSRPortPermission
 CSRPortLegalBits CSRPortIRQRoute CSRPortSelectors CSRPortStatusPolicy CSRPortPhysical CSRPortOldBank
 CSRPortCompressedRead FixedCSRReadResult FixedCSRReadPorts FixedCSRXLen FixedCSRPresence ActualEdgeSnapshot
 CSRPortMisaStep CSRPortMisaHistory CSRPortIRQPorts CSRPortSyncEvents CSRPortSyncControl CSRPortSyncCells
 CSRPortActiveTrap CSRPortEventRequests CSRPortEventCold CSRPortEventSignal CSRPortPCResolvedViews
 CSRPortTrapHistory CSRPortDelegation CSRPortTrapPulse CSRPortFaultCommitted CSRPortModeTime
 EventPortCommit EventPortSources DUTAdd64Cone.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Resolve an ordinary bit without equating the two command words, or
   assuming an invariant on the masked-out bit. A zero-source read can
   assert the EX write enable even when no software write is reported. *)
Module RFJointGuardSwitch.
Import RFJointGuardLedger RFJointIRQOperands CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortOpcode.CSRPortOpcode CSRPortData.CSRPortData CSRPortALU.CSRPortALU.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation selects:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation writes:=CSRPortIRQRoute.CSRPortIRQRoute.writing.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Local Notation asks:=CSRPortLegalBits.CSRPortLegalBits.requests_write.
Local Notation port:=FixedCSRReadPorts.FixedCSRReadPorts.result.
Local Notation update:=RFJointIRQLedger.update_bit.
Local Notation slot:=CSRPortGuardRoute.CSRPortGuardRoute.slot.
Definition address (b:bool):=if b then 773 else 833.
Definition regular b i:=nth false (mask b) i && ~~nth false (CSRPortArithmetic.CSRPortArithmetic.invert (mask b)) i.
Lemma regular_iff b i:i<64 -> (regular b i <-> i<>offset b).
Proof.
 move=> N. have T:all (fun j=>regular b j==(j!=offset b)) (iota 0 64).
 { destruct b;vm_compute;reflexivity. }
 have In:i \in iota 0 64 by rewrite mem_iota add0n N.
 have E:=elimT eqP (allP T i In). rewrite E. split.
 - move=> Ne Eq. by rewrite Eq eqxx in Ne.
 move=> Ne. apply/negP. by move=> /eqP Bad;apply Ne.
Qed.
Lemma changed b i r:i<64 ->i<>offset b ->
 checked_bit b i (Software r)=Some (requested i r).
Proof.
 move=> N Other. have /andP [On Off]:=proj2 (regular_iff b i N) Other.
 rewrite /checked_bit /RFJointIRQLedger.select_bit On (negbTE Off) -(request_bit _ _ N) /bit.
 by case:(nth false (data r) i).
Qed.
Lemma routed b x y f:
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 size (Store.acc 79019%num x)= 1 ->size (Store.acc 19671%num y)= 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->active y 19315%num=false ->
 issued b x=(if writes x then slot y (address b) (ex_request x) None else None) /\
 reported b y=(if permit f y then slot y (address b) (CSRPortOpcode.CSRPortOpcode.drive f y) None else None).
Proof.
 move=> [Live Code] A B Same Clear Quiet. destruct b.
 - exact (conj (CSRPortGuardRoute.CSRPortGuardRoute.mtvec_dut x y A B Same Clear)
   (CSRPortGuardRoute.CSRPortGuardRoute.mtvec_ref y f Live Quiet Code)).
 exact (conj (CSRPortGuardRoute.CSRPortGuardRoute.mepc_dut x y A B Same Clear)
   (CSRPortGuardRoute.CSRPortGuardRoute.mepc_ref y f Live Quiet Code)).
Qed.
Definition switched b i x y old :=
 update (pulse (local_bit i) (issued b x)) old=
 update (pulse (checked_bit b i) (reported b y)) old.
Lemma ordinary b i x y f old:
 i<64 ->i<>offset b ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 size (Store.acc 79019%num x)= 1 ->size (Store.acc 19671%num y)= 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 active x 77895%num=false ->active y 19315%num=false ->
 (selects y (address b)=true ->
   writes x=true /\ permit f y=asks f y /\
   Store.acc 76037%num x=from_nat 7 (f3 f) /\
   Store.acc 26367%num y=CSRPortDecode.CSRPortDecode.immediate (Store.acc 76035%num x) /\
   size (Store.acc 76039%num x)= 64 /\ size (Store.acc 30773%num y)= 64 /\
   RFJointIRQStep.input i f x y /\
   bit i (Store.acc 76944%num x)=old /\
   (forall k,bit i (Store.acc (port k) y)=old) /\
   (Store.acc 26367%num y=zeros 5 ->Store.acc 30773%num y=zeros 64)) ->
 switched b i x y old.
Proof.
 move=> N Other Fetch A B Same Clear Quiet Sel.
 have [L R0]:=routed b x y f Fetch A B Same Clear Quiet.
 rewrite /switched L R0 /CSRPortGuardRoute.CSRPortGuardRoute.slot.
 case Hit:(selects y (address b));last by case:(writes x);case:(permit f y).
 have [W [P [Op [Imm [Left [Right [Reg [Old [Reads Zero]]]]]]]]]:=Sel Hit.
 have Consumed:RFJointIRQStep.consumed i f x y.
 { unfold RFJointIRQStep.consumed. destruct f;try exact Logic.I;rewrite Old;exact (Logic.eq_sym (Reads _)). }
 have Eq:=RFJointIRQStep.request_agrees i f x y Op Imm Left Right Reg Consumed.
 rewrite W P. change (bit i (data (ex_request x))=
    update (pulse (checked_bit b i) (if asks f y then Some (Software (CSRPortOpcode.CSRPortOpcode.drive f y)) else None)) old).
 rewrite (request_bit _ _ N) Eq.
 case Ask:(asks f y).
 - cbn [pulse]. by rewrite (changed b i _ N Other).
 exact (RFJointIRQDispatch.zero_request f y i old N Zero Reads Ask).
Qed.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Notation Gaddr:=CSRPortGuardMasks.CSRPortGuardMasks.addr.
Local Notation Gmask:=CSRPortGuardMasks.CSRPortGuardMasks.readable.
Local Notation Graw:=CSRPortPhysical.CSRPortPhysical.raw.
Local Notation Grow:=CSRPortGuardMasks.CSRPortGuardMasks.row.
Local Notation inside:=CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Definition key (b:bool):=if b then CSRPortGuardMasks.CSRPortGuardMasks.VEC else CSRPortGuardMasks.CSRPortGuardMasks.EPC.
Definition location b:=Gaddr (key b).
Section Actual.
Context {choices init start xs final x past}
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs final (x::past)).
Lemma old b : read x (dut b)=core b past /\ read x (physical b)=spec b past.
Proof.
 have [prefix [prev [sample [v [Tail [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [[D [_ S0]] _]]]:=history b _ _ _ _ _ _ Init Tail.
 rewrite X /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm.
 have Carry: Store.acc (dut b) (lane_store v)=Store.acc (dut b) (C.next_registers st) /\
             Store.acc (physical b) (lane_store v)=Store.acc (physical b) (C.next_registers st).
 { destruct b.
   - have [U [_ V]]:=mtvec_carry v Eval st Root. exact (conj U V).
   have [U [_ V]]:=mepc_carry v Eval st Root. exact (conj U V). }
 rewrite (proj1 Carry) (proj2 Carry) D S0.
 exact (conj (Logic.eq_sym (canon _ (core_size b past))) (Logic.eq_sym (canon _ (spec_size b past)))).
Qed.
Theorem issued_old b: Store.acc 78898%num x=location b ->
 Store.acc 76944%num x=core b past.
Proof.
 move=> Addr. rewrite -(proj1 (old b)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 rewrite X in Addr |- *. unfold lane_store in Addr |- *.
 rewrite (CSRPortPlainRead.CSRPortPlainRead.actual Snap) /RFPortCSRBinding.CSRBinding.choice Addr.
 destruct b.
 - exact (CSRPortGuardMasks.CSRPortGuardMasks.dut Snap CSRPortGuardMasks.CSRPortGuardMasks.VEC).
 exact (CSRPortGuardMasks.CSRPortGuardMasks.dut Snap CSRPortGuardMasks.CSRPortGuardMasks.EPC).
Qed.
Theorem reported_old b i k: Store.acc 19671%num x=location b ->
 FixedCSRXLen.FixedCSRXLen.rv64 x -> NBitsDef.extract 2 2 (Store.acc 20533%num x)=[::true] ->
 i<64 -> i<>offset b -> bit i (Store.acc (port k) x)=bit i (spec b past).
Proof.
 move=> Addr Mode Cbit N Other.
 have /andP[On _]:=proj2 (regular_iff b i N) Other.
 have On':nth false (Gmask (key b)) i=true by destruct b.
 rewrite -(proj2 (old b)).
 have [prefix [prev [sample [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Key:location b \in FixedCSRPresence.FixedCSRPresence.keys by destruct b;vm_compute;reflexivity.
 rewrite -Addr in Key. rewrite X in Addr Mode Key Cbit |- *.
 unfold lane_store in Addr,Mode,Key,Cbit |- *.
 rewrite (CSRPortCompressedRead.CSRPortCompressedRead.actual Snap k Mode
   (CSRPortOldBank.CSRPortOldBank.member _ _ Key) Cbit) Addr /location
   /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old
   CSRPortGuardMasks.CSRPortGuardMasks.raw_field CSRPortGuardMasks.CSRPortGuardMasks.visible_mask.
 pose s:=C.current_values (view_state v).
 change (bit i (low 64 (norm (andB (zext 0 (low 64 (low 64 (Store.acc
    (Graw (Grow (key b))) s)))) (zext 0 (Gmask (key b))))))=bit i (read s (physical b))).
 rewrite !zext0 (CSRPortPhysical.CSRPortPhysical.current Snap (Grow (key b))) /bit (inside _ _ _ N).
 rewrite /norm dut_fit_uint_low (inside _ _ _ N) RFJointScoreBits.nth_and On' andbT !(inside _ _ _ N).
 by destruct b.
Qed.
End Actual.
Definition covered b i ss:=bit i (core b (behead (behead ss)))=bit i (visible b ss).
Lemma previous_bits b i choices init start xs final y w x past inputs result rest:
 generated_lo_run choices inputs=Some result ->samples inputs=xs++rest ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 Store.acc 78898%num x=location b ->Store.acc 19671%num y=location b ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> NBitsDef.extract 2 2 (Store.acc 20533%num y)=[::true] ->
 i<64 -> i<>offset b ->covered b i (w::x::past) ->
 bit i (Store.acc 76944%num x)=bit i (core b past) /\
 forall k,bit i (Store.acc (port k) y)=bit i (core b past).
Proof.
 move=> Run At Init Log D Y Mode Cbit N Other Earlier.
 have [p [s [a [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [v [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 split;first by rewrite (issued_old Init Prior b D).
 move=> k. rewrite (reported_old Init Log b i k Y Mode Cbit N Other).
 have Warm:=RFJointIRQPrior.warm Run At Log.
 change (bit i (retire b w (spec b (x::past)))=bit i (core b past)).
 rewrite /retire Warm. exact (Logic.eq_sym Earlier).
Qed.

Local Notation denied_guard:=CSRPortLegalBits.CSRPortLegalBits.denied.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation both:=CSRPortSyncEvents.CSRPortSyncEvents.both.
Local Notation fetch:=CSRPortTransactionSlim.CSRPortTransactionSlim.fetched.
Local Notation packet:=CSRPortTransactionSlim.CSRPortTransactionSlim.packet.
Definition compressed y:=(NBitsDef.extract 2 2 (Store.acc 20533%num y)=[::true]).
Lemma supports b:location b=from_nat 12 (address b) /\
 CSRPortPermission.CSRPortPermission.writable (address b) /\
 CSRPortPlainEnable.CSRPortPlainEnable.ordinary (address b) /\
 List.In (address b) CSRPortSyncCells.CSRPortSyncCells.addresses.
Proof.
 split;first by destruct b. split;first by destruct b;vm_compute;reflexivity.
 split;first by destruct b;vm_compute;reflexivity.
 destruct b;unfold CSRPortSyncCells.CSRPortSyncCells.addresses;
  cbn [address List.In];tauto.
Qed.
Lemma equal_cmd b i q:i<64 ->i<>offset b ->local_bit i q=checked_bit b i q.
Proof.
 move=> N Other. destruct q as [r|pc];last reflexivity.
 rewrite (changed b i _ N Other) -(request_bit _ _ N). reflexivity.
Qed.
Section Runtime.
Context {choices inputs result init start xs final rest y w x past}
 (Run:generated_lo_run choices inputs=Some result)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (At:samples inputs=xs++rest)
 (Log:RFObservation.logged choices start xs final (y::w::x::past)).
Lemma misa:compressed y.
Proof.
 have High:=RFJointMode.startup _ _ _ Run. rewrite At in High.
 have H:RFJointMode.high xs by destruct xs;[exact Logic.I|exact High].
 have [p [prev [i [u [Tail [Y [Span Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Saved:CSRPortMisaStep.CSRPortMisaStep.saved CSRPortIRQPorts.CSRPortIRQPorts.misa_reset prev.
 { have T:=fun H0=>proj2 (RFJointMode.history _ _ _ _ _ _ Init Tail H0).
   rewrite Span in H. destruct p as [|hd tl].
   - have Bad:=proj2 (T Logic.I). discriminate Bad.
   exact (T H). }
 have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Saved Eval) _ (view_root u).
 by rewrite /compressed Y /lane_store Hist.
Qed.
Lemma event_step b i:i<64 ->i<>offset b ->both (Some x) y ->
 switched b i x y (bit i (core b past)).
Proof.
 move=> N Other [_ [E [V _]]].
 have Corr:corresponds (Some x) (dut b) (target b) (Store.acc (RFJointGuardOrigin.raw b) y)
   (issued b) (reported b y) by destruct b;[exact V|exact E].
 case:Corr=>[[Same _]|[a [r [Eq [W [Silent [_ No]]]]]]].
 - change (issued b x=reported b y) in Same.
   rewrite /switched Same. case:(reported b y)=>[q|];last reflexivity.
   cbn [pulse]. by rewrite (equal_cmd _ _ _ N Other).
 have Ex:=Some_inj Eq. subst a.
 have [p [st [j [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [k [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have Held:=proj1 (old Init Prior b).
 have K:=CSRPortSilent.CSRPortSilent.silent_data (Store.acc (dut b) x) r Silent.
 change (data r=read x (dut b)) in K.
 rewrite /switched W No. change (bit i (data r)=bit i (core b past)). by rewrite K Held.
Qed.
Lemma accepted accept (Valid:RFJoint.proved accept) b i f:
 i<64 ->i<>offset b ->fetch f y ->packet f x ->
 CSRPortPlainFrame.CSRPortPlainFrame.frame x y ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y ->denied_guard y=false ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 active x 77895%num=false ->active y 19315%num=false ->
 covered b i (w::x::past) ->switched b i x y (bit i (core b past)).
Proof.
 move=> N Other Fetch Packet Frame [Same [Len Width]] Priv Good Mode Earlier Clear Quiet Short.
 refine (ordinary b i x y f _ N Other Fetch Width Len Same Clear Quiet _).
 move=> Hit. have [Num [Writable [Ord _]]]:=supports b.
 have Addr:=CSRPortIRQRoute.CSRPortIRQRoute.selected_address _ _ Len Hit.
 have Loc:Store.acc 19671%num y=location b by rewrite Num.
 have D:Store.acc 78898%num x=location b by rewrite Same.
 have [Old Reads]:=previous_bits _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run At Init Log D Loc Mode misa N Other Short.
 have [ValidX [Flush [Reset [Unit [WidthP [_ [_ [Zero _]]]]]]]]:=Frame.
 have [p [s [j [u [Before [Y [_ EvY]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [m [Prior [W _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have FY:=Fetch. rewrite Y in FY.
 have Y0:=RFJointIRQStep.actions u EvY.
 have [_ [_ [Imm _]]]:=CSRPortTransactionSlim.CSRPortTransactionSlim.align v m u f Y0 FY.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [_ [Left Op]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
 have [En _]:=CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
 change (Store.acc 76037%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Op.
 change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
 fold (lane_store v) in En. rewrite -X in Left Op En. rewrite -Y -X in Imm. rewrite -Y in Y0.
 have Tag:Store.acc 76037%num x=from_nat 7 (f3 f) by rewrite Op (proj2 Packet);destruct f.
 have L:size (Store.acc 76039%num x)= 64 by rewrite Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low size_low.
 have R0:size (Store.acc 30773%num y)= 64.
 { rewrite (proj1 (proj2 Y0)) /data. exact (CSRPortArithmetic.CSRPortArithmetic.width _). }
 have Src:=RFJointIRQOrigin.operand_source Run Init At Log f Fetch Packet.
 have Reg:=RFJointIRQStep.register_bit Log accept Valid init i f Init Earlier Src.
 refine (conj _ (conj _ (conj Tag (conj Imm (conj L (conj R0 (conj Reg (conj Old (conj Reads Zero))))))))).
 - have Legal:CSRPortPlainEnable.CSRPortPlainEnable.privileged x (address b).
   { split;first exact WidthP. unfold CSRPortLegalBits.CSRPortLegalBits.privilege_prior in Priv.
     rewrite Priv -Addr. exact Good. }
   have Armed:=CSRPortPlainEnable.CSRPortPlainEnable.legal x _ f
    (conj ValidX (conj Flush Reset)) Legal Ord Unit Tag (Logic.eq_trans Same Addr).
   have Data:=proj1 (RFJointIRQStep.actions v EvX). rewrite -X in Data.
   have Ctrl:Store.acc 79019%num x=CSRPortIssueEnable.CSRPortIssueEnable.control x by rewrite En Data.
   by rewrite /CSRPortIRQRoute.CSRPortIRQRoute.writing /CSRPortData.CSRPortData.active Reset Ctrl Armed.
 rewrite Y in Addr Good |- *.
 by rewrite (CSRPortPermission.CSRPortPermission.access (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u) f _ Writable Addr) Good.
Qed.

Theorem dispatch accept (Valid:RFJoint.proved accept) b i:
 i<64 ->i<>offset b ->RFJointIRQOrigin.decoded accept y w x past ->ctrl x y ->
 covered b i (w::x::past) ->switched b i x y (bit i (core b past)).
Proof.
 move=> N Other [Inactive Enabled] Control Short.
 have [p [s [a [u [Before [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [t [c [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
 have [z [r [k [v [Tail [X [_ EvX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - apply (event_step b i N Other).
   have Idle:=Inactive Off. rewrite X in Idle Control |- *. rewrite Y in Off Control |- *.
   exact (CSRPortSyncEvents.CSRPortSyncEvents.on_event SV SU Idle
      (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off) (proj1 Control)).
 have [Packet [Frame [Aligned [Priv Allowed]]]]:=Enabled f Fetch.
 case:(CSRPortSyncCells.CSRPortSyncCells.decide y)=>[Sel|Outside].
 - case Bad:(denied_guard y).
   + apply (event_step b i N Other). rewrite X Y in Aligned Frame Priv Control |- *.
     rewrite Y in Fetch Bad.
     exact (CSRPortSyncControl.CSRPortSyncControl.refuse SV SU f (RFJointIRQStep.actions v EvX)
       Fetch Aligned Frame Priv Bad Control).
   have [Mode Earlier]:=Allowed Bad.
   have [Clear Quiet]:=proj2 Control f Fetch (CSRPortSyncControl.CSRPortSyncControl.legal y f Sel
     (proj1 (proj2 Aligned)) Bad).
   exact (accepted accept Valid b i f N Other Fetch Packet Frame Aligned Priv Bad Mode Earlier
     Clear (Quiet (proj1 Fetch)) Short).
 apply (event_step b i N Other).
 rewrite X Y in Aligned Control |- *. rewrite Y in Fetch Outside.
 exact (CSRPortSyncControl.CSRPortSyncControl.remote SV SU f Fetch Aligned Control Outside).
Qed.
Theorem step accept (Valid:RFJoint.proved accept) b i:
 i<64 ->i<>offset b ->RFJointIRQOrigin.decoded accept y w x past ->ctrl x y ->
 covered b i (w::x::past) ->covered b i (y::w::x::past).
Proof.
 move=> N Other Dec Control Short.
 have Agree:=dispatch accept Valid b i N Other Dec Control Short.
 have Warm:=RFJointIRQPrior.warm Run At Log.
 have Eq:bit i (core b past)=bit i (spec b (w::x::past)).
 { change (bit i (core b past)=bit i (retire b w (spec b (x::past)))).
   rewrite /retire Warm. exact Short. }
 change (bit i (execute b x (core b past))=bit i (report b y (spec b (w::x::past)))).
 rewrite /bit /execute /report (from_spec b _ _ _ N). unfold bit in Eq. rewrite -Eq.
 case Reset:(CSRPortTrapLogic.CSRPortTrapLogic.reset x);last by rewrite (from_dut _ _ _ _ N).
 have Empty:=RFJointIRQStep.initial_ex Run At Log Reset.
 have NoneHere:issued b x=None.
 { destruct b.
   - change (CSRPortGuardIntent.Instructions.mtvec_issue x=None).
     by rewrite /CSRPortGuardIntent.Instructions.mtvec_issue Reset.
   change (CSRPortGuardIntent.Instructions.mepc_issue x=None).
   by rewrite /CSRPortGuardIntent.Instructions.mepc_issue Reset. }
 rewrite /switched NoneHere Empty in Agree. rewrite Empty. exact Agree.
Qed.
End Runtime.
Section Cold.
Context {choices init start}
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start).
Lemma idle b xs states y stores:
 RFObservation.logged choices start xs states (y::stores) ->size (y::stores)<3 ->reported b y=None.
Proof.
 move=> Log Few.
 have Cold:=RFJointIRQInduction.idle Init _ _ _ Log Few.
 have [p [prev [j [v [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Off:active y 11610%num=false.
 { rewrite Y /lane_store /active.
   case L:(is_zero (Store.acc 11610%num (C.current_values (view_state v))));first reflexivity.
   have High:=EventPortCommit.EventPortCommit.from_reference Snap L.
   by rewrite (Cold _ (S.root Snap)) in High. }
 destruct b.
 - change (CSRPortActiveTrap.ActiveGuard.mtvec_enabled y (active y 11610%num)=None).
   by rewrite Off.
 change (CSRPortActiveTrap.ActiveGuard.mepc_enabled y (active y 11610%num)=None).
 by rewrite Off.
Qed.
Lemma no_report b a z:reported b a=None ->size z= 64 ->report b a z=z.
Proof. move=> Q Len. rewrite /report Q. exact (Logic.eq_sym (canon z Len)). Qed.
Lemma cold b i xs states stores:
 RFObservation.logged choices start xs states stores ->size stores<3 ->covered b i stores.
Proof.
 move=> Log Few. destruct stores as [|y [|w [|x rest]]];last discriminate Few;first reflexivity.
 - change (bit i (zeros 64)=bit i (report b y (zeros 64))).
   by rewrite (no_report b _ (zeros 64) (idle b _ _ _ _ Log Few) Logic.eq_refl).
 have [p [prev [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (bit i (zeros 64)=bit i (report b y (spec b [::w]))).
 rewrite (no_report b _ (spec b [::w]) (idle b _ _ _ _ Log Few) (spec_size _ _)).
 change (bit i (zeros 64)=bit i (retire b w (zeros 64))).
 rewrite /retire (no_report b _ (zeros 64) (idle b _ _ _ _ Tail Logic.eq_refl) Logic.eq_refl).
 by case:(active w 10444%num).
Qed.
End Cold.

Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation flags:=EventPortSources.EventPortSources.physical.
Local Notation select6:=CSRPortDelegation.CSRPortDelegation.bit6.
Local Notation taken:=CSRPortDelegation.CSRPortDelegation.test.
Definition delegated x y:=
 Store.acc 19164%num y<>[::true;true] ->
 select6 (flags y) (norm (Store.acc 76591%num x))=select6 (flags y) (Store.acc 21023%num y).
Definition needed (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y:=
 active y 11610%num=true ->active y 19315%num=true ->delegated x y.
Lemma machine m a:taken (select6 m a) [::true;true]=false.
Proof.
 have W:size (select6 m a)= 1 by rewrite /CSRPortDelegation.CSRPortDelegation.bit6 fit_uint_low size_low.
 case:(select6 m a) W=>[|b [|c tail]];try discriminate. by destruct b.
Qed.
Lemma destination {choices p q states st te states' st' te'}
 (v:S.snapshot choices p states st te) (u:S.snapshot choices q states' st' te'):
 let x:=C.current_values st in let y:=C.current_values st' in
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y ->
 Store.acc 77856%num x=[::false] ->active y 11610%num=true ->
 Store.acc 76658%num x=Store.acc 19164%num y ->delegated x y ->
 active x 77999%num=active y 19320%num.
Proof.
 move=> x y Align Quiet Live Mode Sel.
 have [m [Bits [_ Cause]]]:=proj1 Align Live.
 rewrite (CSRPortDelegation.CSRPortDelegation.dut v m Bits Quiet)
   (CSRPortDelegation.CSRPortDelegation.spec u _ (EventPortSources.EventPortSources.actual_flags u))
   CSRPortDelegation.CSRPortDelegation.shifts.
 fold x y. rewrite Mode.
 have Key:forall word,select6 m word=select6 (flags y) word.
 { move=> word. by rewrite /CSRPortDelegation.CSRPortDelegation.bit6 Cause. }
 rewrite Key.
 case:(boolP (Store.acc 19164%num y==[::true;true]))=>[/eqP ->|Other].
 - by rewrite !machine.
 by rewrite (Sel (fun E=>negP Other (introT eqP E))).
Qed.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).
Hypothesis PC:windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Hypothesis Delegation:windows choices inputs needed.
Lemma control:windows choices inputs (fun _ _ _ _ _ x y=>ctrl x y).
Proof.
 move=> start prefix a j k rest older s0 s1 s2 v w u Init Split Exec EX Mid WB.
 pose x:=lane_store v. pose y:=lane_store u.
 have Align:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Events
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Warm [_ [_ [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
   _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Active NoIRQ]:=Trap Align.
 have XL:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Prev:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Mode:=Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB Prev.
 have D:=Delegation _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Match:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.match_pc _ _ PC
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (ctrl x y).
 split.
 - case Live:(active y 11610%num);last first.
   { left. split;first by rewrite Active Live. by rewrite Live. }
   case Fault:(active y 19315%num);last first.
   { left. split;first by rewrite Active Fault andbF. exact (fun _=>Fault). }
   right. split;first exact (Warm Live). split;first exact Live.
   have Same:=destination SV SU Align (NoIRQ Live) Live (Mode Live) (D Live Fault).
   have Sel:=Logic.eq_trans Same (CSRPortEventSignal.CSRPortEventSignal.delegated y (XL Live Fault)).
   have Actual:active x 77895%num=true by rewrite Active Live Fault.
   have Raised:=Logic.eq_trans (Logic.eq_sym Decision) Fault.
   exact (conj (proj1 Align Live) (conj (NoIRQ Live) (conj Actual
      (conj Raised (conj Sel (conj (XL Live Fault) (Match Live Fault))))))).
 move=> f Fetch Allowed.
 have Good:active y 19315%num=false:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch Allowed.
 split;first by rewrite Active Good andbF. exact (fun _=>Good).
Qed.
Lemma inductive_bit b i start:ProtocolRun.initial_run choices inputs start ->
 i<64 ->i<>offset b ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->covered b i stores.
Proof.
 move=> Init N Other. elim=>[|y stores IH] xs final rest Log At;first reflexivity.
 destruct stores as [|w [|x past]].
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 have [p [prev [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Prior:=IH p prev (a::rest) Before Split.
 have Decode:=RFJointIRQClosure.actual choices inputs result accept Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have Ctrl:ctrl x y.
 { have [pre [s [r [s0 [m [s1 [k [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
   subst x w y. exact (control _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu). }
 exact (step Run Init At Log _ Valid b i N Other Decode Ctrl Prior).
Qed.
Definition only_mask b :=
 forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 protected_bit b stores.
Theorem reduce b:
 CheckerRows.CheckerRows.property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->only_mask b.
Proof.
 refine (iff_trans (run_iff b _ _ _ Run) _).
 split;move=> Rows start stores state Init Log Root On.
 - exact (necessary b stores (Rows start stores state Init Log Root On)).
 move=> i N.
 apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 case:(boolP (i==offset b))=>[/eqP ->|Other].
 - have Last:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
     (Rows start stores state Init Log Root On).
   rewrite Last. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
 rewrite -(dut_bit _ _ _ N) -(ref_output _ _ _ N).
 exact (inductive_bit b i start Init N (fun E=>negP Other (introT eqP E))
     _ _ _ [::] Log (Logic.eq_sym (cats0 _))).
Qed.
Theorem mepc:
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->only_mask false.
Proof. exact (reduce false). Qed.
Theorem mtvec:
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->only_mask true.
Proof. exact (reduce true). Qed.
End Reduction.
End RFJointGuardSwitch.
Definition guard_switch_audit :=
 (@RFJointGuardSwitch.ordinary,
  @RFJointGuardSwitch.previous_bits,
  @RFJointGuardSwitch.dispatch,
  @RFJointGuardSwitch.step,
  @RFJointGuardSwitch.cold,
  @RFJointGuardSwitch.control,
  @RFJointGuardSwitch.inductive_bit,
  @RFJointGuardSwitch.reduce,
  @RFJointGuardSwitch.mepc,
  @RFJointGuardSwitch.mtvec).
Print Assumptions guard_switch_audit.

