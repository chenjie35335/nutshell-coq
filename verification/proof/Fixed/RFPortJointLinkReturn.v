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
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
From NutProof Require DUTImmediatePayloadFormats Word32SignExtensionFacts SignedWordQuotientAgreement.
From NutProof Require Import LoRFInitializationFacts.
From NutFixed Require Import RFPortCapture RFPortCommit RFPortJointUnitRegister RFPortJointUnitCapture RFPortJointLaneHistory RFPortJointUnitRange RFPortCompare RFPortLink
 RFPortLoadReference RFPortLoadReferenceShift FixedCSRReadResult FixedCSRCommon FixedCSRReadPorts
 FixedCSRPrefixWires FixedCSRPrefixTypes FixedCSRPresence FixedCSRXLen CSRPortCompressedRead CSRPortResetRun EventPortCommit
 RFPortCLUIReference RFPortDivUnsigned RFPortDivUnsignedWord RFPortMulMoreBindings RFPortShiftRef RFPortSignedReferenceSelect RFPortSignedRemainderSelect RFPortSignedWordReference RFPortWordReference.
From NutProof Require SLLWArithmeticFacts SRLWArithmeticFacts SRAWArithmeticFacts.
From NutFixed Require Import RFPortALU RFPortLogical RFPortShiftDUT RFPortWordDUT RFPortSub RFPortLoadRoute
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMul RFPortJointCSRDUT RFPortCSRVisible
 CheckerSnapshot CheckerWiring RFPortLoadEffects.
From NutFixed Require Import RFPortJointEffects RFPortJointReads RFPortJointCompressed RFPortJointWordReads
 RFPortJointRouted RFPortJointOperands RFPortRS2Bank CSRPortRS1Bank RFPortJointWindow RFPortJointActive
 RFPortJointHistory RFPortJointLastRead RFPortJointCycle RFPortJointDynamic RFPortIMC.
From NutFixed Require Import RFPortJointCSRReturn RFPortJointLoadReturn RFPortJointRetiredMDU RFPortJointIssuePayload RFPortJointSourceValues
 RFPortJointPC RFPortJointPCEX RFPortJointJumpWidth RFPortJointJumpOutput RFPortJointJumpKind
 RFPortJointSignatureOne RFPortJointSignatureBits RFPortJointSignatureMask RFPortJointSignature RFPortJointDestination
 RFPortJointEnableOrigin RFPortJointWriteAtEX RFPortJointWBEnable RFPortCSRHistory RFPortProduct CSRPortModeTime CSRPortData.
Module RFJointLinkReturn.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointEffects RFJointSignature.
Local Notation links:=RFJointJumpKind.outputs.
Local Notation wide:=RFJointJumpKind.wide.
Local Notation pattern:=RFJointSignatureMask.pattern.
Local Notation dut:=RFJointCSRReturn.dut.
Local Notation spec:=RFJointCSRReturn.spec.
Definition skip k:=if sink k \in links then ~~pattern k (from_nat 32 19) else true.
Lemma non_nop:all skip columns.
Proof. vm_compute;reflexivity. Qed.
Lemma alu:chain S.table S.base CheckerWiring.regs 7 76115%num 8366%num [::23469].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes columns.
Definition stride (b:bool):=if b then from_nat 3 4 else from_nat 2 2.
Definition plus pc b:=low 64 (LoFirrtl.addB_ext pc (stride b)).
Lemma remove_delta (x y z m:Z):m<>0%Z -> ((x+z) mod m=(y+z) mod m)%Z ->(x mod m=y mod m)%Z.
Proof.
 move=> M E. have Same:=f_equal (fun v=>(v + -z) mod m)%Z E.
 rewrite !Z.add_mod_idemp_l in Same;try exact M.
 replace (x+z+ -z)%Z with x in Same by lia.
 replace (y+z+ -z)%Z with y in Same by lia. exact Same.
Qed.
Lemma cancel a b t:plus a t=plus b t -> low 64 a=low 64 b.
Proof.
 move=> Hit. have E:=f_equal to_Zpos Hit.
 rewrite /plus -!(to_Zpos_mod_pow2 _ 64) !LoFirrtl.to_Zpos_addB_ext in E.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(to_Zpos_mod_pow2 _ 64). eapply remove_delta;last exact E. discriminate.
Qed.
Lemma target cfg s rows k:RFEffect.winner cfg s rows=Some k ->
 exists r,List.In r rows /\ row_data r=k /\ RFJointDestination.active s r.
Proof.
 elim:rows=>[|r tail IH];first discriminate.
 cbn [RFEffect.winner]. case E:(row_active cfg s r).
 - move=> Hit. move/andP:E=>[Active _]. exists r. exact (conj (or_introl Logic.eq_refl) (conj (Some_inj Hit) Active)).
 move=> Hit. have [r0 [In Rest]]:=IH Hit. exists r0. exact (conj (or_intror In) Rest).
Qed.
Lemma valid e u k:selected e u=Some k -> is_zero (Store.acc 11610%num u)=false.
Proof. unfold selected. case:(is_zero _);first discriminate. reflexivity. Qed.
Lemma instruction {choices phase states st te} (snap:S.snapshot choices phase states st te) e k:
 let u:=C.current_values st in selected e u=Some k -> k \in links ->
 Store.acc 19145%num u<>from_nat 32 19 /\ extract 1 0 (Store.acc 19145%num u)=[::wide k;true].
Proof.
 move=> u Sel Row. have Live:=valid _ _ _ Sel. rewrite /selected Live in Sel.
 have [r [In [Id A]]]:=target _ _ _ _ Sel.
 have [col [K [D G]]]:=RFJointSignatureOne.cause r In A.
 have Pat:=RFJointSignatureMask.from_gate snap col K G.
 have Bits:=N.all_list_member _ _ _ _ RFJointJumpKind.encoding K.
 have Ex:=N.all_list_member _ _ _ _ non_nop K.
 rewrite -Id D in Row |- *. rewrite /RFJointJumpKind.pattern_ok Row in Bits. rewrite /skip Row in Ex.
 split;last exact (RFJointSignatureBits.field col 1 0 _ _ Logic.eq_refl Bits Pat).
 move=> Eq. unfold u in Eq. rewrite Eq in Pat. exact (negP Ex Pat).
Qed.
Lemma link_book k y:k \in links ->compute book k y=low 64 (plus (Store.acc 19147%num y) (wide k)).
Proof.
 rewrite /RFJointJumpKind.outputs !in_cons in_nil.
 move/orP=>[/eqP->|/orP[/eqP->|/orP[/eqP->|Bad]]];try discriminate;reflexivity.
Qed.
Definition origin older:=if RFCSRIssue.issued older is Some issue then
 RFLinkPC.pc_sign_extension39 (C.fit (Fuint 39) (Store.acc 8977%num issue)) else zeros 64.
Definition prior past:=if RFJointPC.cursor past is Some pc then C.fit (Fuint 64) pc else zeros 64.
Definition paired e u w tail:=if tail is x::older then
 if selected e u is Some k then (k \in links) && wrote (index e) w &&
 (C.fit (Fuint 3) (Store.acc 8367%num x)==from_nat 3 0) &&
 (extract 4 4 (Store.acc 76115%num x)==[::true]) else false else false.
Definition same w tail:=if tail is x::older then origin older=prior (w::tail) else True.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma cursor past:forall u xs rest final,samples inputs=xs++rest ->logged choices start xs final (u::past) ->
 exists pc,RFJointPC.cursor (u::past)=Some pc.
Proof.
 induction past as [|w tail IH];move=> u xs rest final Seq Log;
 have [p [prev [j [v [Tail [Eq [Shape Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log;
 have Cut:samples inputs=p++j::rest by rewrite Seq Shape cat_rcons.
 - have Cold:=proj2 (CSRPortModeTime.CSRPortModeTime.sampled v p rest Run Cut Eval).
   have Empty:(size p==0) by rewrite (RFJointPC.length _ _ _ _ _ Tail). rewrite Empty in Cold.
   have Reset:is_zero (Store.acc 10444%num (lane_store v))=false:=negbTE Cold.
   rewrite Eq. cbn [RFJointPC.cursor]. rewrite Reset. eexists;reflexivity.
 have [pc Old]:=IH _ _ _ _ Cut Tail.
 cbn [RFJointPC.cursor] in Old |- *. rewrite Old. case:(is_zero _);eexists;reflexivity.
Qed.
Lemma previous xs rest final u w tail:samples inputs=xs++rest -> logged choices start xs final (u::w::tail) ->
 Store.acc 19147%num u=prior (w::tail).
Proof.
 move=> Seq Log. have [p [prev [j [v [Tail [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [pc Earlier]:=cursor _ _ _ (j::rest) _ ltac:(by rewrite Seq Shape cat_rcons) Tail.
 rewrite /prior Earlier. exact (RFJointPC.reference _ _ _ _ _ _ _ Log Earlier).
Qed.
Lemma saved xs final x older:logged choices start xs final (x::older) ->
 is_zero (Store.acc 8363%num x)=false ->
 RFLinkPC.pc_sign_extension39 (Store.acc 76112%num x)=origin older.
Proof.
 move=> Log On. have [p [prev [i [v [Tail [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in On. have [issue Pick]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Tail On.
 have Track:=RFJointPCEX.history _ _ _ _ Pick _ _ _ _ _ v Tail.
 have EX:=path_value (RFStorage.snapshot v) _ _ _ _ RFJointPC.ex_path.
 unfold lane_store in Track. rewrite Track fit_idempotent in EX.
 rewrite Eq /origin Pick /lane_store EX. reflexivity.
Qed.
Lemma unique_delta (past:seq Store.t) older b:
 plus (origin older) b=plus (prior past) b <->origin older=prior past.
Proof.
 split;last by move=> ->. move/cancel. unfold origin,prior.
 case:(RFCSRIssue.issued older)=>[x|];case:(RFJointPC.cursor past)=>[pc|];
 rewrite /RFLinkPC.pc_sign_extension39 ?fit_uint_low ?(low_low _ (leqnn 64));exact (fun E=>E).
Qed.
Lemma jump {phase prev i final} (v:edge_view choices phase prev i final) b:
 let x:=lane_store v in
 RFALU.alu_result x -> extract 4 4 (Store.acc 76115%num x)=[::true] ->
 Store.acc 80960%num x=[::b] ->
 alu_value x=plus (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num x)) b.
Proof.
 move=> x A Bit Width.
 have Wire:=path_value (RFStorage.snapshot v) _ _ _ _ RFLogical.route.
 change (Store.acc 8860%num x=C.fit (Fuint 64) (Store.acc 76393%num x)) in Wire.
 have Tag:=path_value (RFStorage.snapshot v) _ _ _ _ alu.
 change (Store.acc 76115%num x=C.fit (Fuint 7) (Store.acc 8366%num x)) in Tag.
 have W:size (Store.acc 76115%num x)=7 by rewrite Tag fit_uint_low size_low.
 have Code:=from_nat_to_nat (Store.acc 76115%num x). rewrite W in Code.
 have Op:=Logic.eq_sym Code. rewrite Op in Bit.
 have Out:Store.acc 76393%num x=plus (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num x)) b.
 { destruct b;[exact (RFJointJumpOutput.wide v _ Bit Op Width)|exact (RFJointJumpOutput.short v _ Bit Op Width)]. }
 have A0:=alu_source v A.
 change (C.fit (Fuint 64) (Store.acc 8860%num x)=alu_value x) in A0.
 rewrite -A0 Wire Out fit_idempotent fit_uint_low /plus (low_low _ (leqnn 64)). reflexivity.
Qed.
Lemma pair xs rest final e u w tail:samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 paired e u w tail ->(dut e w tail=Some (spec e u w tail) <->same w tail).
Proof.
 move=> Seq Log P. destruct tail as [|x older];first discriminate.
 unfold paired in P. case Sel:(selected e u)=>[k|] in P;last discriminate.
 have /andP[/andP[/andP[Row Write] /eqP Unit] /eqP Bit]:=P.
 rewrite -(RFJointCSRReturn.on_write _ _ _ Init _ _ e _ _ _ Log)
   -(RFJointCSRReturn.spec_value _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointLoadReturn.physical_value _ _ _ Init _ _ e _ _ _ Log)
   -(RFJointLoadReturn.reference_value _ _ _ Init _ _ e _ _ _ Log)
   (RFJointRetiredMDU.actual _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointIssuePayload.actual _ _ _ Init _ _ e _ _ _ Log).
 rewrite /RFJointSourceValues.r_winner Sel (RFJointSourceValues.decoded _ _ _ _ _ _ _ Init Log)
    (link_book _ _ Row) /plus (low_low _ (leqnn 64)) (previous _ _ _ _ _ _ Seq Log).
 have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
 have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
 have Live:=valid _ _ _ Sel. rewrite E2 in Sel Live.
 have [NZ Len]:=instruction (RFStorage.snapshot v2) _ _ Sel Row.
 have Width:=RFJointJumpWidth.actual v0 v1 v2 _ Live NZ Len.
 have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v0 v1 v2 Live.
 have [_ W0]:=RFJointWriteAtEX.actual v0 v1 v2 (index e) Live.
 have On:is_zero (Store.acc 8363%num x)=false.
 { rewrite E1 W0 /RFJointWriteAtEX.writes (RFJointWBEnable.enabled (RFStorage.snapshot v0)) in Write.
   rewrite E0. case H:(is_zero (Store.acc 8363%num (lane_store v0))) in Write |- *;last reflexivity.
   discriminate Write. }
 have PC:=saved _ _ _ _ T1 On.
 have A:=List.Forall_inv (RFALU.results _ _ _ _ _ T1).
 rewrite E0 in A Bit. have Jump:=jump v0 _ A Bit Width.
 rewrite -E0 in Jump Fire.
 rewrite /RFJointSourceValues.d_winner Write /captured. cbn [RFCommit.owner].
 rewrite Fire /computed Unit.
 change (Some (alu_value x)=Some (plus (prior (w::x::older)) (wide k)) <->origin older=prior (w::x::older)).
 rewrite Jump PC -(unique_delta _ _ (wide k)).
 split;[exact (fun H=>Some_inj H)|exact (fun H=>f_equal (@Some bits) H)].
Qed.
Definition request e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else if paired e u w tail then same w tail
 else if RFJointCSRReturn.paired e u w tail then RFJointCSRReturn.needed e u w tail
 else (~RFJointSourceValues.recognized e u w tail -> RFJointCSRReturn.needed e u w tail).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then request e u w tail (remaining e past) else True
 else True.
Lemma replay e:List.In e lanes ->forall stores xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointCSRReturn.remaining e stores <->remaining e stores).
Proof.
 move=> Member. elim=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointCSRReturn.request e u w tail (RFJointCSRReturn.remaining e (w::tail)) <->
   request e u w tail (remaining e (w::tail))).
 unfold request,RFJointCSRReturn.request.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 case P:(paired e u w tail);last reflexivity.
 refine (iff_trans _ (pair _ _ _ _ _ _ _ Seq Log P)).
 have Pair:=RFJointCSRReturn.pairing _ _ _ Init _ _ e _ _ _ Log.
 case:(RFJointCSRReturn.paired e u w tail);first exact (iff_sym Pair).
 split;last exact (fun Q _=>proj1 Pair Q).
 move=> H. case Good:(dut e w tail==Some (spec e u w tail));first exact (elimT eqP Good).
 apply (proj2 Pair). apply H. move=> R0.
 have Eq0:=RFJointCSRReturn.bypass _ _ _ Run _ Init _ _ _ _ _ _ _ Member Seq Log R0.
 by rewrite Eq0 eqxx in Good.
Qed.
End Run.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 CheckerRows.CheckerRows.enabled (CheckerWiring.target (path e)) choices (phase inputs) state ->remaining e stores.
Theorem exact e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->
 (property (CheckerWiring.target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run. refine (iff_trans (RFJointCSRReturn.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
End RFJointLinkReturn.
Definition link_return_audit:=(
 @RFJointLinkReturn.non_nop,
 @RFJointLinkReturn.alu,
 @RFJointLinkReturn.remove_delta,
 @RFJointLinkReturn.cancel,
 @RFJointLinkReturn.target,
 @RFJointLinkReturn.valid,
 @RFJointLinkReturn.instruction,
 @RFJointLinkReturn.link_book,
 @RFJointLinkReturn.cursor,
 @RFJointLinkReturn.previous,
 @RFJointLinkReturn.saved,
 @RFJointLinkReturn.unique_delta,
 @RFJointLinkReturn.jump,
 @RFJointLinkReturn.pair,
 @RFJointLinkReturn.replay,
 @RFJointLinkReturn.exact).
Print Assumptions link_return_audit.
