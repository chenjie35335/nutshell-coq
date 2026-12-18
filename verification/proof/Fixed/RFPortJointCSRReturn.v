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
From NutFixed Require Import RFPortJointLoadReturn RFPortJointRetiredMDU RFPortJointIssuePayload RFPortJointSourceValues RFPortJointMisa RFPortJointAccess RFPortJointCSRForm RFPortJointProjection RFPortJointBus
 CSRPortReferenceAddress CSRPortThreeView CSRPortIRQPorts CSRPortOldBank CSRPortData CSRPortOpcode
 RFPortJointEnableOrigin RFPortJointWriteAtEX RFPortJointWBEnable RFPortForwardIssue
 RFPortJointCounterBalance RFPortJointCounterDUT RFPortJointCounterArithmetic RFPortJointCounterReference RFPortJointCounterEdges RFPortJointCSRRead RFPortCSRDUT RFPortCSRBinding FixedCSRAliases FixedCSRBank FixedCSRRaw FixedCSRMaskValue FixedCSRConstants FixedCSRAllowed RFPortProduct.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRPlain CSRPortPlainRead CSRPortReadSources CSRPortAnchors CSRPortPhysical CSRPortUniform
 CSRPortViews CSRPortGuardMasks CSRPortIRQFields CSRPortIRQExposure ForwardNodes.
Module RFJointCSRPorts.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPlainRead.CSRPortPlainRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Inductive machine:=Ticks | Commits | Vendor | Architecture | Implementation | Hart.
Definition name m:=from_nat 12 (match m with Ticks=>2816|Commits=>2818|Vendor=>3857|Architecture=>3858|Implementation=>3859|Hart=>3860 end).
Definition id_d m:=match m with Ticks=>76656%num|Commits=>76652%num|Vendor=>76607%num|Architecture=>76605%num|Implementation=>76603%num|Hart=>76601%num end.
Definition id_r m:=match m with Ticks=>11327%num|Commits=>11325%num|Vendor=>11533%num|Architecture=>11531%num|Implementation=>11529%num|Hart=>11527%num end.
Definition id_m m:=match m with Ticks=>79375%num|Commits=>79359%num|Vendor=>79429%num|Architecture=>79477%num|Implementation=>79339%num|Hart=>79324%num end.
Definition width_m m:=match m with Vendor=>32|_=>64 end.
Definition machine_pick m:=D.lookup (name m) entries.
Lemma machine_masks m:hit (id_m m) full.
Proof. destruct m;vm_compute;reflexivity. Qed.
Lemma machine_entry m:match machine_pick m with
 | None=>False
 | Some r=>D.pw r = 64 /\ D.rw r = 64 /\ D.raw r=id_d m /\ D.mask r=Wire (id_m m)
 end.
Proof. destruct m;vm_compute;repeat split;reflexivity. Qed.
Lemma machine_visible m:FixedCSRMaskValue.FixedCSRMaskValue.lookup (name m)
 FixedCSRConstants.FixedCSRConstants.entries=ones 64.
Proof. destruct m;vm_compute;reflexivity. Qed.
Definition machine_history m s:=low 64 (low (width_m m) (Store.acc (id_r m) s)).
Definition index_m m:=match m with Ticks=>18|Commits=>17|Vendor=>174|Architecture=>173|Implementation=>172|Hart=>171 end.
Definition path_m m:=nth (FixedCSRAliases.FixedCSRAliases.Path 0%num 0%num 0%num 0)
 FixedCSRAliases.FixedCSRAliases.paths (index_m m).
Lemma certificate m:
 index_m m < size FixedCSRAliases.FixedCSRAliases.paths /\
 FixedCSRBank.FixedCSRBank.lookup (name m) (FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW)=
  Some (FixedCSRBank.FixedCSRBank.Wire (FixedCSRAliases.FixedCSRAliases.sink (path_m m))) /\
 FixedCSRAliases.FixedCSRAliases.register (path_m m)=id_r m /\
 FixedCSRAliases.FixedCSRAliases.width (path_m m)=width_m m.
Proof. destruct m;vm_compute;repeat split;reflexivity. Qed.
Inductive category:=Machine (m:machine) | Plain (k:port) | Uniform (k:CSRPortUniform.CSRPortUniform.port)
 | View (k:CSRPortViews.CSRPortViews.port) | Guard (k:CSRPortGuardMasks.CSRPortGuardMasks.port)
 | Interrupt (k:CSRPortIRQFields.CSRPortIRQFields.port).
Definition address c:=match c with
 | Machine m=>name m
 | Plain p=>from_nat 12 (number p)
 | Uniform p=>CSRPortUniform.CSRPortUniform.addr p
 | View p=>CSRPortViews.CSRPortViews.addr p
 | Guard p=>CSRPortGuardMasks.CSRPortGuardMasks.addr p
 | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.addr p end.
Definition rows:=[::Machine Ticks;Machine Commits;Machine Vendor;Machine Architecture;Machine Implementation;Machine Hart;Plain MScratch;Plain SScratch;Plain Config0;Plain Config1;Plain Addr3;Plain Addr2;Plain Addr1;Plain Addr0;
 Plain Config3;Plain Config2;Plain STVec;Plain SCounterEn;
 Uniform CSRPortUniform.CSRPortUniform.USatp;Uniform CSRPortUniform.CSRPortUniform.USepc;
 Uniform CSRPortUniform.CSRPortUniform.UScause;Uniform CSRPortUniform.CSRPortUniform.UMcause;
 Uniform CSRPortUniform.CSRPortUniform.UMcounteren;Uniform CSRPortUniform.CSRPortUniform.UMideleg;
 Uniform CSRPortUniform.CSRPortUniform.UMedeleg;Uniform CSRPortUniform.CSRPortUniform.UMstatus;
 Uniform CSRPortUniform.CSRPortUniform.UStval;Uniform CSRPortUniform.CSRPortUniform.UMtval;
 View CSRPortViews.CSRPortViews.Sstatus;View CSRPortViews.CSRPortViews.Sie;
 Guard CSRPortGuardMasks.CSRPortGuardMasks.EPC;Guard CSRPortGuardMasks.CSRPortGuardMasks.VEC;
 Interrupt CSRPortIRQFields.CSRPortIRQFields.ISA;Interrupt CSRPortIRQFields.CSRPortIRQFields.MIE;
 Interrupt CSRPortIRQFields.CSRPortIRQFields.SIP;Interrupt CSRPortIRQFields.CSRPortIRQFields.MIP].
Definition lookup a:=List.find (fun c=>a==address c) rows.
Lemma checked:size rows = 36 /\ uniq (map address rows) /\
 all (fun a=>(a \in FixedCSRPresence.FixedCSRPresence.keys) && (a \in map CSRDUT.code entries)) (map address rows).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition listed a:=if lookup a is Some _ then true else false.
Lemma unmatched:all (fun a=>listed a || (a \notin map D.code entries)) FixedCSRPresence.FixedCSRPresence.keys.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma found a k:lookup a=Some k ->a=address k.
Proof. move=> H. have [_ B]:=@List.find_some _ _ _ _ H. exact (elimT eqP B). Qed.
Local Notation read64:=CSRPortData.CSRPortData.read.
Local Notation core_id:=CSRPortPhysical.CSRPortPhysical.register.
Local Notation ref_id:=CSRPortPhysical.CSRPortPhysical.spec.
Definition left c s:=match c with
 | Machine m=>low 64 (Store.acc (id_d m) s)
 | Plain p=>read64 s (register p)
 | Uniform p=>read64 s (core_id (CSRPortUniform.CSRPortUniform.row p))
 | View p=>CSRPortViews.CSRPortViews.project p (read64 s (core_id (CSRPortViews.CSRPortViews.row p)))
 | Guard p=>read64 s (core_id (CSRPortGuardMasks.CSRPortGuardMasks.row p))
 | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.exposed p (read64 s (core_id (CSRPortIRQFields.CSRPortIRQFields.row p)))
 end.
Definition right c s:=match c with
 | Machine m=>machine_history m s
 | Plain p=>read64 s (CSRPortAnchors.CSRPortAnchors.spec p)
 | Uniform p=>read64 s (ref_id (CSRPortUniform.CSRPortUniform.row p))
 | View p=>CSRPortViews.CSRPortViews.project p (read64 s (ref_id (CSRPortViews.CSRPortViews.row p)))
 | Guard p=>low 64 (andB (read64 s (ref_id (CSRPortGuardMasks.CSRPortGuardMasks.row p))) (CSRPortGuardMasks.CSRPortGuardMasks.readable p))
 | Interrupt p=>CSRPortIRQFields.CSRPortIRQFields.project p (read64 s (ref_id (CSRPortIRQFields.CSRPortIRQFields.row p)))
 end.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma plain p:D.pick s (picked p)=read64 s (register p).
Proof.
 have [_ M]:=read snap _ _ (masks p) Logic.eq_refl.
 change (Store.acc (mask p) s = ones 64) in M.
 change (D.pick s (picked p) = C.fit (Fuint 64) (Store.acc (register p) s)).
 have Spec:=located p. case Eq:(picked p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = C.fit (Fuint 64) (Store.acc (register p) s)).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask.
 cbn [D.mw field_val]. rewrite M subnn !zext0 dut_fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64) = ones 64 by reflexivity. rewrite O.
 have Keep:=andB1 (low 64 (Store.acc (register p) s)). rewrite size_low in Keep. exact Keep.
Qed.
Lemma direct p:D.pick s (machine_pick p)=low 64 (Store.acc (id_d p) s).
Proof.
 have [_ M]:=read snap _ _ (machine_masks p) Logic.eq_refl.
 change (Store.acc (id_m p) s = ones 64) in M.

 have Spec:=machine_entry p. case Eq:(machine_pick p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = low 64 (Store.acc (id_d p) s)).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask.
 cbn [D.mw field_val]. rewrite M subnn !zext0 DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64) = ones 64 by reflexivity. rewrite O.
 have Keep:=andB1 (low 64 (Store.acc (id_d p) s)). rewrite size_low in Keep. exact Keep.
Qed.
Lemma dut c:CSRPortOldBank.CSRPortOldBank.old s (address c)=left c s.
Proof.
 destruct c as [p|p|p|p|p|p].
 - exact (direct p).
 - exact (plain p).
 - exact (CSRPortUniform.CSRPortUniform.dut snap p).
 - exact (CSRPortViews.CSRPortViews.dut snap p).
 - exact (CSRPortGuardMasks.CSRPortGuardMasks.dut snap p).
 exact (CSRPortIRQExposure.CSRPortIRQExposure.dut snap p).
Qed.
Lemma ref_value c:FixedCSRReadResult.FixedCSRReadResult.visible s (address c)=right c s.
Proof.
 destruct c as [p|p|p|p|p|p].
 - have [Bound [Raw [Id Width]]]:=certificate p.
   have V:=FixedCSRAliases.FixedCSRAliases.current snap (path_m p)
     (nth_list_member _ _ _ _ Bound).
   cbn [right address]. rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old Raw machine_visible FixedCSRPlain.FixedCSRPlain.unmask.
   cbn [FixedCSRBank.FixedCSRBank.pick FixedCSRBank.FixedCSRBank.field_val].
   by rewrite V Width Id (low_low _ (leqnn 64)).
 - have K:=FixedCSRPlain.FixedCSRPlain.value snap (CSRPortReadSources.CSRPortReadSources.slot p).
   rewrite CSRPortReadSources.CSRPortReadSources.address CSRPortReadSources.CSRPortReadSources.reg_id in K.
   cbn [right]. by rewrite /read64 /CSRPortData.CSRPortData.norm fit_uint_low.
 - exact (CSRPortUniform.CSRPortUniform.reference snap p).
 - exact (CSRPortViews.CSRPortViews.reference snap p).
 - cbn [right address]. rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old
     CSRPortGuardMasks.CSRPortGuardMasks.raw_field CSRPortGuardMasks.CSRPortGuardMasks.visible_mask.
   rewrite RFJointCSRRead.band. cbn [FixedCSRBank.FixedCSRBank.pick FixedCSRBank.FixedCSRBank.field_val].
   rewrite (CSRPortPhysical.CSRPortPhysical.current snap (CSRPortGuardMasks.CSRPortGuardMasks.row p)).
   by rewrite /read64 /CSRPortData.CSRPortData.norm !fit_uint_low !(low_low _ (leqnn 64)).
 exact (CSRPortIRQFields.CSRPortIRQFields.reference snap p).
Qed.
End Actual.
End RFJointCSRPorts.

Module RFJointCSRReturn.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointEffects FixedCSRCommon.FixedCSRCommon.
Local Notation gpr:=FixedCSRReadResult.FixedCSRReadResult.gpr.
Local Notation keys:=FixedCSRPresence.FixedCSRPresence.keys.
Local Notation slot:=FixedCSRAliases.FixedCSRAliases.path.
Local Notation registers:=FixedCSRAliases.FixedCSRAliases.paths.
Local Notation bitsize:=FixedCSRAliases.FixedCSRAliases.width.
Local Notation backing:=FixedCSRAliases.FixedCSRAliases.register.
Local Notation endpoint:=FixedCSRAliases.FixedCSRAliases.sink.
Local Notation column:=FixedCSRBank.FixedCSRBank.row.
Local Notation table_rows:=(FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW).
Local Notation field:=FixedCSRBank.FixedCSRBank.data.
Local Notation key:=FixedCSRBank.FixedCSRBank.tag.
Local Notation tag:=FixedCSRBank.FixedCSRBank.target.
Local Notation raw:=FixedCSRBank.FixedCSRBank.pick.
Local Notation lookup:=FixedCSRBank.FixedCSRBank.lookup.
Local Notation mask:=FixedCSRMaskValue.FixedCSRMaskValue.lookup.
Local Notation masks:=FixedCSRConstants.FixedCSRConstants.entries.
Local Notation visible:=FixedCSRReadResult.FixedCSRReadResult.visible.
Local Notation active:=CSRPortData.CSRPortData.active.
Fixpoint wiring (xs:seq column) (ys:seq slot):bool:=match xs,ys with
 | [::],[::]=>true
 | r::rs,p::ps=>match field r with
   | FixedCSRBank.FixedCSRBank.Wire k=>(k==endpoint p) && wiring rs ps
   | _=>false end
 | _,_=>false end.
Lemma aliases:wiring table_rows registers /\ size registers = 175.
Proof. vm_compute;split;reflexivity. Qed.
Lemma population:
 size keys = 175 /\ uniq keys /\ size CSRBinding.entries = 37 /\
 size (filter (fun a=>a \notin map CSRDUT.code CSRBinding.entries) keys) = 139 /\
 filter (fun a=>a \notin keys) (map CSRDUT.code CSRBinding.entries)=[::from_nat 12 2817].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Fixpoint previous (xs:seq column) (ys:seq slot) a x:=match xs,ys with
 | r::rs,p::ps=>if a==tag (key r) then low 64 (low (bitsize p) (Store.acc (backing p) x))
   else previous rs ps a x
 | _,_=>zeros 64 end.
Definition supplied a x:=low 64 (andB (previous table_rows registers a x) (mask a masks)).
Lemma old_read {choices phase states st te} (snap:S.snapshot choices phase states st te) a:
 let x:=C.current_values st in visible x a=supplied a x.
Proof.
 move=> x. have Fields:forall xs ys,wiring xs ys -> (forall p,List.In p ys -> List.In p registers) ->
    raw x (lookup a xs)=previous xs ys a x.
 { elim=>[|r rs IH] [|p ps] //=.
   case E:(field r)=>[wire|w b];last discriminate.
   move=> /andP[/eqP Eq Rest] Members.
   case:(a==tag (key r));last exact (IH _ Rest (fun z H=>Members _ (or_intror H))).
   subst wire. cbn [FixedCSRBank.FixedCSRBank.pick FixedCSRBank.FixedCSRBank.field_val].
   exact (f_equal (low 64) (FixedCSRAliases.FixedCSRAliases.current snap p (Members _ (or_introl Logic.eq_refl)))). }
 unfold visible,FixedCSRReadResult.FixedCSRReadResult.old,supplied.
 rewrite RFJointCSRRead.band FixedCSRBank.FixedCSRBank.low_pick.
 exact (f_equal (fun z=>low 64 (andB z (mask a masks))) (Fields _ _ (proj1 aliases) (fun p H=>H))).
Qed.
Definition ref_addr y:=NBitsDef.extract 31 20 (Store.acc 19145%num y).
Lemma instruction {choices phase states st te} (snap:S.snapshot choices phase states st te) f e:
 let y:=C.current_values st in selected e y=Some (gpr f) ->Store.acc 19671%num y=ref_addr y.
Proof.
 move=> y. unfold selected.
 case Live:(is_zero (Store.acc 11610%num y));first discriminate.
 move=> Sel. have Active:=RFJointCSRForm.scan f _ _ _ (RFJointCSRForm.tags f) Sel.
 apply (CSRPortReferenceAddress.CSRPortReferenceAddress.reference snap (negbT Live)).
 unfold CSRPortReferenceAddress.CSRPortReferenceAddress.decoded.
 destruct f;cbn [RFJointCSRForm.signal RFJointCSRForm.operation CSRPortOpcode.CSRPortOpcode.reference_gate] in Active;
   by rewrite Active ?orbT.
Qed.
Definition form_of k:=
 if k==gpr RW then Some RW else if k==gpr RS then Some RS else if k==gpr RC then Some RC else
 if k==gpr RWI then Some RWI else if k==gpr RSI then Some RSI else if k==gpr RCI then Some RCI else None.
Lemma form_key k f:form_of k=Some f -> k=gpr f.
Proof.
 rewrite /form_of. do 6 (case:eqP=>[->|_];first by move=> H;rewrite (Some_inj H)). discriminate.
Qed.
Definition spec e u w tail:=if selected e u is Some k then
 if form_of k is Some _ then supplied (ref_addr u) u else RFJointLoadReturn.rhs e u w tail
 else RFJointSourceValues.r_hold e w tail.
Local Notation operand:=RFJointIssuePayload.operand.
Local Notation adr:=CSRPortThreeView.CSRPortThreeView.adr.
Local Notation cpu:=CSRPortOldBank.CSRPortOldBank.old.
Definition carried older:=adr (operand true older).
Definition source x older:=match RFJointUnitRange.lane_of (C.fit (Fuint 3) (Store.acc 8367%num x)) with
 | RFWriteback.CsrLane=>Some (cpu x (carried older))
 | _=>RFJointLoadReturn.output x older end.
Definition dut e w tail:=if wrote (index e) w then
 if tail is x::older then source x older else None
 else Some (RFJointSourceValues.d_hold e w tail).
Lemma csr_book f y:compute book (gpr f) y=low 64 (RFJointEffects.represented f y).
Proof. by destruct f. Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma spec_value xs rest final e u w tail:
 samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 RFJointLoadReturn.rhs e u w tail=spec e u w tail.
Proof.
 move=> Seq Log. rewrite /spec.
 case Sel:(selected e u)=>[k|];last by rewrite /RFJointLoadReturn.rhs Sel.
 case Form:(form_of k)=>[f|];last reflexivity.
 have Key:=form_key _ _ Form. subst k.
 rewrite -(RFJointLoadReturn.reference_value _ _ _ Init _ _ e _ _ _ Log) /RFJointSourceValues.r_winner Sel.
 rewrite (RFJointSourceValues.decoded _ _ _ _ _ _ _ Init Log) csr_book.
 have Ret:=RFJointMisa.retained _ _ _ _ _ _ _ _ _ _ Run Init Seq Log.
 have [p [prev [i [v [_ [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in Ret,Sel |- *. have Snap:=RFStorage.snapshot v.
 have [Legal Known]:=RFJointAccess.permissions Snap f e Sel.
 have XL:FixedCSRXLen.FixedCSRXLen.rv64 (lane_store v) by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 Ret.
 have Compressed:NBitsDef.extract 2 2 (Store.acc 20533%num (lane_store v))=[::true] by rewrite Ret.
 have Address:=instruction Snap f e Sel.
 have V:=CSRPortCompressedRead.CSRPortCompressedRead.actual Snap (FixedCSRReadPorts.FixedCSRReadPorts.read f) XL Known Compressed.
 rewrite -(RFJointEffects.csr Snap f) (RFJointEffects.raw_csr Snap f) V.
 unfold FixedCSRReadResult.FixedCSRReadResult.visible.
 rewrite (low_low _ (leqnn 64)).
 exact (Logic.eq_trans (old_read Snap _) (f_equal (fun a=>supplied a (lane_store v)) Address)).
Qed.
Lemma address xs final x older:logged choices start xs final (x::older) ->
 is_zero (Store.acc 8363%num x)=false ->Store.acc 78898%num x=carried older.
Proof.
 move=> Log On.
 have [p [prev [i [v [Tail [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq in On. have [owner Pick]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Tail On.
 rewrite -(RFJointIssuePayload.project older) in Pick.
 case Sel:(RFJointIssuePayload.issued older)=>[[issue tail]|] in Pick;last discriminate Pick.
 have Bus:=RFJointIssuePayload.buses _ _ _ Init _ _ _ _ _ _ Log Sel false true.
 rewrite Eq in Bus |- *. have Snap:=RFStorage.snapshot v.
 rewrite (RFJointBus.value Snap false true) in Bus.
 rewrite (proj1 (CSRPortThreeView.CSRPortThreeView.ports Snap)) /carried -Bus.
 unfold CSRPortThreeView.CSRPortThreeView.src. by rewrite -(@low_as_extract 64 _ Logic.eq_refl) fit_uint_low low_low.
Qed.
Lemma on_write xs final e u w tail:logged choices start xs final (u::w::tail) ->
 RFJointLoadReturn.lhs e w tail=dut e w tail.
Proof.
 move=> Log.
 have Rule:RFJointActive.current
   (fun e u w tail=>RFJointLoadReturn.lhs e w tail=dut e w tail) e u (w::tail).
 { destruct tail as [|x older];first exact Logic.I. move=> Live Fire Owner EX.
   right. rewrite /RFJointLoadReturn.lhs /dut.
   case Write:(wrote (index e) w);last reflexivity.
   have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
   have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
   unfold RFJointActive.valid in Live. rewrite E2 in Live.
   have [_ W0]:=RFJointWriteAtEX.actual v0 v1 v2 (index e) Live.
   rewrite E1 W0 /RFJointWriteAtEX.writes (RFJointWBEnable.enabled (RFStorage.snapshot v0)) in Write.
   have On:is_zero (Store.acc 8363%num x)=false.
   { rewrite E0. case H:(is_zero (Store.acc 8363%num (lane_store v0))) in Write |- *;last reflexivity.
     discriminate Write. }
   have Addr:=address _ _ _ _ T1 On.
   rewrite /source /RFJointLoadReturn.output /RFJointRetiredMDU.selected_value /RFJointIssuePayload.execute.
   case:(RFJointUnitRange.lane_of _);try reflexivity.
   cbn [performance]. by rewrite RFJointProjection.read Addr. }
 have Done:=RFJointActive.step _ _ _ _ _ _ _ _ _ Init Log Rule.
 case:Done=>[[Ref Miss]|Good];last exact Good.
 rewrite /RFJointLoadReturn.lhs /dut Miss. reflexivity.
Qed.
Local Notation present:=(map CSRDUT.code CSRBinding.entries).
Definition paired e u w tail:=if tail is x::older then
 if selected e u is Some k then if form_of k is Some _ then
 wrote (index e) w && (C.fit (Fuint 3) (Store.acc 8367%num x)==from_nat 3 3)
 && (carried older==ref_addr u) else false else false else false.
Definition measured c w x y older:=match c with
 | RFJointCSRPorts.Machine RFJointCSRPorts.Ticks=>RFJointCounterBalance.balance true older (w::x::older)
 | RFJointCSRPorts.Machine RFJointCSRPorts.Commits=>RFJointCounterBalance.balance false older (w::x::older)
 | _=>RFJointCSRPorts.left c x=RFJointCSRPorts.right c y end.
Definition observed x a y w older:=match RFJointCSRPorts.lookup a with
 | None=>supplied a y=zeros 64
 | Some c=>measured c w x y older end.
Lemma counted c w x y older xs final:logged choices start xs final (y::w::x::older) ->
 (RFJointCSRPorts.left c x=RFJointCSRPorts.right c y <->measured c w x y older).
Proof.
 move=> Log. destruct c as [m|p|p|p|p|p];try reflexivity.
 have [p [s [i [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [t [j [r [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [a [b [d [view [Past _]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 destruct m;try reflexivity.
 - change (low 64 (Store.acc 76656%num x)=low 64 (low 64 (Store.acc 11327%num y)) <->
    RFJointCounterBalance.balance true older (w::x::older)).
   have Ref:=RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.RCycle Init Log.
   have Dut:=RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.DCycle Init Old.
   cbn [RFJointCounterEdges.reg] in Ref,Dut.
   rewrite (low_low _ (leqnn 64)) Ref Dut -RFJointCounterBalance.exact_balance.
   rewrite (RFJointCounterArithmetic.counts _ _ _ _ _ _ RFJointCounterEdges.DCycle Init Past)
    -(RFJointCounterReference.actual _ _ _ _ _ _ true Init Tail).
   split;exact (fun H=>Logic.eq_sym H).
 change (low 64 (Store.acc 76652%num x)=low 64 (low 64 (Store.acc 11325%num y)) <->
    RFJointCounterBalance.balance false older (w::x::older)).
 have Ref:=RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.RInstret Init Log.
 have Dut:=RFJointCounterPins.previous _ _ _ _ _ _ _ RFJointCounterEdges.DInstret Init Old.
 cbn [RFJointCounterEdges.reg] in Ref,Dut.
 rewrite (low_low _ (leqnn 64)) Ref Dut -RFJointCounterBalance.exact_balance.
 rewrite (RFJointCounterDUT.actual _ _ _ _ _ _ Init Past)
    -(RFJointCounterReference.actual _ _ _ _ _ _ false Init Tail).
 split;exact (fun H=>Logic.eq_sym H).
Qed.
Lemma observation xs final w older {p0 p1 prev0 prev1 i0 i1 s0 s1} (v:edge_view choices p0 prev0 i0 s0)
 (u:edge_view choices p1 prev1 i1 s1) a:
 logged choices start xs final (lane_store u::w::lane_store v::older) ->
 List.In a keys ->
 (cpu (lane_store v) a=supplied a (lane_store u) <->observed (lane_store v) a (lane_store u) w older).
Proof.
 move=> Log Known. rewrite /observed. case E:(RFJointCSRPorts.lookup a)=>[c|].
 - rewrite (RFJointCSRPorts.found _ _ E) -(old_read (RFStorage.snapshot u)).
   rewrite (RFJointCSRPorts.dut (RFStorage.snapshot v)) (RFJointCSRPorts.ref_value (RFStorage.snapshot u)).
   exact (counted _ _ _ _ _ _ _ Log).
 have Entry:=N.all_list_member _ _ _ _ RFJointCSRPorts.unmatched Known.
 rewrite /RFJointCSRPorts.listed E in Entry.
 rewrite /cpu (CSRDUT.absent a CSRBinding.entries Entry). split;exact (fun H=>Logic.eq_sym H).
Qed.
Definition needed e u w tail:Prop:=if paired e u w tail then
 if tail is x::older then observed x (ref_addr u) u w older else True
 else dut e w tail=Some (spec e u w tail).
Lemma pairing xs final e u w tail:logged choices start xs final (u::w::tail) ->dut e w tail=Some (spec e u w tail) <->needed e u w tail.
Proof.
 move=> Log. rewrite /needed. case P:(paired e u w tail);last reflexivity.
 destruct tail as [|x older];first discriminate.
 unfold paired in P.
 case Sel:(selected e u)=>[k|] in P;last discriminate.
 case Fm:(form_of k)=>[f|] in P;last discriminate.
 have /andP[/andP[Write /eqP Unit] /eqP Addr]:=P.
 rewrite /dut /source /spec Sel Fm Write Unit Addr.
 change (Some (cpu x (ref_addr u))=Some (supplied (ref_addr u) u) <->observed x (ref_addr u) u w older).
 have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [i1 [v1 [T1 _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ T2.
 have [p0 [s [i0 [v0 [_ [E0 _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ T1.
 have Key:=form_key _ _ Fm. subst k.
 rewrite E2 in Sel. have Snap:=RFStorage.snapshot v2.
 have Known:=proj2 (RFJointAccess.permissions Snap f e Sel).
 rewrite (instruction Snap f e Sel) in Known.
 rewrite E0 E2 in Log |- *.
 rewrite -(observation _ _ _ _ v0 v2 _ Log Known). split;[exact (fun H=>Some_inj H)|exact (fun H=>f_equal (@Some bits) H)].
Qed.
Definition request e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else if paired e u w tail then needed e u w tail
 else (~RFJointSourceValues.recognized e u w tail -> needed e u w tail).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then request e u w tail (remaining e past) else True
 else True.
Lemma bypass xs rest final e u w tail:List.In e lanes ->
 samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 RFJointSourceValues.recognized e u w tail ->dut e w tail=Some (spec e u w tail).
Proof.
 move=> Member Seq Log Good.
 have Yes:=RFJointSourceValues.resolves e _ _ _ _ _ _ _ _ Member Init Log Good.
 unfold RFJointSourceValues.settled in Yes.
 rewrite RFJointSourceValues.left_edge (RFJointSourceValues.right_edge _ _ _ _ _ _ _ _ _ Init Log) in Yes.
 rewrite -(on_write _ _ _ _ _ _ Log) -(spec_value _ _ _ _ _ _ _ Seq Log)
   -(RFJointLoadReturn.physical_value _ _ _ Init _ _ e _ _ _ Log)
   -(RFJointLoadReturn.reference_value _ _ _ Init _ _ e _ _ _ Log)
   (RFJointRetiredMDU.actual _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointIssuePayload.actual _ _ _ Init _ _ e _ _ _ Log) Yes. reflexivity.
Qed.
Lemma replay e:List.In e lanes ->forall stores xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointLoadReturn.remaining e stores <->remaining e stores).
Proof.
 move=> Member. elim=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointLoadReturn.required e u w tail (RFJointLoadReturn.remaining e (w::tail)) <->
   request e u w tail (remaining e (w::tail))).
 unfold request,RFJointLoadReturn.required.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 rewrite (on_write _ _ e _ _ _ Log) (spec_value _ _ _ e _ _ _ Seq Log).
 have Pair:=pairing _ _ e _ _ _ Log.
 case P:(paired e u w tail).
 2: split;[exact (fun H R0=>proj1 Pair (H R0))|exact (fun H R0=>proj2 Pair (H R0))].
 refine (iff_trans _ Pair).
 split;last exact (fun Q _=>Q).
 move=> H. case Good:(dut e w tail==Some (spec e u w tail));first exact (elimT eqP Good).
 apply H. move=> R0. have Eq0:=bypass _ _ _ _ _ _ _ Member Seq Log R0.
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
 move=> Member Run. refine (iff_trans (RFJointLoadReturn.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
End RFJointCSRReturn.
Definition csr_return_audit:=(
 @RFJointCSRPorts.checked,
 @RFJointCSRPorts.found,
 @RFJointCSRPorts.plain,
 @RFJointCSRPorts.dut,
 @RFJointCSRPorts.ref_value,
 @RFJointCSRReturn.aliases,
 @RFJointCSRReturn.population,
 @RFJointCSRReturn.old_read,
 @RFJointCSRReturn.instruction,
 @RFJointCSRReturn.form_key,
 @RFJointCSRReturn.csr_book,
 @RFJointCSRReturn.spec_value,
 @RFJointCSRReturn.address,
 @RFJointCSRReturn.on_write,
 @RFJointCSRPorts.unmatched,
 @RFJointCSRPorts.certificate,
 @RFJointCSRReturn.counted,
 @RFJointCSRReturn.observation,
 @RFJointCSRReturn.pairing,
 @RFJointCSRReturn.bypass,
 @RFJointCSRReturn.replay,
 @RFJointCSRReturn.exact).
Print Assumptions csr_return_audit.
