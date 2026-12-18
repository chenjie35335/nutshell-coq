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
From NutFixed Require Import RFPortJointLinkReturn RFPortJointCSRReturn RFPortJointLoadReturn RFPortJointSourceValues
 RFPortJointPC PCPortReference RFPortJointSignature RFPortJointSignatureOne RFPortJointDestination RFPortJointReadWord EventPortSignals
 RFPortJointImmFlag RFPortJointImmValue RFPortJointCIFlags RFPortJointUOpFlags RFPortJointLiteral RFPortJointFormat RFPortJointISlim
 RFPortJointRegisterPorts RFPortJointRegisterKind RFPortJointPairPorts RFPortJointPairKind RFPortJointPairPrime RFPortJointCMPorts RFPortJointCMKind
 RFPortJointDestinationPick RFPortJointDestFull RFPortJointRS1Mux RFPortJointCIPorts RFPortJointCSPorts RFPortJointCIKind RFPortJointCSKind RFPortALUWord.
From NutProof Require SignedShift64Facts.

From NutFixed Require Import RFPortJointImmediateSource RFPortJointDecodePair RFPortJointRetiredMDU RFPortJointIssuePayload
 RFPortJointBus RFPortJointLoadReturn RFPortJointNoAGates RFPortJointRegisterHeld RFPortJointMulHistory RFPortJointMulPhase
 RFPortJointMulSignals RFPortJointEnableOrigin RFPortJointWriteAtEX RFPortJointWBEnable RFPortJointWBIssue
 RFPortJointWBIssueRegisters RFPortJointWBIssueCapture RFPortCSRHistory RFPortProduct RFPortMulMore RFPortJointJumpWidth
 CSRPortIFUBranchAdvance CSRPortIFUBranchSteps CSRPortOldBank ForwardNodes RFPortJointActive RFPortJointEffects
 RFPortJointWindow RFPortJointUnitRange RFPortJointSourceValues RFPortJointSignature RFPortJointLinkReturn RFPortJointCSRReturn.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import EventReplayCSRHistory EventReplayLSURead MemoryPayloadBus EventReplayNarrow RFPortJointISACatalog RFPortJointJumpKind RFPortJointSignatureOne.

From NutFixed Require Import RFPortJointExecution RFPortJointGranted RFPortJointGrant RFPortJointWritePulse
 RFPortForwardEX RFPortForwardBank RFPortForwardRead RFPortForwardOperands RFPortForwardLedger RFPortForwardHazard
 RFPortForwardSchedule RFPortJointBus RFPortJointIssuePayload RFPortLoadHistoryOffset CSRPortThreeView RFPortJointISACatalog.
Module RFJointAncestry.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointEffects RFArithmetic RFWriteback RFJointExecution.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes.
Local Notation issued:=RFJointIssuePayload.issued.
Local Notation origin:=RFCSRIssue.issued.
Local Notation operand:=RFJointIssuePayload.operand.
Local Notation unpack:=RFJointIssuePayload.input.
Local Notation reg:=RFJointSourceValues.reg.
Local Notation ex:=RFForwardOperands.ex.
Local Notation wb:=RFForwardOperands.wb.
Local Notation forwarded:=RFForwardOperands.forwarded.
Local Notation adr:=CSRPortThreeView.CSRPortThreeView.adr.
(* At a real writeback all data paths selected at issue describe the
   same pre-write register. The literal mask remains independent. *)
Definition read (file:nat->bits) r older:=
 if issued older is Some (issue,_) then
 let n:=to_nat (Store.acc (RFForwardBank.src r) issue) in
 let v:=if n==0 then zeros 64 else file n in
 low 64 (unpack r issue v v v)
 else zeros 64.
Lemma masks r issue:
 let a:=low 64 (Store.acc 8417%num issue) in
 let b:=low 64 (Store.acc 8425%num issue) in
 let c:=RFForwardRead.bank_value r issue in
 let v:=forwarded r issue in unpack r issue a b c=unpack r issue v v v.
Proof.
 move=> a b c v. rewrite /v /RFForwardOperands.forwarded /RFJointIssuePayload.input /RFJointIssuePayload.packed.
 case:(RFJointIssuePayload.kind r issue);case:(ex r issue);case:(wb r issue);reflexivity.
Qed.
Lemma locate older issue tail:issued older=Some (issue,tail) ->
 exists newer,older=newer++issue::tail /\ List.Forall (fun z=>is_zero (Store.acc 8924%num z)=true) newer.
Proof.
 elim:older=>[|s past IH];first discriminate. cbn [RFJointIssuePayload.issued].
 case H:(is_zero (Store.acc 8924%num s)).
 - move=> Pick. have [before [E Blank]]:=IH Pick. exists (s::before). split;first by rewrite E.
   exact (List.Forall_cons _ H Blank).
 move=> Pick. have E:=Some_inj Pick. injection E as L K. subst s past.
 exists [::]. split;first reflexivity. constructor.
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Lemma active_read xs final issue tail r:logged choices start xs final (issue::tail) ->
 RFJointIssuePayload.read_issue r issue tail=unpack r issue (forwarded r issue) (forwarded r issue) (forwarded r issue).
Proof.
 move=> Log. have Bank:=RFJointIssuePayload.file_ok _ _ _ Init _ _ _ _ r Log.
 have ALU:=List.Forall_inv (RFALU.results _ _ _ _ _ Log).
 have [p [prev [j [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst issue.
 pose snap:=RFStorage.snapshot v.
 have Sel:=RFForwardEX.actual snap.
 have Ex:low 64 (Store.acc 8417%num (lane_store v))=performance (RFForwardEX.writer (lane_store v)) (lane_store v).
 { rewrite Sel -fit_uint_low. exact (RFJointEffects.performance_at v _ ALU). }
 have [_ [_ Ok]]:=RFJointUnitRange.reachable _ _ _ p Init _ _ _ _ v (RFJointUnitRange.executed _ _ _ _ _ Tail).
 have WB:low 64 (Store.acc 8425%num (lane_store v))=captured tail.
 { rewrite (RFJointWriteOrigin.actual snap) (RFJointUnitRange.selected _ Ok) /RFJointUnitRange.result_at
      fit_uint_low (low_low _ (leqnn 64)) -fit_uint_low.
   exact (RFJointEffects.filled _ _ _ _ _ _ Init Tail _ _ _ v). }

 unfold RFJointIssuePayload.read_issue. rewrite -Ex -WB -Bank. exact (masks r _).
Qed.
Lemma selected_read xs final u w x older r:
 logged choices start xs final (u::w::x::older) ->
 is_zero (Store.acc 11610%num u)=false ->
 operand r older=read (fun n=>physical (reg n) (x::older)) r older.
Proof.
 move=> Log Live.
 have Grant:=RFJointGranted.actual _ _ _ _ _ _ _ _ _ r Init Log Live.
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [st [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 rewrite /RFJointIssuePayload.operand /read.
 case Pick:(issued older)=>[[issue prior]|];last reflexivity.
 have [stalls [Cut Quiet]]:=locate _ _ _ Pick.
 have Pulse:origin older=Some issue by rewrite -(RFJointIssuePayload.project _) Pick.
 have Eligible:=RFJointGrant.issued _ _ _ Grant _ _ _ Cut Quiet Pulse.
 subst older.
 have Control:=RFForwardHazard.resolve _ _ _ _ (x::stalls) issue prior r Mid Eligible.
 have Exec:=RFJointBus.execution _ _ _ _ _ Mid.
 have [st0 [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have Scan:=RFForwardLedger.recorded _ _ _ _ _ _ Hist Mid.
 have Read:=RFForwardSchedule.read _ _ _ _ (x::stalls) issue prior r Mid Scan Control.
 have [origin_x [origin_s Sub]]:=RFProduct.suffix _ _ _ _ _ Mid (x::stalls) (issue::prior) Logic.eq_refl.
 have [m [before [k [v [_ [_ [s [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Sub.
 pose addr:=Store.acc (RFForwardBank.src r) issue. pose n:=to_nat addr.
 have Width:=RFForwardBank.index_width Snap r. rewrite Eq in Width. change (size addr=5) in Width.
 have Bound:n<32. { have B:=to_nat_bounded addr. rewrite Width in B. exact B. }
 have Source:forwarded r issue=(if n==0 then zeros 64 else physical (reg n) (x::stalls++issue::prior)).
 { cbn zeta in Read. fold addr in Read. fold n in Read.
   case Zero:(n==0) in Read |- *;first exact Read.
   have Pos:0<n by rewrite lt0n Zero.
   have EqN:index (reg n)=n:=RFJointIssuePayload.valid_index n Pos Bound.
   have H:=RFJointWriteOrigin.history _ _ _ _ _ (reg n) Mid. rewrite EqN in H.
   exact (Logic.eq_trans Read (Logic.eq_trans H (Logic.eq_trans
     (RFJointUnitRange.history _ _ _ _ _ _ (reg n) Init Mid)
     (RFJointEffects.latest_issue _ _ _ _ _ _ (reg n) Init Mid)))). }
 rewrite (active_read _ _ _ _ _ Sub) Source. reflexivity.
Qed.
End Prefix.

(* The reference source is independently evaluated using its own earlier
   file. A previous reset clears the old file before the next selection. *)
Module Reference.
Import RFJointImmediateSource.
Local Notation value:=RFJointFormat.value.
Local Notation literal:=RFJointImmValue.immediate.
Local Notation choose:=CSRPortRS1Bank.CSRPortRS1Bank.select.
Local Notation old:=RFJointSourceValues.previous_value.
Definition rebuilt (bank:nat->bits) o word past:=match o with
 | CAddIW=>low 64 (ReferenceCADDIWActualArithmetic.calculate(choose bank (extract 11 7 word))(value RFJointFormat.CI word))
 | CAndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose bank (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (value RFJointFormat.LI word)))
 | CSraI=>low 64 (ReferenceCSRAIActualArithmetic.calculate(choose bank (extract 9 7 word++[::true;false]))(value RFJointFormat.LI word))
 | CSrlI=>low 64 (ReferenceCSRLIActualArithmetic.calculate(choose bank (extract 9 7 word++[::true;false]))(value RFJointFormat.LI word))
 | CSllI=>low 64 (ReferenceCSLLIActualArithmetic.calculate(choose bank (extract 11 7 word))(value RFJointFormat.LI word))
 | CAddI4SPN=>low 64 (evaluate AddOp (C.fit (Fuint 64) (bank 2)) (value RFJointFormat.SP4 word))
 | CAddI16SP=>low 64 (evaluate AddOp (C.fit (Fuint 64) (bank 2)) (value RFJointFormat.SP word))
 | CAddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose bank (extract 11 7 word))) (value RFJointFormat.CI word))
 | CLui=>low 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(word))
 | CLi=>low 64 (low 64 (value RFJointFormat.LI word))
 | SraIW=>low 64 (ReferenceSRAIWActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | SrlIW=>low 64 (ReferenceSRLIWActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | SllIW=>low 64 (ReferenceSLLIWActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | AddIW=>low 64 (ReferenceADDIWActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | SraI=>low 64 (ReferenceSRAIActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | SrlI=>low 64 (ReferenceSRLIActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | SllI=>low 64 (ReferenceSLLIActualArithmetic.calculate(choose bank (extract 19 15 word))(literal word))
 | AndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | OrI=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | XorI=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | SltIU=>low 64 (zext 63[::(to_Zpos(low 64(choose bank (extract 19 15 word))) <? to_Zpos(literal word))%Z])
 | SltI=>low 64 (zext 63[::(to_Z(low 64(choose bank (extract 19 15 word))) <? to_Z(literal word))%Z])
 | AddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | Auipc=>low 64 (evaluate AddOp (C.fit (Fuint 64) (value RFJointFormat.Upper word)) (C.fit (Fuint 64) (RFJointLinkReturn.prior past)))
 | Lui=>low 64 (low 64 (LoFirrtl.addB_ext (value RFJointFormat.Upper word) (from_nat 1 0)))
 | RemUW=>low 64 (ReferenceREMUWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | RemW=>low 64 (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (choose bank (extract 19 15 word)) (choose bank (extract 24 20 word))))
 | DivUW=>low 64 (ReferenceDIVUWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | DivW=>low 64 (SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (choose bank (extract 19 15 word)) (choose bank (extract 24 20 word)))
 | MulW=>low 64 (ReferenceMULWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | RemU=>low 64 (ReferenceREMUActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | Rem=>low 64 (RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (choose bank (extract 19 15 word)) (choose bank (extract 24 20 word)))
 | DivU=>low 64 (ReferenceDIVUActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | Div=>low 64 (FixedDIVMath.isa_calculate (choose bank (extract 19 15 word)) (choose bank (extract 24 20 word)))
 | MulHU=>low 64 (evaluate MulHi (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | MulHSU=>low 64 (ReferenceMULHSUActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | MulH=>low 64 (ReferenceMULHActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | Mul=>low 64 (evaluate MulLo (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | SraW=>low 64 (ReferenceSRAWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | SrlW=>low 64 (ReferenceSRLWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | SllW=>low 64 (ReferenceSLLWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | SubW=>low 64 (ReferenceSUBWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | AddW=>low 64 (ReferenceADDWActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | AndR=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | OrR=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | SraR=>low 64 (ReferenceSRAActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | SrlR=>low 64 (ReferenceSRLActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | XorR=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | SltU=>low 64 (zext 63[::(to_Zpos(low 64(choose bank (extract 19 15 word))) <? to_Zpos(low 64(choose bank (extract 24 20 word))))%Z])
 | Slt=>low 64 (zext 63[::(to_Z(low 64(choose bank (extract 19 15 word))) <? to_Z(low 64(choose bank (extract 24 20 word))))%Z])
 | SllR=>low 64 (ReferenceSLLActualArithmetic.calculate(choose bank (extract 19 15 word))(choose bank (extract 24 20 word)))
 | SubR=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | AddR=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose bank (extract 19 15 word))) (C.fit (Fuint 64) (choose bank (extract 24 20 word))))
 | CSubW=>low 64 (ReferenceCSUBWActualArithmetic.calculate(choose bank (extract 9 7 word++[::true;false]))(choose bank (extract 4 2 word++[::true;false])))
 | CAddW=>low 64 (ReferenceCADDWActualArithmetic.calculate(choose bank (extract 9 7 word++[::true;false]))(choose bank (extract 4 2 word++[::true;false])))
 | CSub=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose bank (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose bank (extract 4 2 word++[::true;false]))))
 | CXor=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose bank (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose bank (extract 4 2 word++[::true;false]))))
 | COr=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose bank (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose bank (extract 4 2 word++[::true;false]))))
 | CAnd=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose bank (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose bank (extract 4 2 word++[::true;false]))))
 | CAdd=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose bank (extract 11 7 word))) (C.fit (Fuint 64) (choose bank (extract 6 2 word))))
 | CMove=>low 64 (low 64 (choose bank (extract 6 2 word))) end.

Lemma integer bank past:(forall n,bank n=old past n) ->
 forall o word,rebuilt bank o word past=evaluate_at o word past.
Proof.
 move=> Same o word. destruct o;cbn [rebuilt evaluate_at];try unfold CSRPortRS1Bank.CSRPortRS1Bank.select;by rewrite ?Same.
Qed.
Definition read_base (bank:nat->bits) op x:=C.fit (Fuint 64)
 (if RFJointLoadReturn.input_id op==11596%num then bank 2 else
 if RFJointLoadReturn.input_id op==30773%num then choose bank (Store.acc 26367%num x)
 else choose bank (Store.acc 56717%num x)).
Definition requested bank op x:=RFLoadOffset.A.effective (read_base bank op x) (Store.acc 52564%num x).

Definition lane_load bank o u past:=low 64 (ReferenceLoads.calculate o
 (RefLoadShiftMath.read_shift (requested bank o u) (RFJointLoadReturn.load_word u past))).
Definition rest_value bank k u past:=
 if k==53057%num then lane_load bank ReferenceLoads.CLDSP u past else
 if k==53731%num then lane_load bank ReferenceLoads.CLD u past else
 if k==56794%num then lane_load bank ReferenceLoads.CLWSP u past else
 if k==57485%num then lane_load bank ReferenceLoads.CLW u past else
 if k==59253%num then lane_load bank ReferenceLoads.LD u past else
 if k==59654%num then lane_load bank ReferenceLoads.LWU u past else
 if k==63066%num then lane_load bank ReferenceLoads.LHU u past else
 if k==63466%num then lane_load bank ReferenceLoads.LBU u past else
 if k==63866%num then lane_load bank ReferenceLoads.LW u past else
 if k==64269%num then lane_load bank ReferenceLoads.LH u past else
 if k==64656%num then lane_load bank ReferenceLoads.LB u past else
 RFJointLinkReturn.plus (RFJointLinkReturn.prior past) (RFJointJumpKind.wide k).

Lemma load_value bank past:(forall n,bank n=old past n) ->
 forall o u,lane_load bank o u past=RFJointExecution.lane_load o u past.
Proof.
 move=> Same o u. rewrite /lane_load /RFJointExecution.lane_load /requested /RFJointLoadReturn.requested
    /read_base /RFJointLoadReturn.read_base /CSRPortRS1Bank.CSRPortRS1Bank.select !Same. reflexivity.
Qed.
Lemma remaining bank past:(forall n,bank n=old past n) ->
 forall k u,rest_value bank k u past=RFJointExecution.rest_value k u past.
Proof.
 move=> Same k u. rewrite /rest_value /RFJointExecution.rest_value.
 do 11 (case:(k==_);first exact (load_value _ _ Same _ _)). reflexivity.
Qed.
End Reference.
Definition left (old:entry->bits*bits) n:=(old (reg n)).1.
Definition right (old:entry->bits*bits) w n:=
 if is_zero (Store.acc 8544%num w) then (old (reg n)).2 else zeros 64.
Definition enabled old x older:=
 let a:=read (left old) false older in
 let b:=read (left old) true older in
 let t:=operation older in
 match RFJointUnitRange.lane_of (unit_tag older) with
 | AluLane=>if extract 4 4 t==[::true] then RFJointLinkReturn.plus (RFJointLinkReturn.origin older) (wide (instruction older))
      else arithmetic t a b
 | MduLane=>if RFJointRetiredMDU.division_op t is Some k
    then C.fit (Fuint 64) (RFJointRetiredMDU.quotient_or_remainder k a b) else product t a b
 | LsuLane=>C.fit (Fuint 64) (load x older)
 | CsrLane=>RFJointCSRHistory.from_d x older (adr b)
 | MouLane=>zeros 64 end.
Definition step_pair old e u w tail:=
 let prior:=if is_zero (Store.acc 8544%num w) then old e else (zeros 64,zeros 64) in
 ((if wrote (index e) w then (if tail is x::older then enabled old x older else zeros 64) else prior.1),
  if selected e u is Some k then
   if RFJointImmediateSource.operation k is Some o then Reference.rebuilt (right old w) o (Store.acc 19145%num u) (w::tail)
   else if RFJointCSRReturn.form_of k is Some _ then RFJointCSRHistory.from_r u (w::tail) (RFJointCSRReturn.ref_addr u)
   else Reference.rest_value (right old w) k u (w::tail)
  else prior.2).
Fixpoint bank (stores:seq Store.t) (e:entry) {struct stores}:bits*bits:=
 if stores is u::past then
   if past is w::tail then step_pair (bank past) e u w tail else (zeros 64,zeros 64)
 else (zeros 64,zeros 64).
Definition pair e u w tail:=if tail is x::older then
 if selected e u is Some k then if RFJointCSRReturn.form_of k is Some _ then
 wrote (index e) w && (C.fit (Fuint 3) (Store.acc 8367%num x)==from_nat 3 3)
 && (adr (read (left (bank (w::tail))) true older)==RFJointCSRReturn.ref_addr u)
 else false else false else false.
Lemma transfer old r older (file:nat->bits):
 (forall n,left old n=file n) ->read (left old) r older=read file r older.
Proof.
 move=> Eq. rewrite /read. case:(issued older)=>[[i tail]|];last reflexivity. by rewrite Eq.
Qed.
Lemma payload old x older:
 (forall r,read (left old) r older=operand r older) ->enabled old x older=output x older.
Proof.
 move=> Match. rewrite /enabled !Match /output /RFJointExecution.alu /RFJointExecution.mdu /RFJointCSRReturn.carried. reflexivity.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma active xs final u w tail i:
 logged choices start xs final (u::w::tail) ->wrote i w=true ->is_zero (Store.acc 11610%num u)=false.
Proof.
 move=> Log /andP[/andP[Clean Write] _].
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst u w. exact (RFJointWritePulse.next_commit wv uv Clean (negbTE Write)).
Qed.
Lemma archive stores:forall xs final rest u past,
 samples inputs=xs++rest ->logged choices start xs final stores ->stores=u::past ->
 forall e,bank stores e=history e stores.
Proof.
 elim:stores=> [|s older IH] xs final rest u past Seq Log Eq;first discriminate.
 injection Eq as U P. subst u past.
 destruct older as [|w tail];first exact (fun _=>Logic.eq_refl).
 have [p [prev [j [v [Tail [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=p++j::rest by rewrite Seq Shape cat_rcons.
 have Earlier:=IH _ _ _ _ _ Cut Tail Logic.eq_refl.
 have Source e:=RFJointExecution.history_value _ _ _ Run Along _ Init e _ _ _ _ _ _ Cut Tail Logic.eq_refl.
 have Values (n:nat):right (bank (w::tail)) w n=RFJointSourceValues.previous_value (w::tail) n.
 { rewrite /right Earlier Source /RFJointSourceValues.previous_value /current.
   cbn [RFJointReadOrigin.newest]. case:(is_zero _);reflexivity. }
 move=> e.
 change (step_pair (bank (w::tail)) e s w tail=assign e s w tail (history e (w::tail))).
 unfold step_pair,assign. rewrite (Earlier e).
 have Core: (if wrote (index e) w then (if tail is x::older then enabled (bank (w::tail)) x older else zeros 64)
            else (if is_zero (Store.acc 8544%num w) then history e (w::tail) else (zeros 64,zeros 64)).1)=
            (if wrote (index e) w then (if tail is x::older then output x older else zeros 64)
            else (if is_zero (Store.acc 8544%num w) then history e (w::tail) else (zeros 64,zeros 64)).1).
 { case Write:(wrote (index e) w);last reflexivity.
   destruct tail as [|x earlier];first reflexivity.
   have Live:=active _ _ _ _ _ _ Log Write.
   apply payload=> r. rewrite (selected_read _ _ _ Init _ _ _ _ _ _ r Log Live).
   apply transfer=> n. by rewrite /left Earlier Source. }
 rewrite Core. case:(selected e s)=>[k|];last reflexivity.
 case:(RFJointImmediateSource.operation k)=>[o|].
 - by rewrite (Reference.integer _ _ Values).
 case:(RFJointCSRReturn.form_of k)=>[f|];first reflexivity.
 by rewrite (Reference.remaining _ _ Values).
Qed.
Lemma same_pair xs final rest e u w tail:
 samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 pair e u w tail=RFJointCSRReturn.paired e u w tail.
Proof.
 move=> Seq Log. destruct tail as [|x older];first reflexivity.
 rewrite /pair /RFJointCSRReturn.paired.
 case:(selected e u)=>[k|];last reflexivity.
 case:(RFJointCSRReturn.form_of k)=>[f|];last reflexivity.
 case Write:(wrote (index e) w);last reflexivity.
 have [p [prev [j [v [Tail [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=p++j::rest by rewrite Seq Shape cat_rcons.
 have Live:=active _ _ _ _ _ _ Log Write.
 have Previous:=archive _ _ _ _ _ _ Cut Tail Logic.eq_refl.
 have Source e0:=RFJointExecution.history_value _ _ _ Run Along _ Init e0 _ _ _ _ _ _ Cut Tail Logic.eq_refl.
 have Eq:read (left (bank (w::x::older))) true older=operand true older.
 { rewrite (selected_read _ _ _ Init _ _ _ _ _ _ true Log Live).
   apply transfer=> n. by rewrite /left Previous Source. }
 by rewrite Eq /RFJointCSRReturn.carried.
Qed.
Definition request e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else if RFJointLinkReturn.paired e u w tail then RFJointLinkReturn.same w tail
 else if pair e u w tail then
   if tail is x::older then RFJointCSRHistory.observed (RFJointCSRReturn.ref_addr u) u w x older else True
 else let last:=bank (u::w::tail) e in last.1=last.2.
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then request e u w tail (remaining e past) else True
 else True.

Lemma replay e:forall stores xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointExecution.remaining e stores <->remaining e stores).
Proof.
 elim=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointExecution.request e u w tail (RFJointExecution.remaining e (w::tail)) <->
   request e u w tail (remaining e (w::tail))).
 unfold request,RFJointExecution.request.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 case:(RFJointLinkReturn.paired e u w tail);first reflexivity.
 rewrite (same_pair _ _ _ e _ _ _ Seq Log). case:(RFJointCSRReturn.paired e u w tail);first reflexivity.
 rewrite (archive _ _ _ _ _ _ Seq Log Logic.eq_refl e). reflexivity.
Qed.
End Run.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 CheckerRows.CheckerRows.enabled (CheckerWiring.target (path e)) choices (phase inputs) state ->remaining e stores.
Theorem exact e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (property (CheckerWiring.target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run Along. refine (iff_trans (RFJointExecution.exact _ _ _ _ Member Run Along) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run Along _ Initial e _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run Along _ Initial e _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
Theorem iff75 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_12_75 choices (phase inputs) (C.final_state result) <->scope lane_1 choices inputs result).
Proof. exact (exact lane_1 choices inputs result member_1). Qed.
Theorem iff74 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_13_74 choices (phase inputs) (C.final_state result) <->scope lane_2 choices inputs result).
Proof. exact (exact lane_2 choices inputs result member_2). Qed.
Theorem iff73 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_14_73 choices (phase inputs) (C.final_state result) <->scope lane_3 choices inputs result).
Proof. exact (exact lane_3 choices inputs result member_3). Qed.
Theorem iff72 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_15_72 choices (phase inputs) (C.final_state result) <->scope lane_4 choices inputs result).
Proof. exact (exact lane_4 choices inputs result member_4). Qed.
Theorem iff71 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_16_71 choices (phase inputs) (C.final_state result) <->scope lane_5 choices inputs result).
Proof. exact (exact lane_5 choices inputs result member_5). Qed.
Theorem iff70 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_17_70 choices (phase inputs) (C.final_state result) <->scope lane_6 choices inputs result).
Proof. exact (exact lane_6 choices inputs result member_6). Qed.
Theorem iff69 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_18_69 choices (phase inputs) (C.final_state result) <->scope lane_7 choices inputs result).
Proof. exact (exact lane_7 choices inputs result member_7). Qed.
Theorem iff68 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_19_68 choices (phase inputs) (C.final_state result) <->scope lane_8 choices inputs result).
Proof. exact (exact lane_8 choices inputs result member_8). Qed.
Theorem iff67 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_20_67 choices (phase inputs) (C.final_state result) <->scope lane_9 choices inputs result).
Proof. exact (exact lane_9 choices inputs result member_9). Qed.
Theorem iff66 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_21_66 choices (phase inputs) (C.final_state result) <->scope lane_10 choices inputs result).
Proof. exact (exact lane_10 choices inputs result member_10). Qed.
Theorem iff65 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_22_65 choices (phase inputs) (C.final_state result) <->scope lane_11 choices inputs result).
Proof. exact (exact lane_11 choices inputs result member_11). Qed.
Theorem iff64 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_23_64 choices (phase inputs) (C.final_state result) <->scope lane_12 choices inputs result).
Proof. exact (exact lane_12 choices inputs result member_12). Qed.
Theorem iff63 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_24_63 choices (phase inputs) (C.final_state result) <->scope lane_13 choices inputs result).
Proof. exact (exact lane_13 choices inputs result member_13). Qed.
Theorem iff62 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_25_62 choices (phase inputs) (C.final_state result) <->scope lane_14 choices inputs result).
Proof. exact (exact lane_14 choices inputs result member_14). Qed.
Theorem iff61 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_26_61 choices (phase inputs) (C.final_state result) <->scope lane_15 choices inputs result).
Proof. exact (exact lane_15 choices inputs result member_15). Qed.
Theorem iff60 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_27_60 choices (phase inputs) (C.final_state result) <->scope lane_16 choices inputs result).
Proof. exact (exact lane_16 choices inputs result member_16). Qed.
Theorem iff59 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_28_59 choices (phase inputs) (C.final_state result) <->scope lane_17 choices inputs result).
Proof. exact (exact lane_17 choices inputs result member_17). Qed.
Theorem iff58 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_29_58 choices (phase inputs) (C.final_state result) <->scope lane_18 choices inputs result).
Proof. exact (exact lane_18 choices inputs result member_18). Qed.
Theorem iff57 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_30_57 choices (phase inputs) (C.final_state result) <->scope lane_19 choices inputs result).
Proof. exact (exact lane_19 choices inputs result member_19). Qed.
Theorem iff56 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_31_56 choices (phase inputs) (C.final_state result) <->scope lane_20 choices inputs result).
Proof. exact (exact lane_20 choices inputs result member_20). Qed.
Theorem iff55 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_32_55 choices (phase inputs) (C.final_state result) <->scope lane_21 choices inputs result).
Proof. exact (exact lane_21 choices inputs result member_21). Qed.
Theorem iff54 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_33_54 choices (phase inputs) (C.final_state result) <->scope lane_22 choices inputs result).
Proof. exact (exact lane_22 choices inputs result member_22). Qed.
Theorem iff53 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_34_53 choices (phase inputs) (C.final_state result) <->scope lane_23 choices inputs result).
Proof. exact (exact lane_23 choices inputs result member_23). Qed.
Theorem iff52 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_35_52 choices (phase inputs) (C.final_state result) <->scope lane_24 choices inputs result).
Proof. exact (exact lane_24 choices inputs result member_24). Qed.
Theorem iff51 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_36_51 choices (phase inputs) (C.final_state result) <->scope lane_25 choices inputs result).
Proof. exact (exact lane_25 choices inputs result member_25). Qed.
Theorem iff50 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_37_50 choices (phase inputs) (C.final_state result) <->scope lane_26 choices inputs result).
Proof. exact (exact lane_26 choices inputs result member_26). Qed.
Theorem iff49 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_38_49 choices (phase inputs) (C.final_state result) <->scope lane_27 choices inputs result).
Proof. exact (exact lane_27 choices inputs result member_27). Qed.
Theorem iff48 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_39_48 choices (phase inputs) (C.final_state result) <->scope lane_28 choices inputs result).
Proof. exact (exact lane_28 choices inputs result member_28). Qed.
Theorem iff47 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_40_47 choices (phase inputs) (C.final_state result) <->scope lane_29 choices inputs result).
Proof. exact (exact lane_29 choices inputs result member_29). Qed.
Theorem iff46 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_41_46 choices (phase inputs) (C.final_state result) <->scope lane_30 choices inputs result).
Proof. exact (exact lane_30 choices inputs result member_30). Qed.
Theorem iff45 choices inputs result:generated_lo_run choices inputs=Some result ->lo_assumptions_along choices inputs ->
 (lo_assert_backend_wbu_checker_checker_assert_42_45 choices (phase inputs) (C.final_state result) <->scope lane_31 choices inputs result).
Proof. exact (exact lane_31 choices inputs result member_31). Qed.
End RFJointAncestry.
Definition ancestry_audit:=(
 @RFJointAncestry.masks,
 @RFJointAncestry.locate,
 @RFJointAncestry.active_read,
 @RFJointAncestry.selected_read,
 @RFJointAncestry.Reference.integer,
 @RFJointAncestry.Reference.load_value,
 @RFJointAncestry.Reference.remaining,
 @RFJointAncestry.transfer,
 @RFJointAncestry.payload,
 @RFJointAncestry.active,
 @RFJointAncestry.archive,
 @RFJointAncestry.same_pair,
 @RFJointAncestry.replay,
 @RFJointAncestry.exact,
 @RFJointAncestry.iff45,
 @RFJointAncestry.iff46,
 @RFJointAncestry.iff47,
 @RFJointAncestry.iff48,
 @RFJointAncestry.iff49,
 @RFJointAncestry.iff50,
 @RFJointAncestry.iff51,
 @RFJointAncestry.iff52,
 @RFJointAncestry.iff53,
 @RFJointAncestry.iff54,
 @RFJointAncestry.iff55,
 @RFJointAncestry.iff56,
 @RFJointAncestry.iff57,
 @RFJointAncestry.iff58,
 @RFJointAncestry.iff59,
 @RFJointAncestry.iff60,
 @RFJointAncestry.iff61,
 @RFJointAncestry.iff62,
 @RFJointAncestry.iff63,
 @RFJointAncestry.iff64,
 @RFJointAncestry.iff65,
 @RFJointAncestry.iff66,
 @RFJointAncestry.iff67,
 @RFJointAncestry.iff68,
 @RFJointAncestry.iff69,
 @RFJointAncestry.iff70,
 @RFJointAncestry.iff71,
 @RFJointAncestry.iff72,
 @RFJointAncestry.iff73,
 @RFJointAncestry.iff74,
 @RFJointAncestry.iff75).
Print Assumptions ancestry_audit.
