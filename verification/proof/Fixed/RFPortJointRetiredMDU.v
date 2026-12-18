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
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
From NutFixed Require Import RFPortJointDivide RFPortJointDividerClock RFPortJointMultiply RFPortJointRegisterHeld RFPortJointRegisterTags RFPortJointRegisterKind.
From NutFixed Require Import RFPortJointRegisterMDU RFPortJointUnitCapture RFPortJointWindow
 RFPortJointDivHistory RFPortJointMulPhase RFPortJointMulSignals RFPortJointNoAGates.
From NutFixed Require Import RFPortJointDivLedger RFPortJointDivInputs RFPortJointDivCount RFPortJointDivPrepare.
From NutFixed Require Import RFPortSignedOutput RFPortSignedRemainderOutput RFPortSignedReferenceCore.
From NutFixed Require Import RFPortJointIssuePayload RFPortJointSourceValues RFPortJointEffects RFPortJointActive
 RFPortJointEnableOrigin RFPortJointBus RFPortJointWBEnable RFPortJointWriteAtEX RFPortJointMulHistory RFPortJointDivTiming
 RFPortJointDivSkipBound RFPortJointUnsignedOwner RFPortSignedOwner RFPortSignedWordOwner RFPortJointOperands
 CSRPortIssueCapture CSRPortIssueRegisters RFPortForwardIssue.
Module RFJointRetiredMDU.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointDivSkipBound RFJointDivide.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation fmt:=RFJointDividerFormat.format.
Definition setup_now k a b :=
 if DUTDivideControl.signed (tag k) then RFSignedOwner.setup a b else RFJointUnsignedOwner.setup a b.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Theorem scheduled k a b z:
 RFJointDivLedger.launch x ->
 Store.acc 76045%num x=from_nat 7 (tag k) ->
 (Store.acc 79605%num x=a /\ Store.acc 79603%num x=b) ->
 Store.acc 79603%num y=b ->
 RFJointDivLedger.controls false z -> RFJointDivLedger.amount y z ->
 size (Store.acc 79712%num z) = 6 ->
 setup_now k a b (RFJointDivCount.count z) z.
Proof.
 move=> [Fire Held] Code Pair Same Shift Amt W.
 have Launched:is_zero (Store.acc 79738%num x)=false by rewrite Fire.
 have Bounds:=proj1 (RFJointDivCount.limits _ W).
 have In:=RFJointDivPrepare.cases k. unfold setup_now.
 case E:(DUTDivideControl.signed (tag k)) in In |- *.
 - have Capture:RFSignedOwner.saved a b y.
   { case:In=> D.
     - exact (RFSignedOwner.capture v w a b (conj Launched (conj (ex_intro _ (tag k) (conj D Code)) Pair))).
     - exact (RFSignedWordOwner.capture v w a b (conj Launched (conj (ex_intro _ (tag k) (conj D Code)) Pair))). }
   have [A [B [_ [_ [Q P]]]]]:=Capture.
   have Zero:to_Zpos (absB b)=0%Z <-> Store.acc 79603%num y=zeros 64 by rewrite Same;exact (abs_zero b B).
   have WidthA:size (absB a)=64 by rewrite size_absB A.
   have WidthB:size (absB b)=64 by rewrite size_absB B.
   exact (conj Shift (conj W (conj Logic.eq_refl (conj Bounds
     (RFJointDivSkipBound.actual w z _ _ Amt WidthA WidthB P Q Zero))))).
 - have Capture:=RFJointUnsignedOwner.capture v w a b
      (conj Launched (conj (ex_intro _ (tag k) (conj In Code)) Pair)).
   have [A [B [_ [_ [Q P]]]]]:=Capture.
   have Zero:to_Zpos b=0%Z <-> Store.acc 79603%num y=zeros 64 by rewrite Same;exact (plain_zero b B).
   exact (conj Shift (conj W (conj Logic.eq_refl (conj Bounds
     (RFJointDivSkipBound.actual w z _ _ Amt A B P Q Zero))))).
Qed.
End Edges.
(* Replay the actual launch and skip. The first control edge records
   the operands, the second captures the shift amount. *)
Lemma full_schedule a b c tail n d past t l r:
 RFJointDivLedger.timeline a b c tail n d past ->
 List.In t [::4;6] ->Store.acc 76045%num a=from_nat 7 t ->
 (Store.acc 79605%num a=l /\ Store.acc 79603%num a=r) ->
 RFSignedOwner.setup l r (RFJointDivCount.count c) c ->
 RFSignedOwner.schedule l r (RFJointDivCount.count c) n d past.
Proof.
 move=> T In Code Data Setup.
 induction T as [y [Fire Held] [Off H] K Control Amount Width|i x y older T IH Idle Ctl N].
 - apply RFSignedOwner.shift;last exact Setup.
   apply RFSignedOwner.retained;last by rewrite Off.
   apply RFSignedOwner.born. split;first by rewrite Fire.
   exact (conj (ex_intro _ t (conj In Code)) Data).
 - exact (RFSignedOwner.iterate _ _ _ _ _ _ _ IH Ctl N).
Qed.
Lemma word_schedule a b c tail n d past t l r:
 RFJointDivLedger.timeline a b c tail n d past ->
 List.In t [::12;14] ->Store.acc 76045%num a=from_nat 7 t ->
 (Store.acc 79605%num a=l /\ Store.acc 79603%num a=r) ->
 RFSignedOwner.setup l r (RFJointDivCount.count c) c ->
 RFSignedWordOwner.schedule l r (RFJointDivCount.count c) n d past.
Proof.
 move=> T In Code Data Setup.
 induction T as [y [Fire Held] [Off H] K Control Amount Width|i x y older T IH Idle Ctl N].
 - apply RFSignedWordOwner.shift;last exact Setup.
   apply RFSignedWordOwner.retained;last by rewrite Off.
   apply RFSignedWordOwner.born. split;first by rewrite Fire.
   exact (conj (ex_intro _ t (conj In Code)) Data).
 - exact (RFSignedWordOwner.iterate _ _ _ _ _ _ _ IH Ctl N).
Qed.
Lemma unsigned_schedule a b c tail n d past t l r:
 RFJointDivLedger.timeline a b c tail n d past ->
 List.In t [::5;7;13;15] ->Store.acc 76045%num a=from_nat 7 t ->
 (Store.acc 79605%num a=l /\ Store.acc 79603%num a=r) ->
 RFJointUnsignedOwner.setup l r (RFJointDivCount.count c) c ->
 RFJointUnsignedOwner.schedule l r (RFJointDivCount.count c) n d past.
Proof.
 move=> T In Code Data Setup.
 induction T as [y [Fire Held] [Off H] K Control Amount Width|i x y older T IH Idle Ctl N].
 - apply RFJointUnsignedOwner.shift;last exact Setup.
   apply RFJointUnsignedOwner.retained;last by rewrite Off.
   apply RFJointUnsignedOwner.born. split;first by rewrite Fire.
   exact (conj (ex_intro _ t (conj In Code)) Data).
 - exact (RFJointUnsignedOwner.iterate _ _ _ _ _ _ _ IH Ctl N).
Qed.
Definition schedule k l r start d past :=
 let a:=fmt (tag k) l in let b:=fmt (tag k) r in
 match k with
 | DIV | REM=>RFSignedOwner.schedule a b start 64%Z d past
 | Word _=>RFSignedWordOwner.schedule a b start 64%Z d past
 | _=>RFJointUnsignedOwner.schedule a b start 64%Z d past
 end.
Lemma certified k a b c tail d past l r:
 RFJointDivLedger.timeline a b c tail 64%Z d past ->
 Store.acc 76045%num a=from_nat 7 (tag k) ->
 (Store.acc 79605%num a=fmt (tag k) l /\ Store.acc 79603%num a=fmt (tag k) r) ->
 setup_now k (fmt (tag k) l) (fmt (tag k) r) (RFJointDivCount.count c) c ->
 schedule k l r (RFJointDivCount.count c) d past.
Proof.
 move=> Tr Code Data Setup.
 destruct k as [| |[]|[]|[]].
 - exact (full_schedule _ _ _ _ _ _ _ 4 _ _ Tr ltac:(by left) Code Data Setup).
 - exact (full_schedule _ _ _ _ _ _ _ 6 _ _ Tr ltac:(right; by left) Code Data Setup).
 - exact (word_schedule _ _ _ _ _ _ _ 12 _ _ Tr ltac:(by left) Code Data Setup).
 - exact (word_schedule _ _ _ _ _ _ _ 14 _ _ Tr ltac:(right; by left) Code Data Setup).
 - exact (unsigned_schedule _ _ _ _ _ _ _ 5 _ _ Tr ltac:(by left) Code Data Setup).
 - exact (unsigned_schedule _ _ _ _ _ _ _ 7 _ _ Tr ltac:(right; by left) Code Data Setup).
 - exact (unsigned_schedule _ _ _ _ _ _ _ 13 _ _ Tr ltac:(right; right; by left) Code Data Setup).
 - exact (unsigned_schedule _ _ _ _ _ _ _ 15 _ _ Tr ltac:(right; right; right; by left) Code Data Setup).
Qed.
Definition quotient_or_remainder k l r:bits:=
 match k with
 | DIV=>FixedDIVMath.isa_calculate l r
 | REM=>RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate l r
 | Word RFSignedWord.DIVW=>SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate l r
 | Word RFSignedWord.REMW=>Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate l r)
 | Unsigned RFDivideUnsigned.DIVU=>ReferenceDIVUActualArithmetic.calculate l r
 | Unsigned RFDivideUnsigned.REMU=>ReferenceREMUActualArithmetic.calculate l r
 | UnsignedWord RFDivideUnsignedWord.DIVUW=>ReferenceDIVUWActualArithmetic.calculate l r
 | UnsignedWord RFDivideUnsignedWord.REMUW=>ReferenceREMUWActualArithmetic.calculate l r
 end.
Theorem arithmetic {choices phase prev sample states} (v:edge_view choices phase prev sample states)
  initial xs past n k l r:
 logged choices initial xs states (lane_store v::past) ->
 Store.acc 76045%num (lane_store v)=from_nat 7 (tag k) ->
 schedule k l r n (lane_store v) past ->
 Store.acc 76391%num (lane_store v)=quotient_or_remainder k l r.
Proof.
 move=> Log Code Steps. destruct k as [| |h|h|h].
 - have [Q [_ [Raw _]]]:=RFSignedOwner.result _ _ _ _ _ _ _ _ _ Log Steps.
   rewrite (DUTDIVSelectedResult.raw_result v Code) (DUTDividerQuotientSignRestoration.raw_quotient v) Q.
   exact (RFSignedDIV.sign_math _ l r (MDUDividerPackedObservation.low_width v) Raw).
 - have [_ [Sign [_ Raw]]]:=RFSignedOwner.result _ _ _ _ _ _ _ _ _ Log Steps.
   rewrite (DUTREMSelectedResult.raw_result v Code) (DUTDividerRemainderSignRestoration.raw_remainder v) Sign.
   apply (RFSignedREM.sign_math _ l r);last exact Raw.
   by rewrite (MDUDividerDatapathActual.remainder_slice v) size_extract.
 - have [Q [R0 [Div Rem]]]:=RFSignedWordOwner.result _ _ _ _ _ _ _ _ _ Log Steps. destruct h.
   + rewrite (DUTSignedWordControl.selected_word v 12 ltac:(by left) Code)
     (DUTDivideZeroResult.unword_quotient v 12 ltac:(do 2 right;by left) Code)
     (DUTDividerQuotientSignRestoration.raw_quotient v) Q.
     exact (RFSignedWord.quotient _ l r (MDUDividerPackedObservation.low_width v) Div).
   rewrite (DUTSignedWordControl.selected_word v 14 ltac:(right;by left) Code)
     (DUTSignedWordSelectedResult.unword_remainder v Code)
     (DUTDividerRemainderSignRestoration.raw_remainder v) R0.
   apply (RFSignedWord.remainder _ l r);last exact Rem.
   by rewrite (MDUDividerDatapathActual.remainder_slice v) size_extract.
 - have [SQ [SR0 Time]]:=RFJointUnsignedOwner.finish _ _ _ _ _ _ _ _ _ Log Steps.
   have [Q R0]:=RFDividerHistory.actual _ _ _ _ _ _ _ _ _ Log Time.
   destruct h;cbn [quotient_or_remainder].
   + rewrite (DUTDIVUSelectedResult.raw_result v Code) (DUTDividerOutputFacts.raw_quotient v SQ).
     apply to_Zpos_inj_ss.
     * by rewrite DIVU64UnsignedValue.calculate_width (MDUDividerPackedObservation.low_width v).
     * by rewrite RFDivideUnsigned.calculate_value Q.
   rewrite (DUTREMUSelectedResult.raw_result v Code) (DUTDividerUnsignedRemainder.raw_remainder v SR0).
   apply to_Zpos_inj_ss.
   + by rewrite REMU64UnsignedValue.calculate_width (MDUDividerDatapathActual.remainder_slice v) size_extract.
   + by rewrite REMU64UnsignedValue.calculate_value R0.
 - have [SQ [SR0 Time]]:=RFJointUnsignedOwner.finish _ _ _ _ _ _ _ _ _ Log Steps.
   have [Q R0]:=RFDividerHistory.actual _ _ _ _ _ _ _ _ _ Log Time.
   destruct h.
   all: change (to_Zpos (Store.acc 79733%num (lane_store v))=
      RFDividerHistory.quotient (to_Zpos (low 32 l ++zeros 32)) (to_Zpos (low 32 r ++zeros 32))) in Q.
   all: change (to_Zpos (Store.acc 79730%num (lane_store v))=
      RFDividerHistory.remainder (to_Zpos (low 32 l ++zeros 32)) (to_Zpos (low 32 r ++zeros 32))) in R0.
   all: rewrite !RFJointDivide.positive in Q R0.
   + rewrite (DUTUnsignedWordControl.selected_word v 13 ltac:(by left) Code)
       (DUTDivideZeroResult.unword_quotient v 13 ltac:(do 3 right;by left) Code)
       (DUTDividerOutputFacts.raw_quotient v SQ).
     exact (UnsignedWordResultAgreement.quotient _ l r Q).
   rewrite (DUTUnsignedWordControl.selected_word v 15 ltac:(right;by left) Code)
     (DUTUnsignedWordSelectedResult.unword_remainder v Code)
     (DUTDividerUnsignedRemainder.raw_remainder v SR0).
   exact (UnsignedWordResultAgreement.remainder _ l r R0).
Qed.
Local Notation origin:=RFJointIssuePayload.issued.
Local Notation operand:=RFJointIssuePayload.operand.
Local Notation divbit:=RFJointMulSignals.division.
Lemma skip newer tail:List.Forall RFJointRegisterHeld.held newer ->
 origin (newer++tail)=origin tail.
Proof.
 move=> H. induction H as [|a rest Hold More IH];first reflexivity.
 change ((if is_zero (Store.acc 8924%num a) then origin (rest++tail) else Some (a,rest++tail))=origin tail).
 by rewrite Hold.
Qed.
Lemma older_origin d older newer z tail:
 d::older=newer++z::tail ->
 List.Forall RFJointRegisterHeld.held (behead (newer++[::z])) ->
 origin older=origin tail.
Proof.
 move=> Eq Held. have Cut:older=behead (newer++[::z])++tail.
 { have E:=f_equal (@behead Store.t) Eq.
   cbn [behead] in E. rewrite E. destruct newer;first reflexivity. cbn [cat behead]. by rewrite -catA. }
 rewrite Cut. exact (skip _ _ Held).
Qed.
Section Proof.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma launch_operands xs states d older issue oldtail k a b c tail:
 logged choices start xs states (d::older) ->
 origin older=Some (issue,oldtail) ->
 Store.acc 76045%num d=from_nat 7 (tag k) ->
 RFJointDivLedger.timeline a b c tail 64%Z d older ->
 schedule k (operand false older) (operand true older) (RFJointDivCount.count c) d older.
Proof.
 move=> Mid Pick Tag Tr.
 have [steps [Cut [Held Born]]]:=RFJointDivInputs.archive _ _ _ _ _ _ Tr.
 have [_ [_ [_ [Start [_ [Shift [Amt Width]]]]]]]:=RFJointDivLedger.source _ _ _ _ _ _ _ Tr.
 have Info z newer tail0 (E:d::older=newer++z::tail0)
  (H:List.Forall RFJointRegisterHeld.held (behead (newer++[::z]))) :
  Store.acc 76045%num z=from_nat 7 (tag k) /\
  Store.acc 79605%num z=fmt (tag k) (operand false older) /\
  Store.acc 79603%num z=fmt (tag k) (operand true older).
 { have Code:=Logic.eq_trans (RFJointRegisterHeld.launch choices start d newer z tail0 _ _ _ Mid E H) Tag.
   split;first exact Code.
   have Retained:=older_origin _ _ _ _ _ E H.
   have [p [st At]]:=RFProduct.suffix _ _ _ _ _ Mid newer (z::tail0) E.
   have Take r:=RFJointIssuePayload.buses _ _ _ Init _ _ _ _ _ _ At (Logic.eq_trans (Logic.eq_sym Retained) Pick) true r.
   have Left:Store.acc 76047%num z=operand false older by rewrite /operand Retained;exact (Take false).
   have Right:Store.acc 76046%num z=operand true older by rewrite /operand Retained;exact (Take true).
   have [p0 [st0 [j [v [_ [Z _]]]]]]:=RFProduct.peel _ _ _ _ _ _ At.
   subst z. rewrite -Left -Right.
   exact (conj (RFJointDividerFormat.selected v false _ (tags k) Code)
     (RFJointDividerFormat.selected v true _ (tags k) Code)). }
 have [Code A0]:=Info a (d::steps++[::c;b]) tail ltac:(by rewrite Cut /= -catA)
   ltac:(change (List.Forall RFJointRegisterHeld.held ((steps++[::c;b])++[::a]));by rewrite -catA).
 have Hb:List.Forall RFJointRegisterHeld.held ((steps++[::c])++[::b]).
 { rewrite -catA. apply (proj2 (List.Forall_app _ _ _)).
   have [S H]:=proj1 (List.Forall_app _ _ _) Held. split;first exact S.
   constructor;first exact (List.Forall_inv H). constructor;first exact (List.Forall_inv (List.Forall_inv_tail H)). constructor. }
 have [_ [_ B]]:=Info b (d::steps++[::c]) (a::tail) ltac:(by rewrite Cut /= -catA) Hb.
 have [p0 [s0 L]]:=RFProduct.suffix _ _ _ _ _ Mid (d::steps++[::c]) (b::a::tail)
   ltac:(by rewrite Cut /= -catA).
 have [pb [sb [ib [vb [Lb [Eb _]]]]]]:=RFProduct.peel _ _ _ _ _ _ L.
 have [pa [sa [ia [va [_ [Ea _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Lb.
 apply (certified _ _ _ _ _ _ _ _ _ Tr Code A0).
 rewrite Ea in Start,Code,A0. rewrite Eb in B,Amt.
 exact (scheduled va vb k _ _ c Start Code A0 B Shift Amt Width).
Qed.
Definition division_op (code:bits):option op:=
 if code==from_nat 7 4 then Some DIV else if code==from_nat 7 6 then Some REM else
 if code==from_nat 7 5 then Some (Unsigned RFDivideUnsigned.DIVU) else
 if code==from_nat 7 7 then Some (Unsigned RFDivideUnsigned.REMU) else
 if code==from_nat 7 12 then Some (Word RFSignedWord.DIVW) else
 if code==from_nat 7 14 then Some (Word RFSignedWord.REMW) else
 if code==from_nat 7 13 then Some (UnsignedWord RFDivideUnsignedWord.DIVUW) else
 if code==from_nat 7 15 then Some (UnsignedWord RFDivideUnsignedWord.REMUW) else None.
Lemma found code k:division_op code=Some k ->code=from_nat 7 (tag k).
Proof.
 unfold division_op. do 8 (case E:(code==_);first (move=> Q;have Same:=Some_inj Q;subst k;exact (elimT eqP E));clear E).
 discriminate.
Qed.
Definition division d older:=
 if division_op (Store.acc 76045%num d) is Some k then
  C.fit (Fuint 64) (quotient_or_remainder k (operand false older) (operand true older))
 else C.fit (Fuint 64) (Store.acc 8858%num d).
Lemma completed xs final d older issue tail:
 logged choices start xs final (d::older) ->origin older=Some (issue,tail) ->
 RFJointDivLedger.track 4 d older ->RFJointEffects.mdu_value d=division d older.
Proof.
 move=> Log Pick Time.
 have [a [b [c [rest Tr]]]]:=RFJointDivTiming.completed _ _ Time.
 have [p [prev [i [v [Previous [D _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst d. have ALU:=List.Forall_inv (RFALU.results _ _ _ _ _ Log).
 rewrite -(RFJointEffects.mdu_source v ALU) /division.
 case E:(division_op _)=>[k|];last reflexivity.
 have Code:=found _ _ E. have Steps:=launch_operands _ _ _ _ _ _ _ _ _ _ _ Log Pick Code Tr.
 have Value:=arithmetic v _ _ _ _ _ _ _ Log Code Steps.
 have Wire:=path_value (RFStorage.snapshot v) _ _ _ _ RFProduct.route.
 change (Store.acc 8858%num (lane_store v)=C.fit (Fuint 64) (Store.acc 76391%num (lane_store v))) in Wire.
 rewrite Wire Value fit_idempotent. reflexivity.
Qed.
(* A short multiplier history has no returned product. The absence
   case is proved impossible for a live MDU write below. *)
Definition mdu d older:option bits:=
 if divbit d then Some (division d older) else
 if older is _::_::_::launch::_ then
   Some (RFJointIssuePayload.mdu d (RFJointIssuePayload.product launch))
 else None.
Definition selected_value d older:=match RFJointUnitRange.lane_of (C.fit (Fuint 3) (Store.acc 8367%num d)) with
 | RFWriteback.MduLane=>mdu d older
 | _=>Some (RFJointIssuePayload.execute d older)
 end.
Lemma mdu_tag x:RFJointUnitRange.lane_of (C.fit (Fuint 3) x)=RFWriteback.MduLane ->
 C.fit (Fuint 3) x=from_nat 3 2.
Proof.
 rewrite /RFJointUnitRange.lane_of. case:(C.fit _ _ == _);first discriminate.
 case:(C.fit _ _ == _);first discriminate. case E:(C.fit _ _ == _);first exact (fun _=>elimT eqP E).
 case:(C.fit _ _ == _);discriminate.
Qed.
Lemma resolved xs rest final u w d older:
 samples inputs=xs++rest ->logged choices start xs final (u::w::d::older) ->
 Store.acc 75994%num d=[::true] -> is_zero (Store.acc 8856%num d)=false ->
 is_zero (Store.acc 8363%num d)=false ->
 selected_value d older=Some (RFJointIssuePayload.execute d older).
Proof.
 move=> Seq Log Live Fire On.
 unfold selected_value. case FU:(RFJointUnitRange.lane_of _);try reflexivity.
 have [p [prev [i [uv [Tail [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [r [st [a [v [Old [X [Eq3 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Full:samples inputs=r++a::j::i::rest by rewrite Seq Eq1 Eq2 Eq3 -!cats1 -!catA.
 have U0:=mdu_tag _ FU. subst d.
 have Size:=RFJointNoAGates.w8367 (RFStorage.snapshot v).
 have Unit:Store.acc 8367%num (lane_store v)=from_nat 3 2:=
   Logic.eq_trans (Logic.eq_sym (fit_at_width _ _ Size)) U0.
 rewrite /RFJointIssuePayload.execute FU /mdu.
 case D:(divbit (lane_store v)).
 - have Time:=RFJointDivHistory.window _ _ _ _ _ _ _ _ _ _ _ v Run Init Old Full Unit Live D Fire.
   have [issue Pulse]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Old On.
   rewrite -(RFJointIssuePayload.project older) in Pulse.
   case E:(origin older)=>[[i0 t0]|] in Pulse;last discriminate.
   have Done:=completed _ _ _ _ _ _ Mid E Time.
   rewrite -Done -(RFJointIssuePayload.four _ _ _ _ _ _ Mid). reflexivity.
 have [Bound _]:=RFJointMulHistory.window _ _ _ _ _ _ _ _ _ _ _ v Run Init Old Full Unit Live D Fire.
 destruct older as [|a0 [|b0 [|c0 [|launch tail]]]];try discriminate Bound. reflexivity.
Qed.
Definition picked e w tail:=
 if wrote (index e) w then
   if tail is d::older then selected_value d older else None
 else Some (RFJointSourceValues.d_hold e w tail).
Lemma actual xs rest final e u w tail:
 samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 picked e w tail=Some (RFJointIssuePayload.winner e w tail).
Proof.
 move=> Seq Log.
 have Rule:RFJointActive.current
   (fun e u w tail=>picked e w tail=Some (RFJointIssuePayload.winner e w tail)) e u (w::tail).
 { destruct tail as [|d older];first exact Logic.I. move=> Live Fire Owner EX.
   right. rewrite /picked /RFJointIssuePayload.winner.
   case Write:(wrote (index e) w);last reflexivity.
   have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
   have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
   unfold RFJointActive.valid in Live. rewrite E2 in Live.
   have [_ W0]:=RFJointWriteAtEX.actual v0 v1 v2 (index e) Live.
   rewrite E1 W0 /RFJointWriteAtEX.writes (RFJointWBEnable.enabled (RFStorage.snapshot v0)) in Write.
   apply (resolved _ _ _ _ _ _ _ Seq Log EX Fire).
   rewrite E0. case H:(is_zero (Store.acc 8363%num (lane_store v0))) in Write |- *;last reflexivity.
   discriminate Write. }
 have Done:=RFJointActive.step _ _ _ _ _ _ _ _ _ Init Log Rule.
 case:Done=>[[Ref Miss]|Good];last exact Good.
 rewrite /picked /RFJointIssuePayload.winner Miss. reflexivity.
Qed.
Definition required e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else (~RFJointSourceValues.recognized e u w tail ->
       picked e w tail=Some (RFJointSourceValues.r_winner e u w tail)).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then required e u w tail (remaining e past) else True
 else True.
Lemma replay e stores:forall xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointIssuePayload.remaining e stores <->remaining e stores).
Proof.
 elim:stores=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointIssuePayload.needed e u w tail (RFJointIssuePayload.remaining e (w::tail)) <->
   required e u w tail (remaining e (w::tail))).
 unfold required,RFJointIssuePayload.needed.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 rewrite (actual _ _ _ e _ _ _ Seq Log). split.
 - move=> H Bad. exact (f_equal (@Some bits) (H Bad)).
 move=> H Bad. exact (Some_inj (H Bad)).
Qed.
End Proof.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 CheckerRows.CheckerRows.enabled (CheckerWiring.target (path e)) choices (phase inputs) state ->remaining e stores.
Theorem exact e choices inputs result:List.In e lanes ->generated_lo_run choices inputs=Some result ->
 (property (CheckerWiring.target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result).
Proof.
 move=> Member Run. refine (iff_trans (RFJointIssuePayload.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run _ Initial e _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run _ Initial e _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
End RFJointRetiredMDU.
Definition retired_mdu_audit:=(
 @RFJointRetiredMDU.scheduled,
 @RFJointRetiredMDU.full_schedule,
 @RFJointRetiredMDU.word_schedule,
 @RFJointRetiredMDU.unsigned_schedule,
 @RFJointRetiredMDU.certified,
 @RFJointRetiredMDU.arithmetic,
 @RFJointRetiredMDU.skip,
 @RFJointRetiredMDU.older_origin,
 @RFJointRetiredMDU.launch_operands,
 @RFJointRetiredMDU.found,
 @RFJointRetiredMDU.completed,
 @RFJointRetiredMDU.mdu_tag,
 @RFJointRetiredMDU.resolved,
 @RFJointRetiredMDU.actual,
 @RFJointRetiredMDU.replay,
 @RFJointRetiredMDU.exact).
Print Assumptions retired_mdu_audit.
