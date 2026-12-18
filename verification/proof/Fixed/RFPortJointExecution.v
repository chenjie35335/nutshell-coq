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
Module RFJointExecution.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointEffects RFArithmetic RFWriteback ForwardNodes.ForwardNodes RFJointSignature.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes.
Local Notation operand:=RFJointIssuePayload.operand.
Local Notation divcode:=RFJointRetiredMDU.division_op.
Local Notation issued:=RFJointIssuePayload.issued.
Local Notation data:=RFJointImmediateSource.data.
Local Notation dut:=RFJointCSRReturn.dut.
Definition transmitted b older:=if RFCSRIssue.issued older is Some issue then RFJointWBIssue.sent b issue else [::].
Definition unit_tag:=transmitted RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Unit.
Definition operation:=transmitted RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Func.
Definition instruction:=transmitted RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Inst.
Definition wide i:=extract 1 0 (C.fit (Fuint 64) i)==[::true;true].
Definition arithmetic (t lhs rhs:bits):=
 if t==from_nat 7 4 then C.fit (Fuint 64) (evaluate XorOp lhs rhs) else
 if t==from_nat 7 6 then C.fit (Fuint 64) (evaluate OrOp lhs rhs) else
 if t==from_nat 7 7 then C.fit (Fuint 64) (evaluate AndOp lhs rhs) else
 if t==from_nat 7 64 then C.fit (Fuint 64) (evaluate AddOp lhs rhs) else
 if t==from_nat 7 8 then C.fit (Fuint 64) (evaluate SubOp lhs rhs) else
 if t==from_nat 7 1 then C.fit (Fuint 64) (ReferenceSLLActualArithmetic.calculate lhs rhs) else
 if t==from_nat 7 5 then C.fit (Fuint 64) (ReferenceSRLActualArithmetic.calculate lhs rhs) else
 if t==from_nat 7 13 then C.fit (Fuint 64) (ReferenceSRAActualArithmetic.calculate lhs rhs) else
 if t==from_nat 7 96 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.addB_ext lhs rhs)) else
 if t==from_nat 7 40 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (RFSub.dut_sub64_result65 lhs rhs)) else
 if t==from_nat 7 33 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SLLWArithmeticFacts.SLLWArithmeticFacts.unword lhs rhs)) else
 if t==from_nat 7 37 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRLWArithmeticFacts.SRLWArithmeticFacts.unword lhs rhs)) else
 if t==from_nat 7 45 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRAWArithmeticFacts.SRAWArithmeticFacts.unword lhs rhs)) else
 if t==from_nat 7 2 then C.fit (Fuint 64) (zext 63 [::(to_Z lhs <? to_Z rhs)%Z]) else
 if t==from_nat 7 3 then C.fit (Fuint 64) (zext 63 [::(to_Zpos lhs <? to_Zpos rhs)%Z]) else
 zeros 64.
Lemma ordinary x t a b:Store.acc 76115%num x=t ->t \in map (from_nat 7) RFJointDecodePair.alu_tags ->
 RFJointIssuePayload.alu x a b=arithmetic t a b.
Proof.
 move=> Tag. rewrite /RFJointIssuePayload.alu Tag /RFJointDecodePair.alu_tags /= !in_cons.
 do 15 (move/orP=>[/eqP->|];first reflexivity). discriminate.
Qed.
Definition alu t i older:=if extract 4 4 t==[::true] then
 RFJointLinkReturn.plus (RFJointLinkReturn.origin older) (wide i)
 else arithmetic t (operand false older) (operand true older).
Definition product (t a b:bits):=
 if t==from_nat 7 0 then low 64 (evaluate MulLo a b) else
 if t==from_nat 7 3 then low 64 (evaluate MulHi a b) else
 if t==from_nat 7 1 then low 64 (RFMulMore.calculate RFMulMore.MULH a b) else
 if t==from_nat 7 2 then low 64 (RFMulMore.calculate RFMulMore.MULHSU a b) else
 low 64 (RFMulMore.calculate RFMulMore.MULW a b).
Definition mdu t older:=
 if divcode t is Some k then C.fit (Fuint 64) (RFJointRetiredMDU.quotient_or_remainder k (operand false older) (operand true older))
 else product t (operand false older) (operand true older).
Lemma split_m t:t \in map (from_nat 7) RFJointDecodePair.mdu_tags ->
 is_true (if nth false t 2 then (if divcode t is Some _ then true else false)
 else (if divcode t is Some _ then false else true) && (t \in map (from_nat 7) [::0;1;2;3;8])).
Proof.
 rewrite /RFJointDecodePair.mdu_tags /= !in_cons.
 do 13 (move/orP=>[/eqP->|];first reflexivity). discriminate.
Qed.
Lemma special choices initial xs states s4 s3 s2 s1 s0 rest k:
 logged choices initial xs states (s4::s3::s2::s1::s0::rest) ->
 Store.acc 76045%num s0 = from_nat 7 (RFMulMore.tag k) ->
 Store.acc 76045%num s4 = from_nat 7 (RFMulMore.tag k) ->
 low 64 (Store.acc 8858%num s4)=low 64 (RFMulMore.calculate k (Store.acc 76047%num s0) (Store.acc 76046%num s0)).
Proof.
 move=> Log Start Finish.
 have [p4 [st3 [i4 [v4 [L3 [E4 [r [te [Snapshot Eq]]]]]]]]] := RFProduct.peel _ _ _ _ _ _ Log.
 have [p3 [st2 [i3 [v3 [L2 _]]]]] := RFProduct.peel _ _ _ _ _ _ L3.
 have [p2 [st1 [i2 [v2 [L1 _]]]]] := RFProduct.peel _ _ _ _ _ _ L2.
 have [p1 [st0 [i1 [v1 [L0 _]]]]] := RFProduct.peel _ _ _ _ _ _ L1.
 have [p0 [older [i0 [v0 [_ [E0 _]]]]]] := RFProduct.peel _ _ _ _ _ _ L0.
 have Wire := path_value Snapshot _ _ _ _ RFProduct.route. rewrite Eq in Wire.
 rewrite Wire -!fit_uint_low fit_idempotent.
 subst s4 s0.
 rewrite (RFMulMore.product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 k Start Finish). reflexivity.
Qed.
Lemma multiplying choices initial xs states s4 s3 s2 s1 s0 rest t:
 logged choices initial xs states (s4::s3::s2::s1::s0::rest) ->
 Store.acc 76045%num s0=t -> Store.acc 76045%num s4=t ->
 t \in map (from_nat 7) [::0;1;2;3;8] ->
 low 64 (Store.acc 8858%num s4)=product t (Store.acc 76047%num s0) (Store.acc 76046%num s0).
Proof.
 move=> Log. rewrite /= !in_cons. move=> Start Finish.
 move/orP=>[/eqP E|];first (rewrite E in Start Finish |- *;exact (RFProduct.window _ _ _ _ _ _ _ _ _ _ false Log Start Finish)).
 move/orP=>[/eqP E|];first (rewrite E in Start Finish |- *;exact (special _ _ _ _ _ _ _ _ _ _ RFMulMore.MULH Log Start Finish)).
 move/orP=>[/eqP E|];first (rewrite E in Start Finish |- *;exact (special _ _ _ _ _ _ _ _ _ _ RFMulMore.MULHSU Log Start Finish)).
 move/orP=>[/eqP E|];first (rewrite E in Start Finish |- *;exact (RFProduct.window _ _ _ _ _ _ _ _ _ _ true Log Start Finish)).
 move/orP=>[/eqP E|];first (rewrite E in Start Finish |- *;exact (special _ _ _ _ _ _ _ _ _ _ RFMulMore.MULW Log Start Finish)).
 discriminate.
Qed.
Lemma width {choices phase prev i final} (v:edge_view choices phase prev i final):
 Store.acc 80960%num (lane_store v)=[::wide (Store.acc 8408%num (lane_store v))].
Proof.
 pose snap:=RFStorage.snapshot v.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointJumpWidth.m80960)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 rewrite (CSRPortIFUBranchSteps.CSRPortIFUBranchSteps.widths snap 80785%num 1 ltac:(vm_compute;reflexivity)) in E.
 have B:=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.compressed v.
 unfold CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small,lane_store in B.
 unfold wide,lane_store. rewrite E B. case:(extract _ _ _ == _);reflexivity.
Qed.
Local Notation returned:=MemoryPayloadBus.MemoryPayloadBus.returned.
Definition load x past:=
 if is_zero (Store.acc 80519%num x) then C.fit (Fuint 64) (returned past)
 else if past is y::older then C.fit (Fuint 64) (EventReplayNarrow.result x
    (C.fit (Fuint 64) (Store.acc 80172%num y)) (C.fit (Fuint 64) (returned older)))
 else zeros 64.
Definition output x older:=match RFJointUnitRange.lane_of (unit_tag older) with
 | AluLane=>alu (operation older) (instruction older) older
 | MduLane=>mdu (operation older) older
 | LsuLane=>C.fit (Fuint 64) (load x older)
 | CsrLane=>RFJointCSRHistory.from_d x older (RFJointCSRReturn.carried older)
 | MouLane=>zeros 64 end.
Definition producer e w tail:=if wrote (index e) w then
 if tail is x::older then output x older else zeros 64
 else RFJointSourceValues.d_hold e w tail.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma launched xs final x older t:
 logged choices start xs final (x::older) ->
 (exists z,RFCSRIssue.issued older=Some z) ->
 RFJointMulPhase.previous 4 older -> Store.acc 76045%num x=t ->
 t \in map (from_nat 7) [::0;1;2;3;8] ->
 low 64 (Store.acc 8858%num x)=product t (operand false older) (operand true older).
Proof.
 move=> Log [z Pick] [Bound Holds] Tag Known.
 destruct older as [|a [|b [|c [|launch tail]]]];try discriminate Bound.
 cbn [take] in Holds. rewrite take0 in Holds.
 have Held:=RFJointRegisterHeld.launch choices start x [::x;a;b;c] launch tail _ _ _ Log Logic.eq_refl Holds.
 have Skip:=RFJointRetiredMDU.skip [::a;b;c;launch] tail Holds.
 change (issued (a::b::c::launch::tail)=issued tail) in Skip.
 rewrite -(RFJointIssuePayload.project _) Skip in Pick.
 case At:(issued tail)=>[[owner prior]|] in Pick;last discriminate.
 have [p4 [st3 [i4 [v4 [L3 _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [p3 [st2 [i3 [v3 [L2 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L3.
 have [p2 [st1 [i2 [v2 [L1 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L2.
 have [pt [st0 [it [v1 [L0 _]]]]]:=RFProduct.peel _ _ _ _ _ _ L1.
 have B:=RFJointIssuePayload.buses _ _ _ Init _ _ _ _ _ _ L0 At true.
 have Left:Store.acc 76047%num launch=operand false tail:=B false.
 have Right:Store.acc 76046%num launch=operand true tail:=B true.
 rewrite (multiplying _ _ _ _ _ _ _ _ _ _ _ Log (Logic.eq_trans Held Tag) Tag Known) Left Right.
 by rewrite /RFJointIssuePayload.operand Skip.
Qed.
Lemma unit_alu u:RFJointUnitRange.lane_of u=AluLane ->u=from_nat 3 0.
Proof.
 rewrite /RFJointUnitRange.lane_of. case E:(u==_);first exact (fun _=>elimT eqP E).
 do 3 (case:(u==_);first discriminate). discriminate.
Qed.
Lemma evaluated xs rest final u w x older:
 samples inputs=xs++rest ->logged choices start xs final (u::w::x::older) ->
 Store.acc 75994%num x=[::true] -> is_zero (Store.acc 8856%num x)=false ->
 is_zero (Store.acc 8363%num x)=false ->
 RFJointCSRReturn.source x older=Some (computed x) ->
 RFJointCSRReturn.source x older=Some (output x older).
Proof.
 move=> Seq Log Live Fire On Raw.
 have [p [prev [i [uv [Tail [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [r [st [a [v [Old [X [Eq3 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Mid.
 have Full:samples inputs=r++a::j::i::rest by rewrite Seq Eq1 Eq2 Eq3 -!cats1 -!catA.
 have Cut:samples inputs=q++j::i::rest by rewrite Seq Eq1 Eq2 -!cats1 -!catA.
 subst x. pose snap:=RFStorage.snapshot v.
 have [issue Pick]:=RFJointEnableOrigin.issue _ _ _ _ Init _ _ _ _ _ v Old On.
 have Held:=RFJointWBIssue.history _ _ _ _ Pick _ _ _ _ _ v Old.
 have Known:=RFJointDecodeWindow.actual _ _ _ _ Init _ _ _ _ _ v Old On.
 have /andP[/andP[A M] L0]:=Known.
 have U:unit_tag older=Store.acc 8367%num (lane_store v).
 { rewrite /unit_tag /transmitted Pick. symmetry. exact (Held RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Unit). }
 have T:operation older=Store.acc 8366%num (lane_store v).
 { rewrite /operation /transmitted Pick. symmetry. exact (Held RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Func). }
 have I0:instruction older=Store.acc 8408%num (lane_store v).
 { rewrite /instruction /transmitted Pick. symmetry. exact (Held RFPortJointWBIssueRegisters.RFPortJointWBIssueRegisters.Inst). }
 have Size:=fit_at_width _ _ (RFJointNoAGates.w8367 snap).
 have Code:=fit_at_width _ _ (RFJointNoAGates.w8366 snap).
 have ALU:=List.Forall_inv (RFALU.results _ _ _ _ _ Mid).
 rewrite /output U T I0.
 case FU:(RFJointUnitRange.lane_of (Store.acc 8367%num (lane_store v))).
 - have Permitted:=elimT implyP A (introT eqP (unit_alu _ FU)).
   have Tag:=path_value snap _ _ _ _ RFJointLinkReturn.alu.
   change (Store.acc 76115%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Tag.
   rewrite Code in Tag. rewrite Raw /alu.
   case Bit:(extract 4 4 (Store.acc 8366%num (lane_store v))==[::true]).
   + have SetBit:extract 4 4 (Store.acc 76115%num (lane_store v))=[::true] by rewrite Tag (elimT eqP Bit).
     have Jump:=RFJointLinkReturn.jump choices v _ ALU SetBit (width v).
     rewrite /computed Size FU /performance Jump (RFJointLinkReturn.saved _ _ _ Init _ _ _ _ Mid On). reflexivity.
   rewrite Bit orbF in Permitted.
   rewrite (RFJointIssuePayload.issued_result _ _ _ Init _ _ _ _ Mid On) /RFJointIssuePayload.execute Size FU.
   by rewrite (ordinary _ _ _ _ Tag Permitted).
 - have [SC AMO]:=EventReplayLSURead.quiet _ _ _ Init Along _ _ _ _ _ Mid Cut.
   rewrite /RFJointCSRReturn.source /RFJointLoadReturn.output Size FU /RFJointLoadReturn.response SC AMO /load.
   case:(is_zero (Store.acc 80519%num (lane_store v)));first reflexivity.
   destruct older as [|y prior];first discriminate Pick.
   exact (f_equal Some (f_equal (C.fit (Fuint 64)) (f_equal (C.fit (Fuint 64))
     (EventReplayNarrow.actual v (C.fit (Fuint 64) (Store.acc 80172%num y)) (C.fit (Fuint 64) (returned prior)))))).
 - have Unit:Store.acc 8367%num (lane_store v)=from_nat 3 2.
   { apply (Logic.eq_trans (Logic.eq_sym Size)). apply RFJointRetiredMDU.mdu_tag. by rewrite Size. }
   have Permitted:=elimT implyP M (introT eqP Unit).
   have Part:=split_m _ Permitted.
   have Tag:=path_value snap _ _ _ _ RFJointRegisterHeld.path.
   change (Store.acc 76045%num (lane_store v)=C.fit (Fuint 7) (Store.acc 8366%num (lane_store v))) in Tag.
   rewrite Code in Tag.
   case D:(RFJointMulSignals.division (lane_store v)).
   + rewrite /RFJointCSRReturn.source /RFJointLoadReturn.output /RFJointRetiredMDU.selected_value Size FU
       /RFJointRetiredMDU.mdu D /RFJointRetiredMDU.division Tag /mdu.
     rewrite /RFJointMulSignals.division Tag in D. rewrite D in Part.
     case K:(divcode _) => [k|] in Part |- *;first reflexivity. discriminate.
   have Time:=RFJointMulHistory.window _ _ _ _ _ _ _ _ _ _ _ v Run Init Old Full Unit Live D Fire.
   rewrite /RFJointMulSignals.division Tag in D. rewrite D in Part.
   have /andP[No K]:=Part.
   have Value:=launched _ _ _ _ _ Mid (ex_intro _ issue Pick) Time Tag K.
   rewrite Raw /computed Size FU /performance -(mdu_source v ALU) fit_uint_low Value /mdu.
   case Op:(divcode _) => [k|] in No |- *;last reflexivity. discriminate.
 - rewrite /RFJointCSRReturn.source Size FU.
   by rewrite (RFJointCSRHistory.cpu_at _ _ _ Run _ Init _ _ _ _ _ Mid Cut).
 by rewrite Raw /computed Size FU.
Qed.
Lemma actual xs rest final e u w tail:samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 dut e w tail=Some (producer e w tail).
Proof.
 move=> Seq Log.
 have Raw:dut e w tail=Some (RFJointSourceValues.d_winner e w tail).
 { rewrite -(RFJointCSRReturn.on_write _ _ _ Init _ _ e _ _ _ Log)
   -(RFJointLoadReturn.physical_value _ _ _ Init _ _ e _ _ _ Log)
   (RFJointRetiredMDU.actual _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointIssuePayload.actual _ _ _ Init _ _ e _ _ _ Log). reflexivity. }
 have Rule:RFJointActive.current
   (fun e u w tail=>dut e w tail=Some (producer e w tail)) e u (w::tail).
 { destruct tail as [|x older];first exact Logic.I. move=> Live Fire Owner EX.
   right. rewrite /RFJointCSRReturn.dut /producer.
   case Write:(wrote (index e) w);last reflexivity.
   rewrite /RFJointCSRReturn.dut /RFJointSourceValues.d_winner Write /captured Owner in Raw.
   have [p2 [s1 [i2 [v2 [T2 [E2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [p1 [s0 [i1 [v1 [T1 [E1 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T2.
   have [p0 [s [i0 [v0 [T0 [E0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ T1.
   unfold RFJointActive.valid in Live. rewrite E2 in Live.
   have [_ W0]:=RFJointWriteAtEX.actual v0 v1 v2 (index e) Live.
   rewrite E1 W0 /RFJointWriteAtEX.writes (RFJointWBEnable.enabled (RFStorage.snapshot v0)) in Write.
   refine (evaluated _ _ _ _ _ _ _ Seq Log EX Fire _ Raw).
   rewrite E0. case H:(is_zero (Store.acc 8363%num (lane_store v0))) in Write |- *;last reflexivity.
   discriminate Write. }
 have Done:=RFJointActive.step _ _ _ _ _ _ _ _ _ Init Log Rule.
 case:Done=>[[Ref Miss]|Good];last exact Good.
 rewrite /RFJointCSRReturn.dut /producer Miss. reflexivity.
Qed.
Definition rest_keys:=[::53057%num;53731%num;56794%num;57485%num;59253%num;59654%num;63066%num;63466%num;63866%num;64269%num;64656%num;56232%num;65185%num;65334%num].
Definition covered k:=if RFJointImmediateSource.operation k is Some _ then true
 else if RFJointCSRReturn.form_of k is Some _ then true else k \in rest_keys.
Lemma partition:all (fun c=> (RFJointISACatalog.covered (sink c)) ==> covered (sink c)) columns.
Proof. vm_compute;reflexivity. Qed.
Lemma represented_row {phase prev i final} (v:edge_view choices phase prev i final) e k:
 selected e (lane_store v)=Some k ->covered k.
Proof.
 move=> Sel. have Live:=RFJointLinkReturn.valid _ _ _ Sel. rewrite /selected Live in Sel.
 have [r [In [Id A]]]:=RFJointLinkReturn.target _ _ _ _ Sel.
 have [c [K [D G]]]:=RFJointSignatureOne.cause r In A.
 have Good:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ partition K.
 rewrite -Id D. exact (elimT implyP Good (RFJointISACatalog.live (RFStorage.snapshot v) _ K G)).
Qed.
Definition lane_load o u past:=low 64 (ReferenceLoads.calculate o
 (RefLoadShiftMath.read_shift (RFJointLoadReturn.requested o u past) (RFJointLoadReturn.load_word u past))).
Definition rest_value k u past:=
 if k==53057%num then lane_load ReferenceLoads.CLDSP u past else
 if k==53731%num then lane_load ReferenceLoads.CLD u past else
 if k==56794%num then lane_load ReferenceLoads.CLWSP u past else
 if k==57485%num then lane_load ReferenceLoads.CLW u past else
 if k==59253%num then lane_load ReferenceLoads.LD u past else
 if k==59654%num then lane_load ReferenceLoads.LWU u past else
 if k==63066%num then lane_load ReferenceLoads.LHU u past else
 if k==63466%num then lane_load ReferenceLoads.LBU u past else
 if k==63866%num then lane_load ReferenceLoads.LW u past else
 if k==64269%num then lane_load ReferenceLoads.LH u past else
 if k==64656%num then lane_load ReferenceLoads.LB u past else
 RFJointLinkReturn.plus (RFJointLinkReturn.prior past) (RFJointJumpKind.wide k).
Lemma rest_ok k u past:k \in rest_keys ->Store.acc 19147%num u=RFJointLinkReturn.prior past ->
 RFJointSourceValues.replay (RFJointLoadReturn.supplied RFJointLoadReturn.read_rows u past) u k=rest_value k u past.
Proof.
 rewrite /rest_keys !in_cons in_nil. move=> Mem PC.
 do 11 (move/orP:Mem=>[/eqP->|Mem];first reflexivity).
 have J b:low 64 (low 64 (LoFirrtl.addB_ext (Store.acc 19147%num u) (RFJointLinkReturn.stride b)))=
    RFJointLinkReturn.plus (RFJointLinkReturn.prior past) b.
 { by rewrite PC (low_low _ (leqnn 64)). }
 move/orP:Mem=>[/eqP->|Mem];first exact (J false).
 do 2 (move/orP:Mem=>[/eqP->|Mem];first exact (J true)). discriminate.
Qed.
Definition consumer e u w tail:=if selected e u is Some k then
 if RFJointImmediateSource.operation k is Some o then RFJointImmediateSource.evaluate_at o (Store.acc 19145%num u) (w::tail)
 else if RFJointCSRReturn.form_of k is Some _ then RFJointCSRHistory.from_r u (w::tail) (RFJointCSRReturn.ref_addr u)
 else rest_value k u (w::tail)
 else RFJointSourceValues.r_hold e w tail.
Lemma received xs rest final e u w tail:samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 data e u w tail=consumer e u w tail.
Proof.
 move=> Seq Log. rewrite /RFJointImmediateSource.data /consumer.
 case Sel:(selected e u)=>[k|];last reflexivity.
 case Op:(RFJointImmediateSource.operation k)=>[o|];first reflexivity.
 rewrite /RFJointCSRReturn.spec Sel.
 case Form:(RFJointCSRReturn.form_of k)=>[f|].
 - exact (RFJointCSRHistory.supplied_at _ _ _ Run _ Init _ _ _ _ _ Log Seq _).
 have [p [prev [i [v [Old [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite Eq in Sel.
 have OK:=represented_row v _ _ Sel. rewrite /covered Op Form in OK.
 rewrite /RFJointLoadReturn.rhs Eq Sel.
 have PC:=RFJointLinkReturn.previous _ _ _ Run _ _ _ _ _ _ _ Seq Log. rewrite Eq in PC.
 exact (rest_ok _ _ _ OK PC).
Qed.
(* Replay old values independently. No earlier agreement is demanded:
   when either update overwrites a value, it discards that side's history. *)
Definition assign e u w tail (old:bits*bits):bits*bits:=
 let prior:=if is_zero (Store.acc 8544%num w) then old else (zeros 64,zeros 64) in
 ((if wrote (index e) w then (if tail is x::older then output x older else zeros 64) else prior.1),
  if selected e u is Some k then
   if RFJointImmediateSource.operation k is Some o then RFJointImmediateSource.evaluate_at o (Store.acc 19145%num u) (w::tail)
   else if RFJointCSRReturn.form_of k is Some _ then RFJointCSRHistory.from_r u (w::tail) (RFJointCSRReturn.ref_addr u)
   else rest_value k u (w::tail)
  else prior.2).
Fixpoint history e (stores:seq Store.t):bits*bits:=
 if stores is u::past then
   if past is w::tail then assign e u w tail (history e past) else (zeros 64,zeros 64)
 else (zeros 64,zeros 64).
Lemma assigned e u w tail:
 assign e u w tail (physical e tail,current e w tail)=(producer e w tail,consumer e u w tail).
Proof.
 rewrite /assign /producer /consumer /RFJointSourceValues.d_hold /RFJointSourceValues.r_hold.
 case:(is_zero _);reflexivity.
Qed.
Lemma history_value e stores:forall xs rest final u past,
 samples inputs=xs++rest -> logged choices start xs final stores -> stores=u::past ->
 history e stores=(physical e past,current e u past).
Proof.
 elim:stores=>[|s older IH] xs rest final u past Seq Log Eq;first discriminate.
 injection Eq as U P. subst u past.
 destruct older as [|w tail].
 - have NoneNow:=RFJointActive.step RFJointLastRead.agrees e _ _ _ _ _ _ _ Init Log Logic.I.
   change (selected e s=None) in NoneNow.
   rewrite /current /RFJointReadOrigin.take_now /RFJointReadOrigin.event NoneNow. reflexivity.
 have [p [prev [j [v [Tail [_ [Shape _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Previous:=IH _ (j::rest) _ w tail ltac:(by rewrite Seq Shape cat_rcons) Tail Logic.eq_refl.
 have D:=actual _ _ _ e _ _ _ Seq Log.
 rewrite -(RFJointCSRReturn.on_write _ _ _ Init _ _ e _ _ _ Log)
   -(RFJointLoadReturn.physical_value _ _ _ Init _ _ e _ _ _ Log)
   (RFJointRetiredMDU.actual _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointIssuePayload.actual _ _ _ Init _ _ e _ _ _ Log) in D.
 have R0:=received _ _ _ e _ _ _ Seq Log.
 rewrite -(RFJointImmediateSource.supplied _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointCSRReturn.spec_value _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointLoadReturn.reference_value _ _ _ Init _ _ e _ _ _ Log) in R0.
 change (assign e s w tail (history e (w::tail))=(physical e (w::tail),current e s (w::tail))).
 by rewrite Previous assigned RFJointSourceValues.left_edge
   (RFJointSourceValues.right_edge _ _ _ _ _ _ _ _ _ Init Log) (Some_inj D) R0.
Qed.
Definition request e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else if RFJointLinkReturn.paired e u w tail then RFJointLinkReturn.same w tail
 else if RFJointCSRReturn.paired e u w tail then
   if tail is x::older then RFJointCSRHistory.observed (RFJointCSRReturn.ref_addr u) u w x older else True
 else let last:=history e (u::w::tail) in last.1=last.2.
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then request e u w tail (remaining e past) else True
 else True.
Lemma replay e:List.In e lanes ->forall stores xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointImmediateSource.remaining e stores <->remaining e stores).
Proof.
 move=> Member. elim=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointImmediateSource.request e u w tail (RFJointImmediateSource.remaining e (w::tail)) <->
   request e u w tail (remaining e (w::tail))).
 unfold request,RFJointImmediateSource.request.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 case:(RFJointLinkReturn.paired e u w tail);first reflexivity.
 case Paired:(RFJointCSRReturn.paired e u w tail).
 - destruct tail as [|x older];first discriminate.
   exact (RFJointCSRHistory.equivalent _ _ _ Run _ Init _ _ _ _ _ _ _ Log Seq e Paired).
 rewrite (actual _ _ _ _ _ _ _ Seq Log) (received _ _ _ _ _ _ _ Seq Log).
 have Old:=history_value e (w::tail) _ (j::rest) _ w tail ltac:(by rewrite Seq Eq cat_rcons) Tail Logic.eq_refl.
 have Hist:history e (u::w::tail)=(producer e w tail,consumer e u w tail).
 { change (assign e u w tail (history e (w::tail))=(producer e w tail,consumer e u w tail)). rewrite Old. exact (assigned _ _ _ _). }
 rewrite Hist. split;[exact (fun E=>Some_inj E)|exact (fun E=>f_equal Some E)].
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
 move=> Member Run Along. refine (iff_trans (RFJointImmediateSource.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run Along _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run Along _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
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
End RFJointExecution.
Definition execution_audit:=(
 @RFJointExecution.ordinary,
 @RFJointExecution.split_m,
 @RFJointExecution.special,
 @RFJointExecution.multiplying,
 @RFJointExecution.width,
 @RFJointExecution.launched,
 @RFJointExecution.unit_alu,
 @RFJointExecution.evaluated,
 @RFJointExecution.actual,
 @RFJointExecution.partition,
 @RFJointExecution.represented_row,
 @RFJointExecution.rest_ok,
 @RFJointExecution.received,
 @RFJointExecution.assigned,
 @RFJointExecution.history_value,
 @RFJointExecution.replay,
 @RFJointExecution.exact,
 @RFJointExecution.iff45,
 @RFJointExecution.iff46,
 @RFJointExecution.iff47,
 @RFJointExecution.iff48,
 @RFJointExecution.iff49,
 @RFJointExecution.iff50,
 @RFJointExecution.iff51,
 @RFJointExecution.iff52,
 @RFJointExecution.iff53,
 @RFJointExecution.iff54,
 @RFJointExecution.iff55,
 @RFJointExecution.iff56,
 @RFJointExecution.iff57,
 @RFJointExecution.iff58,
 @RFJointExecution.iff59,
 @RFJointExecution.iff60,
 @RFJointExecution.iff61,
 @RFJointExecution.iff62,
 @RFJointExecution.iff63,
 @RFJointExecution.iff64,
 @RFJointExecution.iff65,
 @RFJointExecution.iff66,
 @RFJointExecution.iff67,
 @RFJointExecution.iff68,
 @RFJointExecution.iff69,
 @RFJointExecution.iff70,
 @RFJointExecution.iff71,
 @RFJointExecution.iff72,
 @RFJointExecution.iff73,
 @RFJointExecution.iff74,
 @RFJointExecution.iff75).
Print Assumptions execution_audit.
