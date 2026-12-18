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
Module RFJointImmediateSource.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFJointEffects RFJointSignature RFArithmetic.
Local Notation value:=RFJointFormat.value.
Local Notation choose:=CSRPortRS1Bank.CSRPortRS1Bank.select.
Local Notation old:=RFJointSourceValues.previous_value.
Local Notation getreg:=RFJointSourceValues.fetch.
Local Notation literal:=RFJointImmValue.immediate.
Local Notation csr:=RFJointCSRReturn.spec.
Inductive op:=CAddIW|CAndI|CSraI|CSrlI|CSllI|CAddI4SPN|CAddI16SP|CAddI|CLui|CLi|SraIW|SrlIW|SllIW|AddIW|SraI|SrlI|SllI|AndI|OrI|XorI|SltIU|SltI|AddI|Auipc|Lui|RemUW|RemW|DivUW|DivW|MulW|RemU|Rem|DivU|Div|MulHU|MulHSU|MulH|Mul|SraW|SrlW|SllW|SubW|AddW|AndR|OrR|SraR|SrlR|XorR|SltU|Slt|SllR|SubR|AddR|CSubW|CAddW|CSub|CXor|COr|CAnd|CAdd|CMove.
Definition key o:=match o with
 | CAddIW=>52557%num
 | CAndI=>55059%num
 | CSraI=>55211%num
 | CSrlI=>55366%num
 | CSllI=>55517%num
 | CAddI4SPN=>55634%num
 | CAddI16SP=>55672%num
 | CAddI=>55807%num
 | CLui=>55970%num
 | CLi=>56099%num
 | SraIW=>58444%num
 | SrlIW=>58564%num
 | SllIW=>58683%num
 | AddIW=>58802%num
 | SraI=>61194%num
 | SrlI=>61309%num
 | SllI=>61422%num
 | AndI=>61535%num
 | OrI=>61647%num
 | XorI=>61759%num
 | SltIU=>61871%num
 | SltI=>61984%num
 | AddI=>62099%num
 | Auipc=>65441%num
 | Lui=>65513%num
 | RemUW=>50540%num
 | RemW=>50666%num
 | DivUW=>50800%num
 | DivW=>50926%num
 | MulW=>51061%num
 | RemU=>51185%num
 | Rem=>51306%num
 | DivU=>51438%num
 | Div=>51559%num
 | MulHU=>51691%num
 | MulHSU=>51809%num
 | MulH=>51932%num
 | Mul=>52053%num
 | SraW=>57825%num
 | SrlW=>57950%num
 | SllW=>58074%num
 | SubW=>58198%num
 | AddW=>58323%num
 | AndR=>60018%num
 | OrR=>60135%num
 | SraR=>60252%num
 | SrlR=>60372%num
 | XorR=>60490%num
 | SltU=>60607%num
 | Slt=>60725%num
 | SllR=>60845%num
 | SubR=>60963%num
 | AddR=>61080%num
 | CSubW=>52174%num
 | CAddW=>52368%num
 | CSub=>54093%num
 | CXor=>54279%num
 | COr=>54464%num
 | CAnd=>54647%num
 | CAdd=>54827%num
 | CMove=>54941%num end.
Definition operation (k:VarOrder.T):=
 if k==52557%num then Some CAddIW else
 if k==55059%num then Some CAndI else
 if k==55211%num then Some CSraI else
 if k==55366%num then Some CSrlI else
 if k==55517%num then Some CSllI else
 if k==55634%num then Some CAddI4SPN else
 if k==55672%num then Some CAddI16SP else
 if k==55807%num then Some CAddI else
 if k==55970%num then Some CLui else
 if k==56099%num then Some CLi else
 if k==58444%num then Some SraIW else
 if k==58564%num then Some SrlIW else
 if k==58683%num then Some SllIW else
 if k==58802%num then Some AddIW else
 if k==61194%num then Some SraI else
 if k==61309%num then Some SrlI else
 if k==61422%num then Some SllI else
 if k==61535%num then Some AndI else
 if k==61647%num then Some OrI else
 if k==61759%num then Some XorI else
 if k==61871%num then Some SltIU else
 if k==61984%num then Some SltI else
 if k==62099%num then Some AddI else
 if k==65441%num then Some Auipc else
 if k==65513%num then Some Lui else
 if k==50540%num then Some RemUW else
 if k==50666%num then Some RemW else
 if k==50800%num then Some DivUW else
 if k==50926%num then Some DivW else
 if k==51061%num then Some MulW else
 if k==51185%num then Some RemU else
 if k==51306%num then Some Rem else
 if k==51438%num then Some DivU else
 if k==51559%num then Some Div else
 if k==51691%num then Some MulHU else
 if k==51809%num then Some MulHSU else
 if k==51932%num then Some MulH else
 if k==52053%num then Some Mul else
 if k==57825%num then Some SraW else
 if k==57950%num then Some SrlW else
 if k==58074%num then Some SllW else
 if k==58198%num then Some SubW else
 if k==58323%num then Some AddW else
 if k==60018%num then Some AndR else
 if k==60135%num then Some OrR else
 if k==60252%num then Some SraR else
 if k==60372%num then Some SrlR else
 if k==60490%num then Some XorR else
 if k==60607%num then Some SltU else
 if k==60725%num then Some Slt else
 if k==60845%num then Some SllR else
 if k==60963%num then Some SubR else
 if k==61080%num then Some AddR else
 if k==52174%num then Some CSubW else
 if k==52368%num then Some CAddW else
 if k==54093%num then Some CSub else
 if k==54279%num then Some CXor else
 if k==54464%num then Some COr else
 if k==54647%num then Some CAnd else
 if k==54827%num then Some CAdd else
 if k==54941%num then Some CMove else
 None.
Lemma checked k o:operation k=Some o -> k=key o.
Proof.
 unfold operation. do 61 (case:eqP=>[->|_];first by move=> H;rewrite -(Some_inj H)). discriminate.
Qed.
Definition allowed o g:=match o with
 | CAddIW=>g==52447%num | CAndI=>g==54947%num | CSraI=>g==55099%num
 | CSrlI=>g==55254%num | CSllI=>g==55407%num | CLi=>g==55992%num
 | CAddI4SPN|CAddI16SP|CAddI|CLui=>true
 | RemUW|RemW|DivUW|DivW|MulW|RemU|Rem|DivU|Div|MulHU|MulHSU|MulH|Mul|SraW|SrlW|SllW|SubW|AddW|AndR|OrR|SraR|SrlR|XorR|SltU|Slt|SllR|SubR|AddR|CSubW|CAddW|CSub|CXor|COr|CAnd|CAdd|CMove=>true
 | Auipc=>g==65339%num | Lui=>g==65445%num
 | _=>(RFJointDestinationPick.pick g None RFJointDestFull.first==Some (19,15)) && (RFJointImmFlag.sign g!=None) end.
Definition shape k:=if operation (sink k) is Some o then allowed o (gate k) else true.
Lemma coverage:all shape columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes columns.
Lemma input_width {choices phase states state te} (snap:S.snapshot choices phase states state te):
 size (Store.acc 19145%num (C.current_values state))=32.
Proof.
 have [T [word [_ V]]]:=S.nodes snap _ _
   (EventPortSignals.EventPortSignals.member lo_module_0_stmt_26309 ltac:(do 9 right;by left)).
 rewrite -T (RFJointReadWord.typed snap) in V. rewrite V fit_uint_low size_low. reflexivity.
Qed.
Definition formula o (get:VarOrder.T->bits):=match o with
 | CAddIW=>low 64 (ReferenceCADDIWActualArithmetic.calculate(get 52566%num)(get 52564%num))
 | CAndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (get 55061%num)) (C.fit (Fuint 64) (get 74839%num)))
 | CSraI=>low 64 (ReferenceCSRAIActualArithmetic.calculate(get 55216%num)(get 52564%num))
 | CSrlI=>low 64 (ReferenceCSRLIActualArithmetic.calculate(get 55369%num)(get 52564%num))
 | CSllI=>low 64 (ReferenceCSLLIActualArithmetic.calculate(get 52566%num)(get 52564%num))
 | CAddI4SPN=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 11596%num)) (get 55636%num))
 | CAddI16SP=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 11596%num)) (get 55675%num))
 | CAddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 52566%num)) (get 55809%num))
 | CLui=>low 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(get 19145%num))
 | CLi=>low 64 (low 64 (get 52564%num))
 | SraIW=>low 64 (ReferenceSRAIWActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | SrlIW=>low 64 (ReferenceSRLIWActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | SllIW=>low 64 (ReferenceSLLIWActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | AddIW=>low 64 (ReferenceADDIWActualArithmetic.calculate(get 30773%num)(get 58809%num))
 | SraI=>low 64 (ReferenceSRAIActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | SrlI=>low 64 (ReferenceSRLIActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | SllI=>low 64 (ReferenceSLLIActualArithmetic.calculate(get 30773%num)(get 52564%num))
 | AndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num)))
 | OrI=>low 64 (evaluate OrOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num)))
 | XorI=>low 64 (evaluate XorOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num)))
 | SltIU=>low 64 (zext 63[::(to_Zpos(low 64(get 30773%num)) <? to_Zpos(get 52564%num))%Z])
 | SltI=>low 64 (zext 63[::(to_Z(low 64(get 30773%num)) <? to_Z(get 52564%num))%Z])
 | AddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 74839%num)))
 | Auipc=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 74839%num)) (C.fit (Fuint 64) (get 11602%num)))
 | Lui=>low 64 (low 64 (LoFirrtl.addB_ext (get 52564%num) (from_nat 1 0)))
 | RemUW=>low 64 (ReferenceREMUWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | RemW=>low 64 (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (get 30773%num) (get 50550%num)))
 | DivUW=>low 64 (ReferenceDIVUWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | DivW=>low 64 (SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (get 30773%num) (get 50550%num))
 | MulW=>low 64 (ReferenceMULWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | RemU=>low 64 (ReferenceREMUActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | Rem=>low 64 (RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (get 30773%num) (get 50550%num))
 | DivU=>low 64 (ReferenceDIVUActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | Div=>low 64 (FixedDIVMath.isa_calculate (get 30773%num) (get 50550%num))
 | MulHU=>low 64 (evaluate MulHi (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | MulHSU=>low 64 (ReferenceMULHSUActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | MulH=>low 64 (ReferenceMULHActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | Mul=>low 64 (evaluate MulLo (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | SraW=>low 64 (ReferenceSRAWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | SrlW=>low 64 (ReferenceSRLWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | SllW=>low 64 (ReferenceSLLWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | SubW=>low 64 (ReferenceSUBWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | AddW=>low 64 (ReferenceADDWActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | AndR=>low 64 (evaluate AndOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | OrR=>low 64 (evaluate OrOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | SraR=>low 64 (ReferenceSRAActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | SrlR=>low 64 (ReferenceSRLActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | XorR=>low 64 (evaluate XorOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | SltU=>low 64 (zext 63[::(to_Zpos(low 64(get 30773%num)) <? to_Zpos(low 64(get 50550%num)))%Z])
 | Slt=>low 64 (zext 63[::(to_Z(low 64(get 30773%num)) <? to_Z(low 64(get 50550%num)))%Z])
 | SllR=>low 64 (ReferenceSLLActualArithmetic.calculate(get 30773%num)(get 50550%num))
 | SubR=>low 64 (evaluate SubOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | AddR=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 30773%num)) (C.fit (Fuint 64) (get 50550%num)))
 | CSubW=>low 64 (ReferenceCSUBWActualArithmetic.calculate(get 52217%num)(get 52183%num))
 | CAddW=>low 64 (ReferenceCADDWActualArithmetic.calculate(get 52410%num)(get 52377%num))
 | CSub=>low 64 (evaluate SubOp (C.fit (Fuint 64) (get 54098%num)) (C.fit (Fuint 64) (get 54097%num)))
 | CXor=>low 64 (evaluate XorOp (C.fit (Fuint 64) (get 54283%num)) (C.fit (Fuint 64) (get 54282%num)))
 | COr=>low 64 (evaluate OrOp (C.fit (Fuint 64) (get 54468%num)) (C.fit (Fuint 64) (get 54467%num)))
 | CAnd=>low 64 (evaluate AndOp (C.fit (Fuint 64) (get 54651%num)) (C.fit (Fuint 64) (get 54650%num)))
 | CAdd=>low 64 (evaluate AddOp (C.fit (Fuint 64) (get 52566%num)) (C.fit (Fuint 64) (get 50550%num)))
 | CMove=>low 64 (low 64 (get 50550%num)) end.
Lemma fetched o past u:RFJointSourceValues.source past u (key o)=formula o (getreg past u).
Proof. destruct o;reflexivity. Qed.
Definition evaluate_at o word past:=match o with
 | CAddIW=>low 64 (ReferenceCADDIWActualArithmetic.calculate(choose (old past) (extract 11 7 word))(value RFJointFormat.CI word))
 | CAndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (value RFJointFormat.LI word)))
 | CSraI=>low 64 (ReferenceCSRAIActualArithmetic.calculate(choose (old past) (extract 9 7 word++[::true;false]))(value RFJointFormat.LI word))
 | CSrlI=>low 64 (ReferenceCSRLIActualArithmetic.calculate(choose (old past) (extract 9 7 word++[::true;false]))(value RFJointFormat.LI word))
 | CSllI=>low 64 (ReferenceCSLLIActualArithmetic.calculate(choose (old past) (extract 11 7 word))(value RFJointFormat.LI word))
 | CAddI4SPN=>low 64 (evaluate AddOp (C.fit (Fuint 64) (old past 2)) (value RFJointFormat.SP4 word))
 | CAddI16SP=>low 64 (evaluate AddOp (C.fit (Fuint 64) (old past 2)) (value RFJointFormat.SP word))
 | CAddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (extract 11 7 word))) (value RFJointFormat.CI word))
 | CLui=>low 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(word))
 | CLi=>low 64 (low 64 (value RFJointFormat.LI word))
 | SraIW=>low 64 (ReferenceSRAIWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | SrlIW=>low 64 (ReferenceSRLIWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | SllIW=>low 64 (ReferenceSLLIWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | AddIW=>low 64 (ReferenceADDIWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | SraI=>low 64 (ReferenceSRAIActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | SrlI=>low 64 (ReferenceSRLIActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | SllI=>low 64 (ReferenceSLLIActualArithmetic.calculate(choose (old past) (extract 19 15 word))(literal word))
 | AndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | OrI=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | XorI=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | SltIU=>low 64 (zext 63[::(to_Zpos(low 64(choose (old past) (extract 19 15 word))) <? to_Zpos(literal word))%Z])
 | SltI=>low 64 (zext 63[::(to_Z(low 64(choose (old past) (extract 19 15 word))) <? to_Z(literal word))%Z])
 | AddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (literal word)))
 | Auipc=>low 64 (evaluate AddOp (C.fit (Fuint 64) (value RFJointFormat.Upper word)) (C.fit (Fuint 64) (RFJointLinkReturn.prior past)))
 | Lui=>low 64 (low 64 (LoFirrtl.addB_ext (value RFJointFormat.Upper word) (from_nat 1 0)))
 | RemUW=>low 64 (ReferenceREMUWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | RemW=>low 64 (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (choose (old past) (extract 19 15 word)) (choose (old past) (extract 24 20 word))))
 | DivUW=>low 64 (ReferenceDIVUWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | DivW=>low 64 (SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (choose (old past) (extract 19 15 word)) (choose (old past) (extract 24 20 word)))
 | MulW=>low 64 (ReferenceMULWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | RemU=>low 64 (ReferenceREMUActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | Rem=>low 64 (RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (choose (old past) (extract 19 15 word)) (choose (old past) (extract 24 20 word)))
 | DivU=>low 64 (ReferenceDIVUActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | Div=>low 64 (FixedDIVMath.isa_calculate (choose (old past) (extract 19 15 word)) (choose (old past) (extract 24 20 word)))
 | MulHU=>low 64 (evaluate MulHi (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | MulHSU=>low 64 (ReferenceMULHSUActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | MulH=>low 64 (ReferenceMULHActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | Mul=>low 64 (evaluate MulLo (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | SraW=>low 64 (ReferenceSRAWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | SrlW=>low 64 (ReferenceSRLWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | SllW=>low 64 (ReferenceSLLWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | SubW=>low 64 (ReferenceSUBWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | AddW=>low 64 (ReferenceADDWActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | AndR=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | OrR=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | SraR=>low 64 (ReferenceSRAActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | SrlR=>low 64 (ReferenceSRLActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | XorR=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | SltU=>low 64 (zext 63[::(to_Zpos(low 64(choose (old past) (extract 19 15 word))) <? to_Zpos(low 64(choose (old past) (extract 24 20 word))))%Z])
 | Slt=>low 64 (zext 63[::(to_Z(low 64(choose (old past) (extract 19 15 word))) <? to_Z(low 64(choose (old past) (extract 24 20 word))))%Z])
 | SllR=>low 64 (ReferenceSLLActualArithmetic.calculate(choose (old past) (extract 19 15 word))(choose (old past) (extract 24 20 word)))
 | SubR=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | AddR=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (extract 19 15 word))) (C.fit (Fuint 64) (choose (old past) (extract 24 20 word))))
 | CSubW=>low 64 (ReferenceCSUBWActualArithmetic.calculate(choose (old past) (extract 9 7 word++[::true;false]))(choose (old past) (extract 4 2 word++[::true;false])))
 | CAddW=>low 64 (ReferenceCADDWActualArithmetic.calculate(choose (old past) (extract 9 7 word++[::true;false]))(choose (old past) (extract 4 2 word++[::true;false])))
 | CSub=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose (old past) (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose (old past) (extract 4 2 word++[::true;false]))))
 | CXor=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose (old past) (extract 4 2 word++[::true;false]))))
 | COr=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose (old past) (extract 4 2 word++[::true;false]))))
 | CAnd=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (extract 9 7 word++[::true;false]))) (C.fit (Fuint 64) (choose (old past) (extract 4 2 word++[::true;false]))))
 | CAdd=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (extract 11 7 word))) (C.fit (Fuint 64) (choose (old past) (extract 6 2 word))))
 | CMove=>low 64 (low 64 (choose (old past) (extract 6 2 word))) end.
Definition raw o u past:=match o with
 | CAddIW=>low 64 (ReferenceCADDIWActualArithmetic.calculate(choose (old past) (Store.acc 19664%num u))(Store.acc 52564%num u))
 | CAndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (Store.acc 55015%num u))) (C.fit (Fuint 64) (Store.acc 74839%num u)))
 | CSraI=>low 64 (ReferenceCSRAIActualArithmetic.calculate(choose (old past) (Store.acc 55167%num u))(Store.acc 52564%num u))
 | CSrlI=>low 64 (ReferenceCSRLIActualArithmetic.calculate(choose (old past) (Store.acc 55322%num u))(Store.acc 52564%num u))
 | CSllI=>low 64 (ReferenceCSLLIActualArithmetic.calculate(choose (old past) (Store.acc 19664%num u))(Store.acc 52564%num u))
 | CAddI4SPN=>low 64 (evaluate AddOp (C.fit (Fuint 64) (old past 2)) (Store.acc 55636%num u))
 | CAddI16SP=>low 64 (evaluate AddOp (C.fit (Fuint 64) (old past 2)) (Store.acc 55675%num u))
 | CAddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (Store.acc 19664%num u))) (Store.acc 55809%num u))
 | CLui=>low 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(Store.acc 19145%num u))
 | CLi=>low 64 (low 64 (Store.acc 52564%num u))
 | SraIW=>low 64 (ReferenceSRAIWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | SrlIW=>low 64 (ReferenceSRLIWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | SllIW=>low 64 (ReferenceSLLIWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | AddIW=>low 64 (ReferenceADDIWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 58809%num u))
 | SraI=>low 64 (ReferenceSRAIActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | SrlI=>low 64 (ReferenceSRLIActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | SllI=>low 64 (ReferenceSLLIActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(Store.acc 52564%num u))
 | AndI=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (Store.acc 74839%num u)))
 | OrI=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (Store.acc 74839%num u)))
 | XorI=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (Store.acc 74839%num u)))
 | SltIU=>low 64 (zext 63[::(to_Zpos(low 64(choose (old past) (Store.acc 26367%num u))) <? to_Zpos(Store.acc 52564%num u))%Z])
 | SltI=>low 64 (zext 63[::(to_Z(low 64(choose (old past) (Store.acc 26367%num u))) <? to_Z(Store.acc 52564%num u))%Z])
 | AddI=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (Store.acc 74839%num u)))
 | Auipc=>low 64 (evaluate AddOp (C.fit (Fuint 64) (Store.acc 74839%num u)) (C.fit (Fuint 64) (Store.acc 11602%num u)))
 | Lui=>low 64 (low 64 (LoFirrtl.addB_ext (Store.acc 52564%num u) (from_nat 1 0)))
 | RemUW=>low 64 (ReferenceREMUWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | RemW=>low 64 (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (choose (old past) (Store.acc 26367%num u)) (choose (old past) (Store.acc 50496%num u))))
 | DivUW=>low 64 (ReferenceDIVUWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | DivW=>low 64 (SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (choose (old past) (Store.acc 26367%num u)) (choose (old past) (Store.acc 50496%num u)))
 | MulW=>low 64 (ReferenceMULWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | RemU=>low 64 (ReferenceREMUActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | Rem=>low 64 (RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (choose (old past) (Store.acc 26367%num u)) (choose (old past) (Store.acc 50496%num u)))
 | DivU=>low 64 (ReferenceDIVUActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | Div=>low 64 (FixedDIVMath.isa_calculate (choose (old past) (Store.acc 26367%num u)) (choose (old past) (Store.acc 50496%num u)))
 | MulHU=>low 64 (evaluate MulHi (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | MulHSU=>low 64 (ReferenceMULHSUActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | MulH=>low 64 (ReferenceMULHActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | Mul=>low 64 (evaluate MulLo (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | SraW=>low 64 (ReferenceSRAWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | SrlW=>low 64 (ReferenceSRLWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | SllW=>low 64 (ReferenceSLLWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | SubW=>low 64 (ReferenceSUBWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | AddW=>low 64 (ReferenceADDWActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | AndR=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | OrR=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | SraR=>low 64 (ReferenceSRAActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | SrlR=>low 64 (ReferenceSRLActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | XorR=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | SltU=>low 64 (zext 63[::(to_Zpos(low 64(choose (old past) (Store.acc 26367%num u))) <? to_Zpos(low 64(choose (old past) (Store.acc 50496%num u))))%Z])
 | Slt=>low 64 (zext 63[::(to_Z(low 64(choose (old past) (Store.acc 26367%num u))) <? to_Z(low 64(choose (old past) (Store.acc 50496%num u))))%Z])
 | SllR=>low 64 (ReferenceSLLActualArithmetic.calculate(choose (old past) (Store.acc 26367%num u))(choose (old past) (Store.acc 50496%num u)))
 | SubR=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | AddR=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (Store.acc 26367%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | CSubW=>low 64 (ReferenceCSUBWActualArithmetic.calculate(choose (old past) (Store.acc 52132%num u))(choose (old past) (Store.acc 52129%num u)))
 | CAddW=>low 64 (ReferenceCADDWActualArithmetic.calculate(choose (old past) (Store.acc 52326%num u))(choose (old past) (Store.acc 52323%num u)))
 | CSub=>low 64 (evaluate SubOp (C.fit (Fuint 64) (choose (old past) (Store.acc 54051%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 54048%num u))))
 | CXor=>low 64 (evaluate XorOp (C.fit (Fuint 64) (choose (old past) (Store.acc 54237%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 54234%num u))))
 | COr=>low 64 (evaluate OrOp (C.fit (Fuint 64) (choose (old past) (Store.acc 54422%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 54419%num u))))
 | CAnd=>low 64 (evaluate AndOp (C.fit (Fuint 64) (choose (old past) (Store.acc 54607%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 54604%num u))))
 | CAdd=>low 64 (evaluate AddOp (C.fit (Fuint 64) (choose (old past) (Store.acc 19664%num u))) (C.fit (Fuint 64) (choose (old past) (Store.acc 50496%num u))))
 | CMove=>low 64 (low 64 (choose (old past) (Store.acc 50496%num u))) end.
Lemma normalized o u past:formula o (getreg past u)=raw o u past.
Proof. destruct o;reflexivity. Qed.
Lemma narrow {choices phase previous inputs states} (v:edge_view choices phase previous inputs states):
 Store.acc 58809%num (lane_store v)=low 32 (Store.acc 52564%num (lane_store v)).
Proof.
 have [_ Val]:=node_legacy choices phase [::] _ _ _ _
  (WordReferenceNodes.equation v 0 58809%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 58809%num (lane_store v)=C.fit (Fuint 32) (extract 31 0 (Store.acc 52564%num (lane_store v)))) in Val.
 rewrite Val fit_uint_low -(@low_as_extract 32 _ Logic.eq_refl) (low_low _ (leqnn 32)). reflexivity.
Qed.
Lemma arch {choices phase states state te} (snap:S.snapshot choices phase states state te):
 Store.acc 11602%num (C.current_values state)=Store.acc 19147%num (C.current_values state).
Proof.
 rewrite (path_value snap _ _ _ _ PCPortReference.PCPortReference.arch_chain)
 (path_value snap _ _ _ _ RFJointPC.ref_path). reflexivity.
Qed.
Lemma selected_form {choices phase states st te} (snap:S.snapshot choices phase states st te) e o:
 let s:=C.current_values st in selected e s=Some (key o) ->
 exists c,List.In c columns /\ sink c=key o /\ is_zero (Store.acc (gate c) s)=false /\ allowed o (gate c).
Proof.
 move=> s Sel. have Live:=RFJointLinkReturn.valid _ _ _ Sel. rewrite /selected Live in Sel.
 have [r [In [Id A]]]:=RFJointLinkReturn.target _ _ _ _ Sel.
 have [col [K [D G]]]:=RFJointSignatureOne.cause r In A.
 have I:sink col=key o by rewrite -D.
 have Shape:=N.all_list_member _ _ _ _ coverage K.
 have Yes:operation (key o)=Some o by destruct o;reflexivity.
 rewrite /shape I Yes in Shape. exists col. exact (conj K (conj I (conj G Shape))).
Qed.
Lemma decoded {choices phase prev sample final} (v:edge_view choices phase prev sample final) e o past:
 let u:=lane_store v in selected e u=Some (key o) -> Store.acc 19147%num u=RFJointLinkReturn.prior past ->
 raw o u past=evaluate_at o (Store.acc 19145%num u) past.
Proof.
 move=> u Sel PC. have Live:=RFJointLinkReturn.valid _ _ _ Sel.
 pose snap:=RFStorage.snapshot v. have Size:=input_width snap.
 have [c [K [Id [G A]]]]:=selected_form snap e o Sel.
 have Y:=RFJointISlim.alias snap.
 change (Store.acc 52564%num u=C.fit (Fuint 64) (Store.acc 74839%num u)) in Y.
 have R:RFJointDestinationPick.pick (gate c) None RFJointDestFull.first=Some (19,15) ->
   RFJointImmFlag.sign (gate c)<>None ->
   Store.acc 26367%num u=extract 19 15 (Store.acc 19145%num u) /\ Store.acc 52564%num u=literal (Store.acc 19145%num u).
 { move=> P Fm. have Left:=RFJointRS1Mux.register snap c Live K G.
   rewrite P in Left. exact (conj Left (RFJointImmValue.actual snap (RFJointImmFlag.active snap c K G Live Fm))). }
 have CI:key o \in RFJointCIKind.outputs ->
   RFJointCIPorts.index (key o) u=RFJointCIPorts.expected (key o) (Store.acc 19145%num u).
 { rewrite -Id. move=> Row. exact (RFJointCIPorts.ports snap c K Row Live G). }
 have CS:key o \in RFJointCSKind.outputs ->
   RFJointCSPorts.index (key o) u=RFJointCSPorts.expected (key o) (Store.acc 19145%num u).
 { rewrite -Id. move=> Row. exact (RFJointCSPorts.ports snap c K Row Live G). }
 destruct o;cbn [raw evaluate_at allowed key] in A |- *.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.AddW Live G.
   have Addr:=CI Logic.eq_refl. change (Store.acc 19664%num u=extract 11 7 (Store.acc 19145%num u)) in Addr. rewrite Addr.
   have Imm:=RFJointLiteral.actual snap _ _ Size L. unfold u,lane_store. rewrite Imm. reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.AndI Live G.
   have Addr:=CI Logic.eq_refl. change (Store.acc 55015%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in Addr. rewrite Addr.
   rewrite -Y. have Imm:=RFJointLiteral.actual snap _ _ Size L. unfold u,lane_store. rewrite Imm. rewrite (fit_at_width _ _ (RFJointFormat.width _ _)). reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.SraI Live G.
   have Addr:=CI Logic.eq_refl. change (Store.acc 55167%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in Addr. rewrite Addr.
   have Imm:=RFJointLiteral.amount snap Size L. rewrite /ReferenceCSRAIActualArithmetic.calculate /SignedShift64Facts.SignedShift64Facts.calculate /SignedShift64Facts.SignedShift64Facts.native. unfold u,lane_store. rewrite Imm. reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.SrlI Live G.
   have Addr:=CI Logic.eq_refl. change (Store.acc 55322%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in Addr. rewrite Addr.
   have Imm:=RFJointLiteral.amount snap Size L. rewrite /ReferenceCSRLIActualArithmetic.calculate /ReferenceSRLActualArithmetic.calculate. unfold u,lane_store. rewrite Imm. reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.SllI Live G.
   have Addr:=CI Logic.eq_refl. change (Store.acc 19664%num u=extract 11 7 (Store.acc 19145%num u)) in Addr. rewrite Addr.
   have Imm:=RFJointLiteral.amount snap Size L. rewrite /ReferenceCSLLIActualArithmetic.calculate /ReferenceSLLActualArithmetic.calculate. unfold u,lane_store. rewrite Imm. reflexivity.
 - have Imm:=RFJointLiteral.actual snap _ _ Size (RFJointLiteral.stack4 _). unfold u,lane_store. rewrite Imm. reflexivity.
 - have Imm:=RFJointLiteral.actual snap _ _ Size (RFJointLiteral.stack _). unfold u,lane_store. rewrite Imm. reflexivity.
 - have Addr:=CS Logic.eq_refl. change (Store.acc 19664%num u=extract 11 7 (Store.acc 19145%num u)) in Addr. rewrite Addr.
   have Imm:=RFJointLiteral.actual snap _ _ Size (RFJointLiteral.direct _). unfold u,lane_store. rewrite Imm. reflexivity.
 - reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointCIFlags.literal snap RFJointCIFlags.LoadI Live G.
   have Imm:=RFJointLiteral.actual snap _ _ Size L. unfold u,lane_store. rewrite Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   have T:=narrow v. change (Store.acc 58809%num u=low 32 (Store.acc 52564%num u)) in T. rewrite T RFALUWord.add_immediate.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite -Y. rewrite Index -Imm Y fit_idempotent. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite -Y. rewrite Index -Imm Y fit_idempotent. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite -Y. rewrite Index -Imm Y fit_idempotent. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite Index Imm. reflexivity.
 - move/andP:A=>[/eqP P /eqP Fm]. have [Index Imm]:=R P Fm.
   rewrite -Y. rewrite Index -Imm Y fit_idempotent. reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointUOpFlags.literal snap true Live G.
   have Eq:=arch snap. change (Store.acc 11602%num u=Store.acc 19147%num u) in Eq. rewrite Eq PC -Y.
   have Imm:=RFJointLiteral.actual snap _ _ Size L. unfold u,lane_store. rewrite Imm. rewrite (fit_at_width _ _ (RFJointFormat.width _ _)). reflexivity.
 - move/eqP:A=>H. rewrite H in G. have L:=RFJointUOpFlags.literal snap false Live G.
   have Imm:=RFJointLiteral.actual snap _ _ Size L. unfold u,lane_store. rewrite Imm. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointRegisterKind.outputs by rewrite Id.
   have [L B]:=RFJointRegisterPorts.both snap c K Row Live G. unfold u,lane_store. rewrite L B. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 52132%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 52129%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 52326%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 52323%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 54051%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 54048%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 54237%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 54234%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 54422%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 54419%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointPairKind.outputs by rewrite Id.
   have [L B]:=RFJointPairPorts.ports snap c K Row Live G. have [One Two]:=RFJointPairPrime.indexed snap _ _ _ Row L B.
   rewrite Id in One Two.
   change (Store.acc 54607%num u=extract 9 7 (Store.acc 19145%num u)++[::true;false]) in One.
   change (Store.acc 54604%num u=extract 4 2 (Store.acc 19145%num u)++[::true;false]) in Two. rewrite One Two. reflexivity.
 - have Row:sink c \in RFJointCMKind.outputs by rewrite Id.
   have Facts:=RFJointCMPorts.ports snap c K Row Live G. rewrite Id in Facts.
   have Left:=Facts false. change (Store.acc 19664%num u=extract 11 7 (Store.acc 19145%num u)) in Left. rewrite Left.
   have Right:=Facts true. change (Store.acc 50496%num u=extract 6 2 (Store.acc 19145%num u)) in Right. rewrite Right. reflexivity.
 - have Row:sink c \in RFJointCMKind.outputs by rewrite Id.
   have Facts:=RFJointCMPorts.ports snap c K Row Live G. rewrite Id in Facts.
   have Right:=Facts false. change (Store.acc 50496%num u=extract 6 2 (Store.acc 19145%num u)) in Right. rewrite Right. reflexivity.
Qed.
Definition data e u w tail:=if selected e u is Some k then
 if operation k is Some o then evaluate_at o (Store.acc 19145%num u) (w::tail) else csr e u w tail
 else RFJointSourceValues.r_hold e w tail.
Local Notation dut:=RFJointCSRReturn.dut.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma supplied xs rest final e u w tail:samples inputs=xs++rest ->logged choices start xs final (u::w::tail) ->
 csr e u w tail=data e u w tail.
Proof.
 move=> Seq Log. rewrite /data. case Sel:(selected e u)=>[k|];last by rewrite /RFJointCSRReturn.spec Sel.
 case Op:(operation k)=>[o|];last reflexivity. have E:=checked _ _ Op. subst k.
 rewrite -(RFJointCSRReturn.spec_value _ _ _ Run _ Init _ _ _ e _ _ _ Seq Log)
   -(RFJointLoadReturn.reference_value _ _ _ Init _ _ e _ _ _ Log) /RFJointSourceValues.r_winner Sel fetched normalized.
 have PC:=RFJointLinkReturn.previous _ _ _ Run _ _ _ _ _ _ _ Seq Log.
 have [p [prev [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite Eq in PC Sel |- *. exact (decoded v e o _ Sel PC).
Qed.
Definition request e u w tail (earlier:Prop):Prop:=
 if (selected e u==None) && ~~wrote (index e) w then
   if is_zero (Store.acc 8544%num w) then earlier else True
 else if RFJointLinkReturn.paired e u w tail then RFJointLinkReturn.same w tail
 else if RFJointCSRReturn.paired e u w tail then RFJointCSRReturn.needed e u w tail
 else dut e w tail=Some (data e u w tail).
Fixpoint remaining e (stores:seq Store.t):Prop:=
 if stores is u::past then
  if past is w::tail then request e u w tail (remaining e past) else True
 else True.
Lemma replay e:List.In e lanes ->forall stores xs rest final,samples inputs=xs++rest ->logged choices start xs final stores ->
 (RFJointLinkReturn.remaining e stores <->remaining e stores).
Proof.
 move=> Member. elim=>[|u older IH] xs rest final Seq Log;first reflexivity.
 destruct older as [|w tail];first reflexivity.
 have [p [prev [j [v [Tail [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 change (RFJointLinkReturn.request e u w tail (RFJointLinkReturn.remaining e (w::tail)) <->
   request e u w tail (remaining e (w::tail))).
 unfold request,RFJointLinkReturn.request.
 case:((selected e u==None) && ~~wrote (index e) w).
 - case:(is_zero _);last reflexivity. exact (IH _ (j::rest) _ ltac:(by rewrite Seq Eq cat_rcons) Tail).
 case:(RFJointLinkReturn.paired e u w tail);first reflexivity.
 case:(RFJointCSRReturn.paired e u w tail);first reflexivity.
 rewrite -(supplied _ _ _ _ _ _ _ Seq Log).
 have Pair:=RFJointCSRReturn.pairing _ _ _ Init _ _ e _ _ _ Log.
 split;last exact (fun Q _=>proj1 Pair Q).
 move=> H. case Good:(dut e w tail==Some (csr e u w tail));first exact (elimT eqP Good).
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
 move=> Member Run. refine (iff_trans (RFJointLinkReturn.exact _ _ _ _ Member Run) _).
 split=> H st stores Root [start0 [Initial Log]] On.
 - exact (proj1 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
 exact (proj2 (replay _ _ _ Run _ Initial e Member _ _ [::] _ (Logic.eq_sym (cats0 _)) Log)
    (H _ _ Root (ex_intro _ start0 (conj Initial Log)) On)).
Qed.
End RFJointImmediateSource.
Definition immediate_source_audit:=(
 @RFJointImmediateSource.checked,
 @RFJointImmediateSource.coverage,
 @RFJointImmediateSource.input_width,
 @RFJointImmediateSource.fetched,
 @RFJointImmediateSource.normalized,
 @RFJointImmediateSource.narrow,
 @RFJointImmediateSource.arch,
 @RFJointImmediateSource.selected_form,
 @RFJointImmediateSource.decoded,
 @RFJointImmediateSource.supplied,
 @RFJointImmediateSource.replay,
 @RFJointImmediateSource.exact).
Print Assumptions immediate_source_audit.
