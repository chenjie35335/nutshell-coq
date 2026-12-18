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
Module RFJointEffects.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFArithmetic.
Import RFWriteback RFCapture.
Lemma no_reg:~~KeyTrie.seen 8855%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma mou_member:List.In lo_module_0_stmt_23191 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_23191 (CheckerWiring.select [::23191]).
 { have Row:CheckerWiring.select [::23191]=[::lo_module_0_stmt_23191] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::23191]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma mou_width:check_wire S.table S.base 8855%num 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
Section CSR.
Import FixedCSRCommon.FixedCSRCommon FixedCSRReadPorts.FixedCSRReadPorts FixedCSRReadResult.FixedCSRReadResult.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma raw_csr f:low 64 (Store.acc (gpr f) s)=low 64 (Store.acc (result (read f)) s).
Proof.
 have E:=S.nodes snap _ _ (FixedCSRReadResult.FixedCSRReadResult.member f).
 have Slice:=S.nodes snap _ _ (FixedCSRPrefixWires.FixedCSRPrefixWires.member (read f)
   (@Snode VarOrder.T (result (read f)) (@Eprim_unop VarOrder.T (Uextr 63 0)
     (@Eref VarOrder.T (FixedCSRPrefixTypes.FixedCSRPrefixTypes.link (read f))))) ltac:(do 8 right;by left)).
 have Ty:TE.vtyp (result (read f)) te=Fuint 64:=proj1 Slice.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 change (Store.acc (gpr f) s=C.fit (TE.vtyp (result (read f)) te) (Store.acc (result (read f)) s)) in A.
 rewrite A Ty fit_uint_low. exact (RFJointReadOrigin.twice _).
Qed.
Definition represented (f:form) (x:Store.t):=
 if (NBitsDef.extract 63 62 (low 64 (Store.acc 20533%num x))==[::false;true]) &&
    (NBitsDef.extract 2 2 (Store.acc 20533%num x)==[::true]) &&
    (Store.acc 19671%num x \in FixedCSRPresence.FixedCSRPresence.keys)
 then visible x (Store.acc 19671%num x)
 else Store.acc (result (read f)) x.
Lemma csr f:low 64 (Store.acc (gpr f) s)=low 64 (represented f s).
Proof.
 rewrite (raw_csr f) /represented.
 case E:(_ && _ && _);last reflexivity.
 have /andP[/andP[/eqP Mode /eqP Cbit] Key]:=E.
 have I:implemented (Store.acc 19671%num s).
 { change (List.In (Store.acc 19671%num s) FixedCSRPresence.FixedCSRPresence.keys).
   move:Key. generalize FixedCSRPresence.FixedCSRPresence.keys.
   elim=>[|b xs IH];first discriminate.
   rewrite in_cons. move=> /orP[/eqP ->|H];first (left;reflexivity). right. exact (IH H). }
 rewrite (CSRPortCompressedRead.CSRPortCompressedRead.actual snap (read f) Mode I Cbit). reflexivity.
Qed.
End CSR.
Definition recipe:Type:=(VarOrder.T*(Store.t->bits))%type.
Definition sound (p:recipe):=forall choices phase prev sample states (v:edge_view choices phase prev sample states),
 low 64 (Store.acc p.1 (lane_store v))=low 64 (p.2 (lane_store v)).
Definition family51691:=Family MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num.
Lemma present51691:List.In family51691 families.
Proof. do 0 right. left. reflexivity. Qed.
Definition family52053:=Family MulLo 52053%num 52052%num 52054%num 52056%num 52055%num 30773%num 50550%num.
Lemma present52053:List.In family52053 families.
Proof. do 1 right. left. reflexivity. Qed.
Definition family54093:=Family SubOp 54093%num 54092%num 54094%num 54096%num 54095%num 54098%num 54097%num.
Lemma present54093:List.In family54093 families.
Proof. do 2 right. left. reflexivity. Qed.
Definition family54279:=Family XorOp 54279%num 54278%num 54278%num 54281%num 54280%num 54283%num 54282%num.
Lemma present54279:List.In family54279 families.
Proof. do 3 right. left. reflexivity. Qed.
Definition family54464:=Family OrOp 54464%num 54463%num 54463%num 54466%num 54465%num 54468%num 54467%num.
Lemma present54464:List.In family54464 families.
Proof. do 4 right. left. reflexivity. Qed.
Definition family54647:=Family AndOp 54647%num 54646%num 54646%num 54649%num 54648%num 54651%num 54650%num.
Lemma present54647:List.In family54647 families.
Proof. do 5 right. left. reflexivity. Qed.
Definition family54827:=Family AddOp 54827%num 54826%num 54828%num 54830%num 54829%num 52566%num 50550%num.
Lemma present54827:List.In family54827 families.
Proof. do 6 right. left. reflexivity. Qed.
Definition family55059:=Family AndOp 55059%num 55058%num 55058%num 55060%num 52564%num 55061%num 74839%num.
Lemma present55059:List.In family55059 families.
Proof. do 7 right. left. reflexivity. Qed.
Definition family55634:=Family AddOp 55634%num 55633%num 55635%num 19282%num 55636%num 11596%num 55636%num.
Lemma present55634:List.In family55634 families.
Proof. do 8 right. left. reflexivity. Qed.
Definition family55672:=Family AddOp 55672%num 55672%num 55674%num 19282%num 55675%num 11596%num 55675%num.
Lemma present55672:List.In family55672 families.
Proof. do 9 right. left. reflexivity. Qed.
Definition family55807:=Family AddOp 55807%num 55806%num 55808%num 55810%num 55809%num 52566%num 55809%num.
Lemma present55807:List.In family55807 families.
Proof. do 10 right. left. reflexivity. Qed.
Definition family60018:=Family AndOp 60018%num 60017%num 60017%num 60020%num 60019%num 30773%num 50550%num.
Lemma present60018:List.In family60018 families.
Proof. do 11 right. left. reflexivity. Qed.
Definition family60135:=Family OrOp 60135%num 60134%num 60134%num 60137%num 60136%num 30773%num 50550%num.
Lemma present60135:List.In family60135 families.
Proof. do 12 right. left. reflexivity. Qed.
Definition family60490:=Family XorOp 60490%num 60489%num 60489%num 60492%num 60491%num 30773%num 50550%num.
Lemma present60490:List.In family60490 families.
Proof. do 13 right. left. reflexivity. Qed.
Definition family60963:=Family SubOp 60963%num 60962%num 60964%num 60966%num 60965%num 30773%num 50550%num.
Lemma present60963:List.In family60963 families.
Proof. do 14 right. left. reflexivity. Qed.
Definition family61080:=Family AddOp 61080%num 61079%num 61081%num 61083%num 61082%num 30773%num 50550%num.
Lemma present61080:List.In family61080 families.
Proof. do 15 right. left. reflexivity. Qed.
Definition family61535:=Family AndOp 61535%num 61534%num 61534%num 61536%num 52564%num 30773%num 74839%num.
Lemma present61535:List.In family61535 families.
Proof. do 16 right. left. reflexivity. Qed.
Definition family61647:=Family OrOp 61647%num 61646%num 61646%num 61648%num 52564%num 30773%num 74839%num.
Lemma present61647:List.In family61647 families.
Proof. do 17 right. left. reflexivity. Qed.
Definition family61759:=Family XorOp 61759%num 61758%num 61758%num 61760%num 52564%num 30773%num 74839%num.
Lemma present61759:List.In family61759 families.
Proof. do 18 right. left. reflexivity. Qed.
Definition family62099:=Family AddOp 62099%num 62098%num 62100%num 62101%num 52564%num 30773%num 74839%num.
Lemma present62099:List.In family62099 families.
Proof. do 19 right. left. reflexivity. Qed.
Definition family65441:=Family AddOp 65441%num 65440%num 65442%num 52564%num 19147%num 74839%num 11602%num.
Lemma present65441:List.In family65441 families.
Proof. do 20 right. left. reflexivity. Qed.
Definition row20515:recipe:=(20515%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RCI s).
Lemma bound20515:sound row20515.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RCI). Qed.
Definition row22847:recipe:=(22847%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RSI s).
Lemma bound22847:sound row22847.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RSI). Qed.
Definition row25043:recipe:=(25043%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RWI s).
Lemma bound25043:sound row25043.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RWI). Qed.
Definition row27214:recipe:=(27214%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RC s).
Lemma bound27214:sound row27214.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RC). Qed.
Definition row29384:recipe:=(29384%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RS s).
Lemma bound29384:sound row29384.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RS). Qed.
Definition row43897:recipe:=(43897%num,fun s=>represented FixedCSRCommon.FixedCSRCommon.RW s).
Lemma bound43897:sound row43897.
Proof. move=> choices phase prev sample states v. exact (csr (RFStorage.snapshot v) FixedCSRCommon.FixedCSRCommon.RW). Qed.
Definition row50540:recipe:=(50540%num,fun s=>ReferenceREMUWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound50540:sound row50540.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceREMUWActualArithmetic.actual_value v)). Qed.
Definition row50666:recipe:=(50666%num,fun s=>Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (ReferenceREMWCoreArithmetic.calculate (Store.acc 30773%num s) (Store.acc 50550%num s))).
Lemma bound50666:sound row50666.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceREMWOverflowGuard.actual_value v)). Qed.
Definition row50800:recipe:=(50800%num,fun s=>ReferenceDIVUWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound50800:sound row50800.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceDIVUWActualArithmetic.actual_value v)). Qed.
Definition row50926:recipe:=(50926%num,fun s=>SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate (Store.acc 30773%num s) (Store.acc 50550%num s)).
Lemma bound50926:sound row50926.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceDIVWActualGuard.actual_value v)). Qed.
Definition row51061:recipe:=(51061%num,fun s=>ReferenceMULWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound51061:sound row51061.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceMULWActualArithmetic.actual_value v)). Qed.
Definition row51185:recipe:=(51185%num,fun s=>ReferenceREMUActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound51185:sound row51185.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceREMUActualArithmetic.actual_value v)). Qed.
Definition row51306:recipe:=(51306%num,fun s=>RFPortSignedReferenceCore.ReferenceREMCoreArithmetic.calculate (Store.acc 30773%num s) (Store.acc 50550%num s)).
Lemma bound51306:sound row51306.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (FixedREMGuard.actual_value v)). Qed.
Definition row51438:recipe:=(51438%num,fun s=>ReferenceDIVUActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound51438:sound row51438.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceDIVUActualArithmetic.actual_value v)). Qed.
Definition row51559:recipe:=(51559%num,fun s=>FixedDIVMath.isa_calculate (Store.acc 30773%num s) (Store.acc 50550%num s)).
Lemma bound51559:sound row51559.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (FixedDIVGuard.actual_value_unrestricted v)). Qed.
Definition row51691:recipe:=(51691%num,fun s=>expression family51691 s).
Lemma bound51691:sound row51691.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present51691). Qed.
Definition row51809:recipe:=(51809%num,fun s=>ReferenceMULHSUActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound51809:sound row51809.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceMULHSUActualArithmetic.actual_value v)). Qed.
Definition row51932:recipe:=(51932%num,fun s=>ReferenceMULHActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound51932:sound row51932.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceMULHActualArithmetic.actual_value v)). Qed.
Definition row52053:recipe:=(52053%num,fun s=>expression family52053 s).
Lemma bound52053:sound row52053.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present52053). Qed.
Definition row52174:recipe:=(52174%num,fun s=>ReferenceCSUBWActualArithmetic.calculate(Store.acc 52217%num s)(Store.acc 52183%num s)).
Lemma bound52174:sound row52174.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCSUBWActualArithmetic.actual_value v)). Qed.
Definition row52368:recipe:=(52368%num,fun s=>ReferenceCADDWActualArithmetic.calculate(Store.acc 52410%num s)(Store.acc 52377%num s)).
Lemma bound52368:sound row52368.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCADDWActualArithmetic.actual_value v)). Qed.
Definition row52557:recipe:=(52557%num,fun s=>ReferenceCADDIWActualArithmetic.calculate(Store.acc 52566%num s)(Store.acc 52564%num s)).
Lemma bound52557:sound row52557.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCADDIWActualArithmetic.actual_value v)). Qed.
Definition row53057:recipe:=(53057%num,fun s=>ReferenceLoads.calculate ReferenceLoads.CLDSP (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.CLDSP) s) (Store.acc 53066%num s))).
Lemma bound53057:sound row53057.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.CLDSP)). Qed.
Definition row53731:recipe:=(53731%num,fun s=>ReferenceLoads.calculate ReferenceLoads.CLD (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.CLD) s) (Store.acc 53066%num s))).
Lemma bound53731:sound row53731.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.CLD)). Qed.
Definition row54093:recipe:=(54093%num,fun s=>expression family54093 s).
Lemma bound54093:sound row54093.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present54093). Qed.
Definition row54279:recipe:=(54279%num,fun s=>expression family54279 s).
Lemma bound54279:sound row54279.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present54279). Qed.
Definition row54464:recipe:=(54464%num,fun s=>expression family54464 s).
Lemma bound54464:sound row54464.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present54464). Qed.
Definition row54647:recipe:=(54647%num,fun s=>expression family54647 s).
Lemma bound54647:sound row54647.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present54647). Qed.
Definition row54827:recipe:=(54827%num,fun s=>expression family54827 s).
Lemma bound54827:sound row54827.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present54827). Qed.
Definition row54941:recipe:=(54941%num,fun s=>low 64 (Store.acc 50550%num s)).
Lemma bound54941:sound row54941.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFUpper.cmv v)). Qed.
Definition row55059:recipe:=(55059%num,fun s=>expression family55059 s).
Lemma bound55059:sound row55059.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present55059). Qed.
Definition row55211:recipe:=(55211%num,fun s=>ReferenceCSRAIActualArithmetic.calculate(Store.acc 55216%num s)(Store.acc 52564%num s)).
Lemma bound55211:sound row55211.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCSRAIActualArithmetic.actual_value v)). Qed.
Definition row55366:recipe:=(55366%num,fun s=>ReferenceCSRLIActualArithmetic.calculate(Store.acc 55369%num s)(Store.acc 52564%num s)).
Lemma bound55366:sound row55366.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCSRLIActualArithmetic.actual_value v)). Qed.
Definition row55517:recipe:=(55517%num,fun s=>ReferenceCSLLIActualArithmetic.calculate(Store.acc 52566%num s)(Store.acc 52564%num s)).
Lemma bound55517:sound row55517.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceCSLLIActualArithmetic.actual_value v)). Qed.
Definition row55634:recipe:=(55634%num,fun s=>expression family55634 s).
Lemma bound55634:sound row55634.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present55634). Qed.
Definition row55672:recipe:=(55672%num,fun s=>expression family55672 s).
Lemma bound55672:sound row55672.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present55672). Qed.
Definition row55807:recipe:=(55807%num,fun s=>expression family55807 s).
Lemma bound55807:sound row55807.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present55807). Qed.
Definition row55970:recipe:=(55970%num,fun s=>DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_lui(Store.acc 19145%num s)).
Lemma bound55970:sound row55970.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFCLUIReference.actual_value v)). Qed.
Definition row56099:recipe:=(56099%num,fun s=>low 64 (Store.acc 52564%num s)).
Lemma bound56099:sound row56099.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFUpper.cli v)). Qed.
Definition row56232:recipe:=(56232%num,fun s=>low 64 (LoFirrtl.addB_ext (Store.acc 19147%num s) (from_nat 2 2))).
Lemma bound56232:sound row56232.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFShortRef.actual_value v RFShortRef.JALR)). Qed.
Definition row56267:recipe:=(56267%num,fun s=>low 64 (LoFirrtl.addB_ext (Store.acc 19147%num s) (from_nat 2 2))).
Lemma bound56267:sound row56267.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFShortRef.actual_value v RFShortRef.JAL)). Qed.
Definition row56794:recipe:=(56794%num,fun s=>ReferenceLoads.calculate ReferenceLoads.CLWSP (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.CLWSP) s) (Store.acc 53066%num s))).
Lemma bound56794:sound row56794.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.CLWSP)). Qed.
Definition row57485:recipe:=(57485%num,fun s=>ReferenceLoads.calculate ReferenceLoads.CLW (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.CLW) s) (Store.acc 53066%num s))).
Lemma bound57485:sound row57485.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.CLW)). Qed.
Definition row57825:recipe:=(57825%num,fun s=>ReferenceSRAWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound57825:sound row57825.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRAWActualArithmetic.actual_value v)). Qed.
Definition row57950:recipe:=(57950%num,fun s=>ReferenceSRLWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound57950:sound row57950.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRLWActualArithmetic.actual_value v)). Qed.
Definition row58074:recipe:=(58074%num,fun s=>ReferenceSLLWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound58074:sound row58074.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSLLWActualArithmetic.actual_value v)). Qed.
Definition row58198:recipe:=(58198%num,fun s=>ReferenceSUBWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound58198:sound row58198.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSUBWActualArithmetic.actual_value v)). Qed.
Definition row58323:recipe:=(58323%num,fun s=>ReferenceADDWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound58323:sound row58323.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceADDWActualArithmetic.actual_value v)). Qed.
Definition row58444:recipe:=(58444%num,fun s=>ReferenceSRAIWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound58444:sound row58444.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRAIWActualArithmetic.actual_value v)). Qed.
Definition row58564:recipe:=(58564%num,fun s=>ReferenceSRLIWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound58564:sound row58564.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRLIWActualArithmetic.actual_value v)). Qed.
Definition row58683:recipe:=(58683%num,fun s=>ReferenceSLLIWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound58683:sound row58683.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSLLIWActualArithmetic.actual_value v)). Qed.
Definition row58802:recipe:=(58802%num,fun s=>ReferenceADDIWActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 58809%num s)).
Lemma bound58802:sound row58802.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceADDIWActualArithmetic.actual_value v)). Qed.
Definition row59253:recipe:=(59253%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LD (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LD) s) (Store.acc 53066%num s))).
Lemma bound59253:sound row59253.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LD)). Qed.
Definition row59654:recipe:=(59654%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LWU (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LWU) s) (Store.acc 53066%num s))).
Lemma bound59654:sound row59654.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LWU)). Qed.
Definition row60018:recipe:=(60018%num,fun s=>expression family60018 s).
Lemma bound60018:sound row60018.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present60018). Qed.
Definition row60135:recipe:=(60135%num,fun s=>expression family60135 s).
Lemma bound60135:sound row60135.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present60135). Qed.
Definition row60252:recipe:=(60252%num,fun s=>ReferenceSRAActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound60252:sound row60252.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRAActualArithmetic.actual_value v)). Qed.
Definition row60372:recipe:=(60372%num,fun s=>ReferenceSRLActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound60372:sound row60372.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRLActualArithmetic.actual_value v)). Qed.
Definition row60490:recipe:=(60490%num,fun s=>expression family60490 s).
Lemma bound60490:sound row60490.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present60490). Qed.
Definition row60607:recipe:=(60607%num,fun s=>zext 63[::(to_Zpos(low 64(Store.acc 30773%num s)) <? to_Zpos(low 64(Store.acc 50550%num s)))%Z]).
Lemma bound60607:sound row60607.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceComparisonActualArithmetic.unsigned_value v)). Qed.
Definition row60725:recipe:=(60725%num,fun s=>zext 63[::(to_Z(low 64(Store.acc 30773%num s)) <? to_Z(low 64(Store.acc 50550%num s)))%Z]).
Lemma bound60725:sound row60725.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceComparisonActualArithmetic.signed_value v)). Qed.
Definition row60845:recipe:=(60845%num,fun s=>ReferenceSLLActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 50550%num s)).
Lemma bound60845:sound row60845.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSLLActualArithmetic.actual_value v)). Qed.
Definition row60963:recipe:=(60963%num,fun s=>expression family60963 s).
Lemma bound60963:sound row60963.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present60963). Qed.
Definition row61080:recipe:=(61080%num,fun s=>expression family61080 s).
Lemma bound61080:sound row61080.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present61080). Qed.
Definition row61194:recipe:=(61194%num,fun s=>ReferenceSRAIActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound61194:sound row61194.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRAIActualArithmetic.actual_value v)). Qed.
Definition row61309:recipe:=(61309%num,fun s=>ReferenceSRLIActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound61309:sound row61309.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSRLIActualArithmetic.actual_value v)). Qed.
Definition row61422:recipe:=(61422%num,fun s=>ReferenceSLLIActualArithmetic.calculate(Store.acc 30773%num s)(Store.acc 52564%num s)).
Lemma bound61422:sound row61422.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceSLLIActualArithmetic.actual_value v)). Qed.
Definition row61535:recipe:=(61535%num,fun s=>expression family61535 s).
Lemma bound61535:sound row61535.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present61535). Qed.
Definition row61647:recipe:=(61647%num,fun s=>expression family61647 s).
Lemma bound61647:sound row61647.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present61647). Qed.
Definition row61759:recipe:=(61759%num,fun s=>expression family61759 s).
Lemma bound61759:sound row61759.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present61759). Qed.
Definition row61871:recipe:=(61871%num,fun s=>zext 63[::(to_Zpos(low 64(Store.acc 30773%num s)) <? to_Zpos(Store.acc 52564%num s))%Z]).
Lemma bound61871:sound row61871.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceImmediateComparisonActualArithmetic.unsigned_value v)). Qed.
Definition row61984:recipe:=(61984%num,fun s=>zext 63[::(to_Z(low 64(Store.acc 30773%num s)) <? to_Z(Store.acc 52564%num s))%Z]).
Lemma bound61984:sound row61984.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceImmediateComparisonActualArithmetic.signed_value v)). Qed.
Definition row62099:recipe:=(62099%num,fun s=>expression family62099 s).
Lemma bound62099:sound row62099.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present62099). Qed.
Definition row63066:recipe:=(63066%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LHU (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LHU) s) (Store.acc 53066%num s))).
Lemma bound63066:sound row63066.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LHU)). Qed.
Definition row63466:recipe:=(63466%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LBU (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LBU) s) (Store.acc 53066%num s))).
Lemma bound63466:sound row63466.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LBU)). Qed.
Definition row63866:recipe:=(63866%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LW (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LW) s) (Store.acc 53066%num s))).
Lemma bound63866:sound row63866.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LW)). Qed.
Definition row64269:recipe:=(64269%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LH (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LH) s) (Store.acc 53066%num s))).
Lemma bound64269:sound row64269.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LH)). Qed.
Definition row64656:recipe:=(64656%num,fun s=>ReferenceLoads.calculate ReferenceLoads.LB (RefLoadShiftMath.read_shift (Store.acc (ReferenceLoads.address ReferenceLoads.LB) s) (Store.acc 53066%num s))).
Lemma bound64656:sound row64656.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceLoads.actual_value v ReferenceLoads.LB)). Qed.
Definition row65185:recipe:=(65185%num,fun s=>low 64 (LoFirrtl.addB_ext (Store.acc 19147%num s) (from_nat 3 4))).
Lemma bound65185:sound row65185.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceJumpLinkArithmetic.actual_value v ReferenceJumpLinkArithmetic.JALR)). Qed.
Definition row65334:recipe:=(65334%num,fun s=>low 64 (LoFirrtl.addB_ext (Store.acc 19147%num s) (from_nat 3 4))).
Lemma bound65334:sound row65334.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (ReferenceJumpLinkArithmetic.actual_value v ReferenceJumpLinkArithmetic.JAL)). Qed.
Definition row65441:recipe:=(65441%num,fun s=>expression family65441 s).
Lemma bound65441:sound row65441.
Proof. move=> choices phase prev sample states v. exact (RFArithmetic.actual_data (RFStorage.snapshot v) _ present65441). Qed.
Definition row65513:recipe:=(65513%num,fun s=>low 64 (LoFirrtl.addB_ext (Store.acc 52564%num s) (from_nat 1 0))).
Lemma bound65513:sound row65513.
Proof. move=> choices phase prev sample states v. exact (f_equal (low 64) (RFUpper.lui v)). Qed.
Definition book:seq recipe:=[::row20515;row22847;row25043;row27214;row29384;row43897;row50540;row50666;row50800;row50926;row51061;row51185;row51306;row51438;row51559;row51691;row51809;row51932;row52053;row52174;row52368;row52557;row53057;row53731;row54093;row54279;row54464;row54647;row54827;row54941;row55059;row55211;row55366;row55517;row55634;row55672;row55807;row55970;row56099;row56232;row56267;row56794;row57485;row57825;row57950;row58074;row58198;row58323;row58444;row58564;row58683;row58802;row59253;row59654;row60018;row60135;row60252;row60372;row60490;row60607;row60725;row60845;row60963;row61080;row61194;row61309;row61422;row61535;row61647;row61759;row61871;row61984;row62099;row63066;row63466;row63866;row64269;row64656;row65185;row65334;row65441;row65513].
Lemma coverage:map fst book=map row_data writes.
Proof. reflexivity. Qed.
Lemma certified:List.Forall sound book.
Proof.
 constructor;first exact bound20515.
 constructor;first exact bound22847.
 constructor;first exact bound25043.
 constructor;first exact bound27214.
 constructor;first exact bound29384.
 constructor;first exact bound43897.
 constructor;first exact bound50540.
 constructor;first exact bound50666.
 constructor;first exact bound50800.
 constructor;first exact bound50926.
 constructor;first exact bound51061.
 constructor;first exact bound51185.
 constructor;first exact bound51306.
 constructor;first exact bound51438.
 constructor;first exact bound51559.
 constructor;first exact bound51691.
 constructor;first exact bound51809.
 constructor;first exact bound51932.
 constructor;first exact bound52053.
 constructor;first exact bound52174.
 constructor;first exact bound52368.
 constructor;first exact bound52557.
 constructor;first exact bound53057.
 constructor;first exact bound53731.
 constructor;first exact bound54093.
 constructor;first exact bound54279.
 constructor;first exact bound54464.
 constructor;first exact bound54647.
 constructor;first exact bound54827.
 constructor;first exact bound54941.
 constructor;first exact bound55059.
 constructor;first exact bound55211.
 constructor;first exact bound55366.
 constructor;first exact bound55517.
 constructor;first exact bound55634.
 constructor;first exact bound55672.
 constructor;first exact bound55807.
 constructor;first exact bound55970.
 constructor;first exact bound56099.
 constructor;first exact bound56232.
 constructor;first exact bound56267.
 constructor;first exact bound56794.
 constructor;first exact bound57485.
 constructor;first exact bound57825.
 constructor;first exact bound57950.
 constructor;first exact bound58074.
 constructor;first exact bound58198.
 constructor;first exact bound58323.
 constructor;first exact bound58444.
 constructor;first exact bound58564.
 constructor;first exact bound58683.
 constructor;first exact bound58802.
 constructor;first exact bound59253.
 constructor;first exact bound59654.
 constructor;first exact bound60018.
 constructor;first exact bound60135.
 constructor;first exact bound60252.
 constructor;first exact bound60372.
 constructor;first exact bound60490.
 constructor;first exact bound60607.
 constructor;first exact bound60725.
 constructor;first exact bound60845.
 constructor;first exact bound60963.
 constructor;first exact bound61080.
 constructor;first exact bound61194.
 constructor;first exact bound61309.
 constructor;first exact bound61422.
 constructor;first exact bound61535.
 constructor;first exact bound61647.
 constructor;first exact bound61759.
 constructor;first exact bound61871.
 constructor;first exact bound61984.
 constructor;first exact bound62099.
 constructor;first exact bound63066.
 constructor;first exact bound63466.
 constructor;first exact bound63866.
 constructor;first exact bound64269.
 constructor;first exact bound64656.
 constructor;first exact bound65185.
 constructor;first exact bound65334.
 constructor;first exact bound65441.
 constructor;first exact bound65513.
 constructor.
Qed.
Local Opaque book writes.
Fixpoint compute (table:seq recipe) (k:VarOrder.T) (s:Store.t):bits:=
 if table is p::rest then
  if (k==p.1) then low 64 (p.2 s) else compute rest k s
 else zeros 64.
Lemma found table k:List.Forall sound table -> List.In k (map fst table) ->
 forall choices phase prev sample states (v:edge_view choices phase prev sample states),
 low 64 (Store.acc k (lane_store v))=compute table k (lane_store v).
Proof.
 elim:table=>[|p tail IH] H M choices phase prev sample states v;first contradiction.
 cbn [compute]. case E:((k==p.1)).
 - have EQ:=elimT eqP E. rewrite EQ. exact (List.Forall_inv H _ _ _ _ _ v).
 - apply IH;first exact (List.Forall_inv_tail H).
   case:M=>[F|M];last exact M. subst k. rewrite eqxx in E. discriminate E.
Qed.
Lemma member cfg s xs k:winner cfg s xs=Some k ->List.In k (map row_data xs).
Proof.
 elim:xs=>[|a xs IH];first discriminate.
 cbn [winner]. case:(row_active cfg s a)=>E.
 - left. exact (Some_inj E).
 - right. exact (IH E).
Qed.
Lemma hit e choices phase prev sample states (v:edge_view choices phase prev sample states) k:
 RFLocalStep.selected e (lane_store v)=Some k ->
 low 64 (Store.acc k (lane_store v))=compute book k (lane_store v).
Proof.
 rewrite /RFLocalStep.selected. case:(is_zero _);first discriminate.
 move=> H. refine (found _ _ certified _ _ _ _ _ _ v).
 rewrite coverage. exact (member _ _ _ _ H).
Qed.
Definition interpreted (ev:option (VarOrder.T*Store.t)):=
 if ev is Some (k,s) then compute book k s else zeros 64.
Definition current e s past:=interpreted (RFJointReadOrigin.take_now e s (RFJointReadOrigin.newest e past)).
Lemma step e choices phase prev sample states (v:edge_view choices phase prev sample states) old:
 RFJointReadOrigin.value old=interpreted old ->
 RFJointReadOrigin.value (RFJointReadOrigin.take_now e (lane_store v) old)=
 interpreted (RFJointReadOrigin.take_now e (lane_store v) old).
Proof.
 move=> H. rewrite /RFJointReadOrigin.take_now /RFJointReadOrigin.event.
 case E:(RFLocalStep.selected e (lane_store v))=>[k|];last exact H.
 exact (hit _ _ _ _ _ _ v _ E).
Qed.
Lemma previous e choices start xs states stores:
 logged choices start xs states stores ->
 RFJointReadOrigin.value (RFJointReadOrigin.newest e stores)=interpreted (RFJointReadOrigin.newest e stores).
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 cbn [RFJointReadOrigin.newest]. case:(is_zero _);last reflexivity.
 exact (step _ _ _ _ _ _ v _ IH).
Qed.
Lemma no_enable b:is_zero b=true ->is_zero (C.fit (Fuint 1) b)=true.
Proof. by case:b=>[|[] [|a tail]]. Qed.
Lemma present e choices inputs result state stores:
 generated_lo_run choices inputs=Some result ->
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 RFJointReadOrigin.current e (C.current_values state) (behead stores)=current e (C.current_values state) (behead stores).
Proof.
 move=> Run Root [start [Init Log]].
 have Empty:samples inputs=[::] ->RFLocalStep.selected e (C.current_values state)=None.
 { move=> Nil.
   have Count:R.input_count inputs=0.
   { have W:=f_equal (@size C.sample) Nil. by rewrite /samples size_map size_iota in W. }
   have [st [R0 Off]]:=CSRPortResetRun.CSRPortResetRun.empty_disabled _ _ _ Run Count.
   rewrite Root in R0. have Eq:=Some_inj R0. subst st.
   have [st [te Snap]]:=S.observed _ _ _ Run. have At:=S.root Snap.
   rewrite Root in At. have Eq:=Some_inj At. subst st.
   rewrite /RFLocalStep.selected (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) (no_enable _ Off).
   reflexivity. }
 clear Init Run. remember (samples inputs) as xs eqn:Hx in Log. remember (C.final_state result) as states eqn:Hs in Log.
 rewrite -Hs in Root. destruct Log as [|prefix previous0 prior sample next st Log Eval At].
 - rewrite /current /RFJointReadOrigin.current /RFJointReadOrigin.take_now /RFJointReadOrigin.event (Empty (Logic.eq_sym Hx)).
   reflexivity.
 - rewrite At in Root. have Eq:=Some_inj Root. subst state.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have H:=view_root v. rewrite At in H. have Eq:=Some_inj H. subst st.
   exact (step e _ _ _ _ _ v _ (previous e _ _ _ _ _ Log)).
Qed.
Section Execution.
Import RFWriteback RFCapture.
Definition alu_value (s:Store.t):=
 if (Store.acc 76115%num s)==from_nat 7 4 then C.fit (Fuint 64) (evaluate XorOp (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 6 then C.fit (Fuint 64) (evaluate OrOp (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 7 then C.fit (Fuint 64) (evaluate AndOp (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 64 then C.fit (Fuint 64) (evaluate AddOp (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 8 then C.fit (Fuint 64) (evaluate SubOp (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 1 then C.fit (Fuint 64) (ReferenceSLLActualArithmetic.calculate (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 5 then C.fit (Fuint 64) (ReferenceSRLActualArithmetic.calculate (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 13 then C.fit (Fuint 64) (ReferenceSRAActualArithmetic.calculate (Store.acc 76117%num s) (Store.acc 76116%num s)) else
 if (Store.acc 76115%num s)==from_nat 7 96 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (LoFirrtl.addB_ext (Store.acc 76117%num s) (Store.acc 76116%num s))) else
 if (Store.acc 76115%num s)==from_nat 7 40 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (RFSub.dut_sub64_result65 (Store.acc 76117%num s) (Store.acc 76116%num s))) else
 if (Store.acc 76115%num s)==from_nat 7 33 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SLLWArithmeticFacts.SLLWArithmeticFacts.unword (Store.acc 76117%num s) (Store.acc 76116%num s))) else
 if (Store.acc 76115%num s)==from_nat 7 37 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRLWArithmeticFacts.SRLWArithmeticFacts.unword (Store.acc 76117%num s) (Store.acc 76116%num s))) else
 if (Store.acc 76115%num s)==from_nat 7 45 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (SRAWArithmeticFacts.SRAWArithmeticFacts.unword (Store.acc 76117%num s) (Store.acc 76116%num s))) else
 if (Store.acc 76115%num s)==from_nat 7 2 then C.fit (Fuint 64) (zext 63 [::(to_Z (Store.acc 76117%num s) <? to_Z (Store.acc 76116%num s))%Z]) else
 if (Store.acc 76115%num s)==from_nat 7 3 then C.fit (Fuint 64) (zext 63 [::(to_Zpos (Store.acc 76117%num s) <? to_Zpos (Store.acc 76116%num s))%Z]) else
 if (Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::true]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 3 4))) else
 if (Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::false]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 2 2))) else
 if (Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::true]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 3 4))) else
 if (Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::false]) then C.fit (Fuint 64) (low 64 (LoFirrtl.addB_ext (RFLinkPC.pc_sign_extension39 (Store.acc 76112%num s)) (from_nat 2 2))) else
 C.fit (Fuint 64) (Store.acc 8860%num s).
Lemma alu_source {choices phase prev sample states} (v:edge_view choices phase prev sample states):
 RFALU.alu_result (lane_store v) ->C.fit (Fuint 64) (Store.acc 8860%num (lane_store v))=alu_value (lane_store v).
Proof.
 move=> A. pose s:=lane_store v. have Wire:=path_value (RFStorage.snapshot v) _ _ _ _ RFLogical.route.
 change (Store.acc 8860%num s=C.fit (Fuint 64) (Store.acc 76393%num s)) in Wire.
 change (C.fit (Fuint 64) (Store.acc 8860%num s)=alu_value s). rewrite /alu_value.
 case E4:((Store.acc 76115%num s)==from_nat 7 4).
 { have Eq:=elimT eqP E4. have Out:=A XorOp Logic.eq_refl Eq. unfold s. rewrite Out. reflexivity. }
 case E6:((Store.acc 76115%num s)==from_nat 7 6).
 { have Eq:=elimT eqP E6. have Out:=A OrOp Logic.eq_refl Eq. unfold s. rewrite Out. reflexivity. }
 case E7:((Store.acc 76115%num s)==from_nat 7 7).
 { have Eq:=elimT eqP E7. have Out:=A AndOp Logic.eq_refl Eq. unfold s. rewrite Out. reflexivity. }
 case E64:((Store.acc 76115%num s)==from_nat 7 64).
 { have Eq:=elimT eqP E64. have Out:=A AddOp Logic.eq_refl Eq. unfold s. rewrite Out. reflexivity. }
 case E8:((Store.acc 76115%num s)==from_nat 7 8).
 { have Eq:=elimT eqP E8. have Out:=A SubOp Logic.eq_refl Eq. unfold s. rewrite Out. reflexivity. }
 case E1:((Store.acc 76115%num s)==from_nat 7 1).
 { have Eq:=elimT eqP E1. have Out:=DUTSLL64Output.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E5:((Store.acc 76115%num s)==from_nat 7 5).
 { have Eq:=elimT eqP E5. have Out:=DUTSRL64Output.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E13:((Store.acc 76115%num s)==from_nat 7 13).
 { have Eq:=elimT eqP E13. have Out:=DUTSRA64Output.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E96:((Store.acc 76115%num s)==from_nat 7 96).
 { have Eq:=elimT eqP E96. have Out:=DUTADDWOutput.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E40:((Store.acc 76115%num s)==from_nat 7 40).
 { have Eq:=elimT eqP E40. have Out:=DUTSUBWOutput.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E33:((Store.acc 76115%num s)==from_nat 7 33).
 { have Eq:=elimT eqP E33. have Out:=DUTSLLWOutput.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E37:((Store.acc 76115%num s)==from_nat 7 37).
 { have Eq:=elimT eqP E37. have Out:=DUTSRLWOutput.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E45:((Store.acc 76115%num s)==from_nat 7 45).
 { have Eq:=elimT eqP E45. have Out:=DUTSRAWOutput.selected_output v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E2:((Store.acc 76115%num s)==from_nat 7 2).
 { have Eq:=elimT eqP E2. have Out:=DUTComparisonViewOutput.actual_output v 2 (or_introl Logic.eq_refl) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E3:((Store.acc 76115%num s)==from_nat 7 3).
 { have Eq:=elimT eqP E3. have Out:=DUTComparisonViewOutput.actual_output v 3 (or_intror (or_introl Logic.eq_refl)) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E884:((Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::true])).
 { have /andP[/eqP Tag /eqP Width]:=E884. have Out:=DUTJumpLinkPCValue.selected_output v true Tag Width.
   unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E882:((Store.acc 76115%num s==from_nat 7 88) && (Store.acc 80960%num s==[::false])).
 { have /andP[/eqP Tag /eqP Width]:=E882. have Out:=RFShortPC.selected_output v true Tag Width.
   unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E904:((Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::true])).
 { have /andP[/eqP Tag /eqP Width]:=E904. have Out:=DUTJumpLinkPCValue.selected_output v false Tag Width.
   unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E902:((Store.acc 76115%num s==from_nat 7 90) && (Store.acc 80960%num s==[::false])).
 { have /andP[/eqP Tag /eqP Width]:=E902. have Out:=RFShortPC.selected_output v false Tag Width.
   unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 reflexivity.
Qed.
Definition mdu_value (s:Store.t):=
 if (Store.acc 76045%num s)==from_nat 7 0 then C.fit (Fuint 64) (low 64 (Store.acc 79656%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 1 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79656%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 2 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79656%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 3 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79656%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 4 then C.fit (Fuint 64) (low 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 5 then C.fit (Fuint 64) (low 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 6 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 7 then C.fit (Fuint 64) (NBitsDef.extract 127 64 (Store.acc 79652%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 8 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79656%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 12 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 13 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 14 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 if (Store.acc 76045%num s)==from_nat 7 15 then C.fit (Fuint 64) (Word32SignExtensionFacts.Word32SignExtensionFacts.calculate (Store.acc 79640%num s)) else
 C.fit (Fuint 64) (Store.acc 8858%num s).
Lemma mdu_source {choices phase prev sample states} (v:edge_view choices phase prev sample states):
 RFALU.alu_result (lane_store v) ->C.fit (Fuint 64) (Store.acc 8858%num (lane_store v))=mdu_value (lane_store v).
Proof.
 move=> A. pose s:=lane_store v. have Wire:=path_value (RFStorage.snapshot v) _ _ _ _ RFProduct.route.
 change (Store.acc 8858%num s=C.fit (Fuint 64) (Store.acc 76391%num s)) in Wire.
 change (C.fit (Fuint 64) (Store.acc 8858%num s)=mdu_value s). rewrite /mdu_value.
 case E0:((Store.acc 76045%num s)==from_nat 7 0).
 { have Eq:=elimT eqP E0. have Out:=DUTMULResult.actual_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E1:((Store.acc 76045%num s)==from_nat 7 1).
 { have Eq:=elimT eqP E1. have Out:=DUTMULHighResult.actual_result v DUTMULHighResultFacts.SignedSigned Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E2:((Store.acc 76045%num s)==from_nat 7 2).
 { have Eq:=elimT eqP E2. have Out:=DUTMULHighResult.actual_result v DUTMULHighResultFacts.SignedUnsigned Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E3:((Store.acc 76045%num s)==from_nat 7 3).
 { have Eq:=elimT eqP E3. have Out:=DUTMULHighResult.actual_result v DUTMULHighResultFacts.UnsignedUnsigned Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E4:((Store.acc 76045%num s)==from_nat 7 4).
 { have Eq:=elimT eqP E4. have Out:=DUTDIVSelectedResult.raw_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E5:((Store.acc 76045%num s)==from_nat 7 5).
 { have Eq:=elimT eqP E5. have Out:=DUTDIVUSelectedResult.raw_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E6:((Store.acc 76045%num s)==from_nat 7 6).
 { have Eq:=elimT eqP E6. have Out:=DUTREMSelectedResult.raw_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E7:((Store.acc 76045%num s)==from_nat 7 7).
 { have Eq:=elimT eqP E7. have Out:=DUTREMUSelectedResult.raw_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E8:((Store.acc 76045%num s)==from_nat 7 8).
 { have Eq:=elimT eqP E8. have Out:=DUTMULWResult.actual_result v Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E12:((Store.acc 76045%num s)==from_nat 7 12).
 { have Eq:=elimT eqP E12. have Out:=DUTSignedWordControl.selected_word v 12 (or_introl Logic.eq_refl) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E13:((Store.acc 76045%num s)==from_nat 7 13).
 { have Eq:=elimT eqP E13. have Out:=DUTUnsignedWordControl.selected_word v 13 (or_introl Logic.eq_refl) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E14:((Store.acc 76045%num s)==from_nat 7 14).
 { have Eq:=elimT eqP E14. have Out:=DUTSignedWordControl.selected_word v 14 (or_intror (or_introl Logic.eq_refl)) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 case E15:((Store.acc 76045%num s)==from_nat 7 15).
 { have Eq:=elimT eqP E15. have Out:=DUTUnsignedWordControl.selected_word v 15 (or_intror (or_introl Logic.eq_refl)) Eq. unfold s in Wire |- *. rewrite Wire Out !fit_idempotent. reflexivity. }
 reflexivity.
Qed.
Definition performance (l:lane) (s:Store.t):=
 match l with
 | AluLane=>alu_value s
 | MduLane=>mdu_value s
 | LsuLane=>C.fit (Fuint 64) (DUTLoadResultRoute.selected_data s)
 | CsrLane=>CSRVisible.exposes (RFJointCSRDUT.dut_source (Store.acc 78898%num s) s)
 | MouLane=>zeros 64
 end.
Lemma performance_at {choices phase prev sample states} (v:edge_view choices phase prev sample states) l:
 RFALU.alu_result (lane_store v) -> C.fit (Fuint 64) (Store.acc (commit_port l) (lane_store v))=performance l (lane_store v).
Proof.
 move=> A. destruct l.
 - exact (alu_source v A).
 - have V:=DUTLoadResultRoute.actual_result_cases v.
   unfold lane_store in V |- *. cbn [commit_port performance].
   rewrite (path_value (RFStorage.snapshot v) _ _ _ _ RFLSU.route) V fit_idempotent. reflexivity.
 - exact (mdu_source v A).
 - rewrite fit_uint_low. exact (RFJointCSRDUT.dut (RFStorage.snapshot v)).
 - have Snap:=RFStorage.snapshot v.
   have [word [Eval Value]]:=S.connections Snap _ _ (connection_pending _ _ mou_member no_reg).
   change (Some (zeros 64)=Some word) in Eval. have Eq:=Some_inj Eval. subst word.
   cbn [commit_port performance]. unfold lane_store. rewrite Value (wire Snap _ _ mou_width). reflexivity.
Qed.
Definition computed (x:Store.t):=performance (RFJointUnitRange.lane_of (C.fit (Fuint 3) (Store.acc 8367%num x))) x.
Definition captured past:=if RFCommit.owner past is Some x then computed x else zeros 64.
Lemma filled choices init start xs states past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states past ->
 forall phase sample final (u:edge_view choices phase states sample final),
 RFJointUnitRange.result_at (lane_store u)=captured past.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root]=>p i next u.
 - pose l:=RFJointUnitRange.lane_of (Store.acc 8279%num (lane_store u)).
   have [st [At [_ Z]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0]
     0%num [::] [::] init start lo_module_0_ports lo_module_0_stmts (reg l) 64 1298%num
     (decl_prefix l) (decl_suffix l) nutcore_top_lookup (decl_split l) (decl_after l) (pending_frame l) Init.
   have B:=lane_current_carry u (reg l) 64 1298%num (decl_prefix l) (decl_suffix l)
      st At (decl_split l) (decl_after l) (pending_frame l).
   change (C.fit (Fuint 64) (Store.acc (reg l) (lane_store u))=zeros 64).
   rewrite B Z. reflexivity.
 - have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
   change (RFJointUnitRange.result_at (lane_store u)=captured (lane_store v::prior)).
   rewrite /captured. cbn [RFCommit.owner]. case En:(is_zero (Store.acc 8856%num (lane_store v))).
   + have Tag:Store.acc 8279%num (lane_store u)=Store.acc 8279%num (lane_store v):=
       proj1 (RFPortJointUnitCapture.RFPortJointUnitCapture.locked v u) En RFPortJointUnitRegister.RFPortJointUnitRegister.FunctionUnit.
     pose l:=RFJointUnitRange.lane_of (Store.acc 8279%num (lane_store v)).
     have B:=lane_current_carry u (reg l) 64 1298%num (decl_prefix l) (decl_suffix l)
       (view_state v) (view_root v) (decl_split l) (decl_after l) (pending_frame l).
     rewrite /RFJointUnitRange.result_at Tag.
     change (C.fit (Fuint 64) (Store.acc (reg l) (lane_store u))=captured prior).
     rewrite B (RFCommit.held v l En) fit_idempotent. exact (IH _ _ _ v).
   + rewrite /RFJointUnitRange.result_at (RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v u En)
      (lane_two_views _ _ _ _ _ _ _ _ v u _ En) fit_idempotent.
     apply (performance_at v). exact (List.Forall_inv (RFALU.results _ _ _ _ _ (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v)))).
Qed.
Fixpoint physical e (stores:seq Store.t):bits:=
 if stores is x::prior then
  if is_zero (Store.acc 8544%num x) then
   if is_zero (Store.acc 8429%num x) then physical e prior
   else if to_nat (Store.acc 8427%num x)==index e then captured prior else physical e prior
  else zeros 64
 else zeros 64.
Lemma latest_issue choices init start xs states past e:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states past ->
 RFJointUnitRange.physical e past=physical e past.
Proof.
 move=> Init Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 pose x:=lane_store v.
 change (RFJointUnitRange.physical e (x::prior)=physical e (x::prior)).
 rewrite /RFJointUnitRange.physical in IH |- *. cbn [latest physical].
 case:(is_zero (Store.acc 8544%num x));last reflexivity.
 case:(is_zero (Store.acc 8429%num x));first exact IH.
 case:(to_nat (Store.acc 8427%num x)==index e);last exact IH.
 exact (filled _ _ _ _ _ _ Init Log _ _ _ v).
Qed.
Lemma issued e choices inputs result stores:actual_log choices inputs result stores ->
 RFJointUnitRange.physical e (behead stores)=physical e (behead stores).
Proof.
 move=> [start [Init Log]]. destruct Log;first reflexivity.
 exact (latest_issue _ _ _ _ _ _ e Init Log).
Qed.
End Execution.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (phase inputs) state ->
 physical e (behead stores)=
 current e (C.current_values state) (behead stores).
Section Exact.
Variables (e:entry) (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Member:List.In e lanes.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma equivalent:
 property (target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result.
Proof.
 refine (iff_trans (RFJointUnitRange.equivalent _ _ _ _ Member Run) _).
 split=> H st stores Root Log Enabled.
 - rewrite -(issued e _ _ _ _ Log) -(present e _ _ _ _ _ Run Root Log). exact (H _ _ Root Log Enabled).
 - rewrite (issued e _ _ _ _ Log) (present e _ _ _ _ _ Run Root Log). exact (H _ _ Root Log Enabled).
Qed.
End Exact.
Theorem exact75 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_12_75 choices (phase inputs) (C.final_state result)
  <->scope lane_1 choices inputs result).
Proof. exact (equivalent lane_1 choices inputs result member_1). Qed.
Theorem exact74 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_13_74 choices (phase inputs) (C.final_state result)
  <->scope lane_2 choices inputs result).
Proof. exact (equivalent lane_2 choices inputs result member_2). Qed.
Theorem exact73 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_14_73 choices (phase inputs) (C.final_state result)
  <->scope lane_3 choices inputs result).
Proof. exact (equivalent lane_3 choices inputs result member_3). Qed.
Theorem exact72 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_15_72 choices (phase inputs) (C.final_state result)
  <->scope lane_4 choices inputs result).
Proof. exact (equivalent lane_4 choices inputs result member_4). Qed.
Theorem exact71 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_16_71 choices (phase inputs) (C.final_state result)
  <->scope lane_5 choices inputs result).
Proof. exact (equivalent lane_5 choices inputs result member_5). Qed.
Theorem exact70 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_17_70 choices (phase inputs) (C.final_state result)
  <->scope lane_6 choices inputs result).
Proof. exact (equivalent lane_6 choices inputs result member_6). Qed.
Theorem exact69 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_18_69 choices (phase inputs) (C.final_state result)
  <->scope lane_7 choices inputs result).
Proof. exact (equivalent lane_7 choices inputs result member_7). Qed.
Theorem exact68 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_19_68 choices (phase inputs) (C.final_state result)
  <->scope lane_8 choices inputs result).
Proof. exact (equivalent lane_8 choices inputs result member_8). Qed.
Theorem exact67 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_20_67 choices (phase inputs) (C.final_state result)
  <->scope lane_9 choices inputs result).
Proof. exact (equivalent lane_9 choices inputs result member_9). Qed.
Theorem exact66 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_21_66 choices (phase inputs) (C.final_state result)
  <->scope lane_10 choices inputs result).
Proof. exact (equivalent lane_10 choices inputs result member_10). Qed.
Theorem exact65 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_22_65 choices (phase inputs) (C.final_state result)
  <->scope lane_11 choices inputs result).
Proof. exact (equivalent lane_11 choices inputs result member_11). Qed.
Theorem exact64 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_23_64 choices (phase inputs) (C.final_state result)
  <->scope lane_12 choices inputs result).
Proof. exact (equivalent lane_12 choices inputs result member_12). Qed.
Theorem exact63 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_24_63 choices (phase inputs) (C.final_state result)
  <->scope lane_13 choices inputs result).
Proof. exact (equivalent lane_13 choices inputs result member_13). Qed.
Theorem exact62 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_25_62 choices (phase inputs) (C.final_state result)
  <->scope lane_14 choices inputs result).
Proof. exact (equivalent lane_14 choices inputs result member_14). Qed.
Theorem exact61 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_26_61 choices (phase inputs) (C.final_state result)
  <->scope lane_15 choices inputs result).
Proof. exact (equivalent lane_15 choices inputs result member_15). Qed.
Theorem exact60 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_27_60 choices (phase inputs) (C.final_state result)
  <->scope lane_16 choices inputs result).
Proof. exact (equivalent lane_16 choices inputs result member_16). Qed.
Theorem exact59 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_28_59 choices (phase inputs) (C.final_state result)
  <->scope lane_17 choices inputs result).
Proof. exact (equivalent lane_17 choices inputs result member_17). Qed.
Theorem exact58 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_29_58 choices (phase inputs) (C.final_state result)
  <->scope lane_18 choices inputs result).
Proof. exact (equivalent lane_18 choices inputs result member_18). Qed.
Theorem exact57 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_30_57 choices (phase inputs) (C.final_state result)
  <->scope lane_19 choices inputs result).
Proof. exact (equivalent lane_19 choices inputs result member_19). Qed.
Theorem exact56 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_31_56 choices (phase inputs) (C.final_state result)
  <->scope lane_20 choices inputs result).
Proof. exact (equivalent lane_20 choices inputs result member_20). Qed.
Theorem exact55 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_32_55 choices (phase inputs) (C.final_state result)
  <->scope lane_21 choices inputs result).
Proof. exact (equivalent lane_21 choices inputs result member_21). Qed.
Theorem exact54 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_33_54 choices (phase inputs) (C.final_state result)
  <->scope lane_22 choices inputs result).
Proof. exact (equivalent lane_22 choices inputs result member_22). Qed.
Theorem exact53 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_34_53 choices (phase inputs) (C.final_state result)
  <->scope lane_23 choices inputs result).
Proof. exact (equivalent lane_23 choices inputs result member_23). Qed.
Theorem exact52 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_35_52 choices (phase inputs) (C.final_state result)
  <->scope lane_24 choices inputs result).
Proof. exact (equivalent lane_24 choices inputs result member_24). Qed.
Theorem exact51 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_36_51 choices (phase inputs) (C.final_state result)
  <->scope lane_25 choices inputs result).
Proof. exact (equivalent lane_25 choices inputs result member_25). Qed.
Theorem exact50 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_37_50 choices (phase inputs) (C.final_state result)
  <->scope lane_26 choices inputs result).
Proof. exact (equivalent lane_26 choices inputs result member_26). Qed.
Theorem exact49 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_38_49 choices (phase inputs) (C.final_state result)
  <->scope lane_27 choices inputs result).
Proof. exact (equivalent lane_27 choices inputs result member_27). Qed.
Theorem exact48 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_39_48 choices (phase inputs) (C.final_state result)
  <->scope lane_28 choices inputs result).
Proof. exact (equivalent lane_28 choices inputs result member_28). Qed.
Theorem exact47 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_40_47 choices (phase inputs) (C.final_state result)
  <->scope lane_29 choices inputs result).
Proof. exact (equivalent lane_29 choices inputs result member_29). Qed.
Theorem exact46 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_41_46 choices (phase inputs) (C.final_state result)
  <->scope lane_30 choices inputs result).
Proof. exact (equivalent lane_30 choices inputs result member_30). Qed.
Theorem exact45 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_42_45 choices (phase inputs) (C.final_state result)
  <->scope lane_31 choices inputs result).
Proof. exact (equivalent lane_31 choices inputs result member_31). Qed.
End RFJointEffects.
Definition effects_audit:=(
 @RFJointEffects.coverage,
 @RFJointEffects.certified,
 @RFJointEffects.found,
 @RFJointEffects.hit,
 @RFJointEffects.previous,
 @RFJointEffects.present,
 @RFJointEffects.performance_at,
 @RFJointEffects.filled,
 @RFJointEffects.latest_issue,
 @RFJointEffects.equivalent,
 @RFJointEffects.exact75,
 @RFJointEffects.exact74,
 @RFJointEffects.exact73,
 @RFJointEffects.exact72,
 @RFJointEffects.exact71,
 @RFJointEffects.exact70,
 @RFJointEffects.exact69,
 @RFJointEffects.exact68,
 @RFJointEffects.exact67,
 @RFJointEffects.exact66,
 @RFJointEffects.exact65,
 @RFJointEffects.exact64,
 @RFJointEffects.exact63,
 @RFJointEffects.exact62,
 @RFJointEffects.exact61,
 @RFJointEffects.exact60,
 @RFJointEffects.exact59,
 @RFJointEffects.exact58,
 @RFJointEffects.exact57,
 @RFJointEffects.exact56,
 @RFJointEffects.exact55,
 @RFJointEffects.exact54,
 @RFJointEffects.exact53,
 @RFJointEffects.exact52,
 @RFJointEffects.exact51,
 @RFJointEffects.exact50,
 @RFJointEffects.exact49,
 @RFJointEffects.exact48,
 @RFJointEffects.exact47,
 @RFJointEffects.exact46,
 @RFJointEffects.exact45).
Print Assumptions effects_audit.
