From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutUpdated Require Import RFPortCSR64.
From NutUpdated Require CSRIdHistory CSRZero.
Module RFCSRIdentity.
Import CSRRead CSRColumns.
Inductive ident := Vendor | Architecture | Implementation | Hart.
Definition address i := from_nat 12 (match i with Vendor=>3857 | Architecture=>3858 | Implementation=>3859 | Hart=>3860 end).
Definition width i := match i with Vendor=>32|_=>64 end.
Definition field i := match i with Vendor=>21532%num|Architecture=>21530%num|Implementation=>21527%num|Hart=>21524%num end.
Definition reg i := match i with Vendor=>11533%num|Architecture=>11531%num|Implementation=>11529%num|Hart=>11527%num end.
Definition dut i := match i with Vendor=>76595%num|Architecture=>76593%num|Implementation=>76591%num|Hart=>76589%num end.
Definition path i := match i with Vendor=>[::55115;91043]|Architecture=>[::55113;91044]|
 Implementation=>[::55111;91045]|Hart=>[::55109;91046] end.
Lemma routes i : chain S.table S.base regs (width i) (field i) (reg i) (path i).
Proof. case:i;vm_compute;reflexivity. Qed.
Lemma epc i : (address i == from_nat 12 833)=false.
Proof. case:i;vm_compute;reflexivity. Qed.
Lemma reference i k : CSRBank.lookup (address i) (old k)=Some (Wire (field i)).
Proof. case:i;case:k;vm_compute;reflexivity. Qed.
Lemma root i : option_map (fun r=>(CSRDUT.raw r, CSRDUT.pw r-CSRDUT.rw r))
 (CSRDUT.lookup (address i) CSRBinding.entries)=Some (dut i,0).
Proof. case:i;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs old CSRBinding.entries.
Definition zero := CSRIdHistory.CSRIdHistory.ids.
Lemma dut_register d i : zero d -> Store.acc (dut i) d=zeros 64.
Proof. move=> [[A _] [[B _] [[D _] [V _]]]]. case:i;assumption. Qed.
Lemma ref_register s i : zero s -> Store.acc (reg i) s=zeros (width i).
Proof. move=> [[_ [_ A]] [[_ [_ B]] [[_ [_ D]] [_ [_ V]]]]]. case:i;assumption. Qed.
Lemma dut_zero d i : zero d -> CSRVisible.old (CSRActual.dut_source (address i) d)=zeros 64.
Proof.
 move=> H. have Cert:=root i.
 unfold CSRActual.dut_source.
 case E0:(CSRDUT.lookup _ _)=>[r|] in Cert *; last discriminate.
 cbn [option_map] in Cert. injection Cert as Raw Width.
 change (CSRDUT.source d r=zeros 64). rewrite /CSRDUT.source Width Raw zext0.
 exact (dut_register _ _ H).
Qed.
Lemma empty_visible a b n m : CSRVisible.old a=zeros n -> CSRVisible.old b=zeros m ->
 CSRVisible.coherent a b.
Proof.
 move=> A B i Bound.
 have Z w:CSRVisible.bit (zeros w) i=false by rewrite /CSRVisible.bit /zeros nth_nseq;case:(i<w).
 rewrite A B !Z. by repeat split.
Qed.
Theorem coherent {choices phase states state te} (snap:S.snapshot choices phase states state te) k i d :
 let s:=C.current_values state in
 zero s -> zero d -> Store.acc 19671%num s=address i ->
 CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) d).
Proof.
 move=> s H J Eq. have D:=dut_zero d i J. rewrite Eq.
 have V:Store.acc (field i) s=zeros (width i).
 { unfold s. rewrite (path_value snap _ _ _ _ (routes i)) (ref_register _ i H).
   exact (CSRZero.CSRZero.fit_zero _ _). }
 unfold RFCSR64.old_state. rewrite Eq (epc i) andFb.
 case:(CSRHas.implemented _).
 - refine (empty_visible _ _ 64 _ _ D).
   change (CSRBank.pick s (CSRBank.lookup (address i) (old k))=zeros 64).
   rewrite (reference i k). change (low 64 (Store.acc (field i) s)=zeros 64).
   by rewrite V -T.fit_uint_low CSRZero.CSRZero.fit_zero.
 - refine (empty_visible _ _ 0 _ _ D). reflexivity.
Qed.
Print Assumptions coherent.
End RFCSRIdentity.
