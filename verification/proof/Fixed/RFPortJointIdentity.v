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
From NutFixed Require Import RFPortCSRDUT RFPortCSRBinding RFPortCSRVisible.
From NutFixed Require Import CSRZero CSRIdHistory RFPortJointIds RFPortJointCSRDUT
 RFPortJointCSR RFPortJointCSRPrefix RFPortJointCSRRead FixedCSRReadPorts FixedCSRBank
 FixedCSRRaw FixedCSRReadResult FixedCSRImplemented FixedCSRXLen FixedCSRPrefixWires.
Module RFJointIdentity.
Inductive ident := Vendor | Architecture | Implementation | Hart.
Definition address i := from_nat 12 (match i with Vendor=>3857 | Architecture=>3858 | Implementation=>3859 | Hart=>3860 end).
Definition width i := match i with Vendor=>32|_=>64 end.
Definition field i := match i with Vendor=>21532%num|Architecture=>21530%num|Implementation=>21527%num|Hart=>21524%num end.
Definition reg i := match i with Vendor=>11533%num|Architecture=>11531%num|Implementation=>11529%num|Hart=>11527%num end.
Definition dut i := match i with Vendor=>76607%num|Architecture=>76605%num|Implementation=>76603%num|Hart=>76601%num end.
Definition path i := match i with Vendor=>[::55133;91061]|Architecture=>[::55131;91062]|
 Implementation=>[::55129;91063]|Hart=>[::55127;91064] end.
Lemma routes i : chain S.table S.base regs (width i) (field i) (reg i) (path i).
Proof. case:i;vm_compute;reflexivity. Qed.
Lemma epc i:(FixedCSRPrefixWires.FixedCSRPrefixWires.code==address i)=false.
Proof. destruct i;vm_compute;reflexivity. Qed.
Lemma reference i:FixedCSRBank.FixedCSRBank.lookup (address i)
 (FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW) =
 Some (FixedCSRBank.FixedCSRBank.Wire (field i)).
Proof. destruct i;vm_compute;reflexivity. Qed.
Lemma included k : FixedCSRReadResult.FixedCSRReadResult.implemented (address k).
Proof.
 unfold FixedCSRReadResult.FixedCSRReadResult.implemented.
 have Hit: (address k \in map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW))
  by destruct k;vm_compute;reflexivity.
 move:Hit. generalize (map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW)).
 elim=> [|v vs IH] //=. rewrite inE. move/orP=> [/eqP ->|Q]; [by left|right; exact (IH Q)].
Qed.
Lemma root i : option_map (fun r=>(CSRDUT.raw r, CSRDUT.pw r-CSRDUT.rw r))
 (CSRDUT.lookup (address i) CSRBinding.entries)=Some (dut i,0).
Proof. case:i;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs CSRBinding.entries.
Definition zero := CSRIdHistory.CSRIdHistory.ids.
Lemma dut_register d i : zero d -> Store.acc (dut i) d=zeros 64.
Proof. move=> [[A _] [[B _] [[D _] [V _]]]]. case:i;assumption. Qed.
Lemma ref_register s i : zero s -> Store.acc (reg i) s=zeros (width i).
Proof. move=> [[_ [_ A]] [[_ [_ B]] [[_ [_ D]] [_ [_ V]]]]]. case:i;assumption. Qed.
Lemma dut_zero d i : zero d -> CSRVisible.old (RFJointCSRDUT.dut_source (address i) d)=zeros 64.
Proof.
 move=> H. have Cert:=root i.
 unfold RFJointCSRDUT.dut_source.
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
Theorem source choices start xs states u w x older i :
 RFJointIds.before start ->
 logged choices start xs states (u::w::x::older) ->
 Store.acc 19671%num u=address i ->
 Store.acc 78898%num x=Store.acc 19671%num u ->
 FixedCSRXLen.FixedCSRXLen.rv64 u ->
 RFJointCSR.sources u x.
Proof.
 move=> Init Log Adr Aligned Mode.
 split;first exact (Logic.eq_sym Aligned). split;first exact Mode.
 split;first by rewrite Adr; exact (included i).
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::u;w] (x::older) Logic.eq_refl.
 have [p [pre [j [v [Past [Eq Snap]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [pre2 [j2 [d [Past2 [Eq2 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Earlier.
 have H:zero u by rewrite Eq;exact (RFJointIds.current v (RFJointIds.history _ _ _ _ _ Past Init)).
 have J:zero x by rewrite Eq2;exact (RFJointIds.current d (RFJointIds.history _ _ _ _ _ Past2 Init)).
 have D:=dut_zero x i J.
 have V:Store.acc (field i) u=zeros (width i).
 { rewrite Eq in H |- *. unfold lane_store in H |- *.
   rewrite (path_value (RFStorage.snapshot v) _ _ _ _ (routes i)) (ref_register _ i H).
   exact (CSRZero.CSRZero.fit_zero _ _). }
 rewrite /RFJointCSRRead.from_bank /RFJointCSRPrefix.special Adr (epc i). cbn [andb].
 refine (empty_visible _ _ 64 _ _ D).
 rewrite /FixedCSRReadResult.FixedCSRReadResult.old reference.
 change (low 64 (low 64 (Store.acc (field i) u))=zeros 64).
 by rewrite V -!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !CSRZero.CSRZero.fit_zero.
Qed.
Print Assumptions source.
End RFJointIdentity.
