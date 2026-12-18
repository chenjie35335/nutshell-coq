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
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureOne RFPortJointWBNonzero
 RFPortJointTicket RFPortJointDestination RFPortJointDestinationISA CheckerSnapshot.
From NutFixed Require Import RFPortJointWBLength RFPortJointWBSkip RFPortJointWBEncoding RFPortJointSignatureBits
 RFPortJointSignatureMask RFPortJointSignatureExtras RFPortJointWBWidth RFPortJointWBShort ForwardNodes.
Module RFJointWBCatalog.
Import RFJointTicket RFJointDestinationISA RFJointSignatureOne RFJointSignature.
Definition code f:=match f with
 | Full=>2 | PrimeLow=>7 | PrimeHigh=>6 | Link=>8 | Stack=>9 | NoneWritten=>0 end.
Definition active_code f:=match f with NoneWritten=>false|_=>true end.
Lemma allowed f : active_code f -> RFJointWBEncoding.selector f (code f).
Proof. destruct f;unfold active_code,RFJointWBEncoding.selector,code;intuition congruence. Qed.
Definition entry k :=
 (gate k==56254%num) || (RFJointWBLength.suffix k==[::true;true]) ||
 all (fun r=> if row_data r==sink k then
     active_code (shape r) && (RFJointWBSkip.answer k==Some (from_nat 4 (code (shape r)))) else true) writes.
Lemma catalog:all entry columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes columns.
Theorem decoded {choices phase states st te} (snap:S.snapshot choices phase states st te)
 {other ph prev pk ty} (packet:S.snapshot other ph prev pk ty):
 let s:=C.current_values st in let p:=C.current_values pk in
 rd s (RFJointDestinationISA.format s)<>0 ->
 Store.acc 19145%num s=low 32 (Store.acc 83858%num p) ->
 RFJointWBEncoding.decoded (RFJointDestinationISA.format s) p.
Proof.
 move=> s p NZ Eq.
 case Size:(extract 1 0 (Store.acc 19145%num s)==[::true;true]).
 - have Word:=eqP Size.
   have F:=RFJointWBLength.full_word snap NZ Word.
   rewrite Eq (RFJointWBEncoding.field _ 1 0 Logic.eq_refl) in Word.
   have Len:Store.acc 85479%num p=[::false]:=RFJointWBWidth.normal_word packet true Word.
   by rewrite /RFJointWBEncoding.decoded /ForwardNodes.CSRRead.enabled Len.
 unfold RFJointDestinationISA.format,writer in NZ |- *.
 case E:(List.find (RFJointDestination.active s) writes)=>[r|] in NZ |- *;last by exfalso;apply NZ.
 have [R Hit]:=@List.find_some _ _ _ _ E.
 have [k [K [Id G]]]:=RFJointSignatureOne.cause r R Hit.
 have Test:=N.all_list_member _ _ _ _ catalog K.
 have /andP [Fix _]:=N.all_list_member _ _ _ _ RFJointWBLength.check K.
 have Pat:=RFJointSignatureMask.from_gate snap k K G.
 have Low:=RFJointSignatureBits.field k 1 0 (RFJointWBLength.suffix k) _ Logic.eq_refl Fix Pat.
 have Ex:=RFJointWBSkip.skip snap _ G.
 unfold entry in Test. rewrite -Low Size orbF in Test.
 move/orP:Test=>[/eqP Dead|Rows].
 - rewrite Dead (RFJointSignatureExtras.disabled snap) in G. discriminate.
 have Cell:=N.all_list_member _ _ _ _ Rows R.
 rewrite Id eqxx in Cell. have /andP [Use /eqP Calc]:=Cell.
 rewrite Eq in Pat Ex.
 have Kind:=RFJointWBSkip.selected packet k _ K Pat Ex Calc.
 unfold RFJointWBEncoding.decoded.
 case Len:(ForwardNodes.CSRRead.enabled p 85479%num).
 - exists (code (shape r)). exact (conj (allowed _ Use) Kind).
 - have Small:extract 1 0 (Store.acc 83858%num p)<>[::true;true].
   { rewrite Eq (RFJointWBEncoding.field _ 1 0 Logic.eq_refl) in Size. by move=> B;rewrite B eqxx in Size. }
   exfalso. apply Small. exact (RFJointWBShort.compressed packet true Len).
Qed.
Print Assumptions decoded.
End RFJointWBCatalog.
