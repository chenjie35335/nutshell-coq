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
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortJointReadMask RFPortJointReadTree
 RFPortJointReady RFPortJointReadyCone FixedCSRCommon.
From NutFixed Require Import MemoryCertificate MemoryObservation MemoryLane RFPortLoadHistoryOffset RFPortJointReadValid.
Module RFJointReadFault.
Import MemoryLane.MemoryLane.
Definition rows:=MemoryCertificate.MemoryCertificate.loads.
Definition port op:=nth (Lane 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num) rows (RFLoadOffset.idx op).
Lemma layout: rows=map port RFJointReadRows.lanes.
Proof. reflexivity. Qed.
Lemma decode op:decoded (port op)=RFJointReadRows.gate op.
Proof. by destruct op. Qed.
Lemma unique a b:RFJointReadRows.gate a=RFJointReadRows.gate b -> a=b.
Proof. destruct a,b;first [discriminate|reflexivity]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes.
Theorem safe {choices phase states state te} (snap:S.snapshot choices phase states state te) e op :
 let s:=C.current_values state in
 selected e s=Some (ReferenceLoads.output op) -> ~fault s (port op).
Proof.
 move=> s Sel Fault.
 have [_ [On _]]:=RFJointReadSource.source e s op Sel.
 have Mask:=RFJointReadMask.from_gate snap op On.
 have No:blocked s rows.
 { move=> r. rewrite layout. move=> M. apply List.in_map_iff in M. destruct M as [k [Eq _]]. subst r.
   rewrite decode. move=> G.
   have Hit:=RFJointReadMask.from_gate snap k (negbTE G).
   have Same:=unique op k (RFJointReadMask.disjoint op k _ Mask Hit).
   rewrite -Same. exact Fault. }
 have Off:=MemoryObservation.MemoryObservation.read_invalid snap No.
 have Active:=RFJointReadValid.request snap e op Sel.
 rewrite Active in Off. discriminate.
Qed.
Print Assumptions safe.
End RFJointReadFault.
