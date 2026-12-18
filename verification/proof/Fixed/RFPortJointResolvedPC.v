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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
From NutFixed Require Import RFPortJointPCSource RFPortJointFormatOwner RFPortJointLiteral RFPortJointFormat
 RFPortJointI RFPortJointMixed RFPortLink RFPortJointWide.
From NutFixed Require Import RFPortJointPCStream RFPortJointPCOrigin RFPortJointPCTransport RFPortJointPCAtCommit PCPortReference.
From NutFixed Require Import CSRPortPCResolved CSRPortPCResolvedViews.
Module RFJointResolvedPC.
Import RFWriteback RFLaneEvent RFCommit RFCapture RFJointPCAtCommit.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Inductive accepts e u w past : Prop :=
 | link k x older :
   selected e u=Some (RFLink.output k) -> wrote (index e) w=true ->
   past=x::older -> owner past=Some x -> Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 (RFLink.tag k) ->
   Store.acc 80960%num x=[::RFLink.wide k] -> CSRPortPCResolved.CSRPortPCResolved.ordered (w::x::older) ->
   accepts e u w past
 | upper x older issue :
   selected e u=Some (RFUpper.output RFUpper.AUIPC) -> wrote (index e) w=true ->
   past=x::older -> owner past=Some x -> Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 64 -> CSRPortPCResolved.CSRPortPCResolved.ordered (w::x::older) ->
   RFCSRIssue.issued older=Some issue -> Store.acc 8408%num x<>zeros 64 -> Store.acc 8503%num issue=[::true] ->
   RFJointFormatOwner.source RFJointFormat.Upper u older ->
   RFJointLiteral.selected u RFJointFormat.Upper 52564%num -> accepts e u w past.
Lemma active e u a:selected e u=Some a -> is_zero (Store.acc 11610%num u)=false.
Proof. rewrite /selected. case:(is_zero _);[discriminate|reflexivity]. Qed.
Theorem verified:RFJointDynamic.realizes accepts RFIntegerEffects.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e Rq.
 destruct Rq as [k x older Sel Hit Hist Own FU Tag Width Seq|
   x older issue Sel Hit Hist Own FU Tag Seq SelI Nonzero PC Issue Read];subst past.
 - have [Arch _]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Seq.
   have [p [prev [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [p1 [prev1 [i1 [wv [AtX [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have [p2 [prev2 [i2 [xv [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
   have Live:=active _ _ _ Sel. rewrite U in Live.
   have EX:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back xv wv uv Live.
   rewrite -W -X in EX.
   do 7 left. right.
   apply (RFPaired.commit RFLink.output RFLink.tag RFLink.operands _ _ _ _ k x Sel Hit Own FU Tag).
   split;last exact Width. by rewrite Arch /CSRPortPCResolved.CSRPortPCResolved.head EX.
 - have Live:=active _ _ _ Sel.
   have [_ Compare]:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.aligned _ _ _ _ _ _ _ Log Seq.
   have [other [f [pkt [n [src [[Pulse _] [WB [_ [_ Bus]]]]]]]]]:=
      RFJointPCTransport.transport _ _ _ _ _ _ _ _ _ Init Log Live Nonzero.
   rewrite SelI in Pulse. have Same:=Some_inj Pulse. subst other.
   have [Right _]:=RFJointFormatOwner.actual _ _ _ _ _ _ _ [::] x older _ Init Log Issue.
   have Size:=RFJointFormatOwner.size_word _ _ _ Issue.
   have [pp [sp [ip [u1 [_ [_ [stp [te1 [Snap Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have Ref:=RFJointLiteral.actual Snap RFJointFormat.Upper 52564%num ltac:(by rewrite Eq1) ltac:(by rewrite Eq1).
   rewrite Eq1 in Ref. rewrite -Ref in Right.
   have EqA:=RFJointI.alias Snap. rewrite Eq1 RFJointOperands.T.fit_uint_low in EqA.
   have Alias:=path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain. rewrite Eq1 in Alias.
   do 6 left. right. apply (RFUpper.commit _ _ _ _ RFUpper.AUIPC x Sel Hit Own FU Tag). left. split.
   + rewrite /RFUpper.lhs (Bus PC) Alias -Compare WB RFJointOperands.T.fit_uint_low.
     by rewrite (low_low _ (leqnn 64)).
   + exact (Logic.eq_trans Right EqA).
Qed.
Print Assumptions verified.
End RFJointResolvedPC.
