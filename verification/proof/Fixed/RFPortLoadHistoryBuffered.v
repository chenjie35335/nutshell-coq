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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import RFPortLoadHistoryRAM RFPortLoadHistoryLatch RFPortLoadHistoryReport.
Module RFLoadBuffered.
Module Q := RFLoadRAM.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.base S.table R.eval_module.
Lemma peel choices initial xs states s stores :
 logged choices initial xs states (s::stores) ->
 exists prefix previous sample (view:edge_view choices (F.Cycle (size prefix)) previous sample states),
 logged choices initial prefix previous stores /\ s = lane_store view /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false = Some states.
Proof.
 move=> Log. remember (s::stores) as ss eqn:Eq in Log.
 destruct Log as [|prefix previous prior sample states st Log Eval Root]; first discriminate.
 have [v _] := successful_edge_view _ _ _ _ _ Eval.
 injection Eq as Curr Past. subst prior. subst s.
 exists prefix,previous,sample,v. split; first exact Log.
 rewrite (view_root v) in Root. have E := Some_inj Root. subst st.
 split; first reflexivity. exact Eval.
Qed.
Definition captured d := Store.acc 11052%num d = [::true] /\ RFLoadReport.reported d.
Definition holds (xs:seq Store.t) := List.Forall (fun s=>Store.acc 11052%num s=[::false]) xs.
Lemma resident choices initial packet older newer :
 captured packet -> holds newer -> forall xs states,
 logged choices initial xs states (newer++packet::older) ->
 Q.cell (Q.P.previous_ram states)=C.fit (Fuint 64) (Store.acc 1064%num packet).
Proof.
 move=> [Gate Report] Held.
 induction Held as [|d rest Quiet Held IH]; move=> xs states Log.
 - have [p [old [i [v [_ [Eq Run]]]]]]:=peel _ _ _ _ _ _ Log. subst packet.
   unfold Q.P.previous_ram. rewrite (view_root v).
   rewrite (Q.update v Run true Gate).
   have Data:=RFLoadReport.report (RFStorage.snapshot v) Report.
   unfold lane_store. by rewrite Data P.fit_idempotent.
 - have [p [old [i [v [Past [Eq Run]]]]]]:=peel _ _ _ _ _ _ Log. subst d.
   unfold Q.P.previous_ram. rewrite (view_root v) (Q.update v Run false Quiet).
   exact (IH p old Past).
Qed.
Definition nonempty s := is_zero (Store.acc 11046%num s)=true.
Lemma word choices initial xs states s packet older newer :
 logged choices initial xs states (s::newer++packet::older) ->
 nonempty s -> captured packet -> holds newer ->
 Store.acc 53066%num s=C.fit (Fuint 64) (Store.acc 1064%num packet).
Proof.
 move=> Log Used Written Kept.
 have [p [old [i [v [Past [Eq Run]]]]]]:=peel _ _ _ _ _ _ Log. subst s.
 have H:=resident choices initial packet older newer Written Kept p old Past.
 unfold nonempty,lane_store in Used.
 have Data:=Q.old_value v Run. unfold lane_store in Data.
 unfold lane_store. by rewrite (RFLoadReport.reference (RFStorage.snapshot v)) Used Data H P.fit_idempotent.
Qed.
Print Assumptions word.
End RFLoadBuffered.
