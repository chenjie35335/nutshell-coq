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
From NutFixed Require Import PCPortQueue PCPortRegisters PCPortCursor PCPortReference PCPortHistory RFPortLink.
From NutFixed Require Import RFPortJointPC RFPortJointPCIssue RFPortJointBus RFPortStorage RFPortCSRHistory.
Module RFJointPCSource.
Module H:=PCPortHistory.PCPortHistory.
Module Q:=PCPortQueue.PCPortQueue.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module I:=RFJointPCIssue.
Module P:=RFJointPC.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition tracked w past older:=
 exists pc f t j gap issue tail, older=gap++issue::tail /\
 RFCSRIssue.issued older=Some issue /\ I.controls issue /\
 H.canonical pc /\ P.cursor (w::past)=Some pc /\ t<j /\ j<size tail /\ size tail<size older /\
 P.seen f t j (size tail) (size older) pc (issue::tail).
Lemma fetch choices start xs final issue tail pc f t j m :
 logged choices start xs final (issue::tail) -> I.controls issue ->
 H.canonical pc -> t<j -> j<size tail -> size tail<m ->
 P.seen f t j (size tail) m pc (issue::tail) ->
 Store.acc 8926%num issue=pc.
Proof.
 move=> Log Control Canon TJ JI IM Seen.
 have Hist:=P.observe f t j (size tail) m pc TJ JI IM _ _ _ _ _ Log Seen.
 rewrite (P.length _ _ _ _ _ Log) in Hist.
 have [prior [input [v [[_ [_ [_ [_ [Pulse _]]]]] [_ [Slot _]]]]]]:=Hist.
 have [Pos _]:=Pulse Logic.eq_refl.
 have [pre [prev [sample [u [_ [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Root:=view_root u. rewrite (view_root v) in Root. have E:=Some_inj Root.
 have Z:issue=lane_store v by rewrite Eq /lane_store E.
 rewrite Z in Control |- *.
 have Snap:=RFStorage.snapshot v.
 have Source:=I.source Snap Control.
 have Grant:=Q.issue Snap _ Pos.
 have Head:=path_value Snap _ _ _ _ Q.front.
 have Current:=path_value Snap _ _ _ _ I.path.
 have Val:=Slot JI (leqnn (size tail)).
 unfold lane_store in Val. rewrite Val T.fit_idempotent in Grant.
 rewrite Source Current -Head Grant. exact (H.signed _ Canon).
Qed.
Theorem left choices start xs final u w newer x older:
 logged choices start xs final (u::w::newer++x::older) ->
 tracked w (newer++x::older) older ->
 Store.acc 76117%num x=low 64 (Store.acc 11602%num u).
Proof.
 move=> Log [pc [f [t [j [gap [issue [tail [Eq [Pulse [Control [Canon [Cur [TJ [JI [IM Seen]]]]]]]]]]]]]]].
 have Ref:=P.reference _ _ _ _ _ _ _ Log Cur.
 have [a [b [c [d [_ [_ [r [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Alias:=path_value Snap _ _ _ _ P.ref_path.
 have Arch:=path_value Snap _ _ _ _ PCPortReference.PCPortReference.arch_chain.
 rewrite U in Alias,Arch.
 have PC:Store.acc 11602%num u=pc.
 { by rewrite Arch -Alias Ref (T.fit_at_width _ _ (proj1 Canon)). }
 subst older.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::gap++issue::tail) Logic.eq_refl.
 have [prior [before [sample [v [Older [EqX [st [env [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Fwd:=RFCSRIssue.history choices start _ _ Pulse _ _ _ _ _ v Older RFCSRIssue.G.Left.
 change (Store.acc 8356%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8926%num issue)) in Fwd.
 rewrite -EqX in Fwd.
 have Cut:=RFJointBus.value VX false false. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in Cut.
 have [pi [si AtI]]:=RFProduct.suffix _ _ _ _ _ Older gap (issue::tail) Logic.eq_refl.
 have Src:=fetch _ _ _ _ _ _ _ _ _ _ _ AtI Control Canon TJ JI IM Seen.
 by rewrite Cut Fwd Src PC T.fit_uint_low (low_low _ (leqnn 64)).
Qed.
Print Assumptions left.
End RFJointPCSource.
