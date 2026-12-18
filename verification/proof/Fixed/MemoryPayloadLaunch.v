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
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import MemoryPayloadWalkStep RFPortJointExitRun RFPortJointTokenHistory
 RFPortJointWalkLaunch RFPortJointWalkLedger RFPortJointWalkHistory RFPortJointWalkWait
 RFPortJointWalkMark RFPortJointWalkSelect RFPortObservation RFPortJointWindow
 RFPortStorage ForwardNodes CheckerSnapshot TLBAddressPath.
From NutFixed Require Import RFPortJointBus RFPortJointExitProtocol.
Module MemoryPayloadLaunch.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 MemoryPayloadWalkStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma detects {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in size (Store.acc 4298%num s)=3 ->
 is_zero (Store.acc 5017%num s)=false ->Store.acc 4298%num s=zeros 3.
Proof.
 move=> s.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (ForwardNodes.ForwardNodes.find_member _ RFJointWalkSelect.m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in E.
 cbn [LoFirrtl.type_of_fexpr] in E. rewrite (RFJointWalkSelect.t4298 snap) in E.
 unfold s. rewrite E. move: (Store.acc 4298%num (C.current_values st))=>b.
 destruct b as [|a [|b [|c [|d tail]]]];try discriminate.
 by destruct a,b,c;vm_compute;intros;try discriminate.
Qed.
Definition updating r :=TLBAddressPath.start r || TLBAddressPath.advance r.
Lemma wait r:TLBAddressPath.advance r ->is_zero (Store.acc 5059%num r)=false.
Proof.
 move=> /andP[/andP[/andP[/andP[/andP[_ H] _] _] _] _]. exact (negbTE H).
Qed.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation Active:=(RFJointExitProtocol.contract choices inputs initial Init Along).
Theorem actual xs rest before i prev (v:edge_view choices (F.Cycle (size xs)) before i prev):
 samples inputs=xs++i::rest -> ProtocolRun.execute choices initial xs before ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before i false=Some prev ->
 updating (lane_store v) -> visible (lane_store v).
Proof.
 move=> Full Exec Eval Pulse.
 have Snap:=RFStorage.snapshot v.
 have Width:=RFJointWalkWait.width choices _ initial xs _ _ _ _ v Init Exec.
 have Clean:=RFJointWalkMark.clean choices inputs initial Init Along Active.
 move/orP:Pulse=>[/andP[/andP[Start _] Fire]|Advance].
 - have Idle:=detects Snap Width (negbTE Start).
   have M:=Clean xs rest _ _ _ v Full Exec Eval (conj Idle (negbTE Fire)).
   have [old [Root Prev]]:=RFJointTokenHistory.history choices _ initial Init xs before Exec.
   have [a [b [X _]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
   have [Yes _]:=RFJointWalkLaunch.launched Snap _ X (negbTE Fire).
   exact (conj (Logic.eq_trans X (f_equal (fun w:bool=>[::w]) Yes)) M).
 have Two:=RFJointWalkSelect.detects5059 Snap Width (wait _ Advance).
 have [T [M _]]:=RFJointWalkHistory.history choices inputs initial Init Along Clean xs (i::rest)
    _ _ _ _ v Full Exec (or_intror Two).
 exact (conj T M).
Qed.
Theorem history xs final stores:
 RFObservation.logged choices initial xs final stores ->
 forall rest,samples inputs=xs++rest -> forall r,List.In r stores -> updating r -> visible r.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root].
 - move=> rest Split r In. contradiction.
 move=> rest Split r In Pulse.
 have Full:samples inputs=p++sample::rest by rewrite Split -cats1 -catA.
 case:In=> [Eq|In];last exact (IH _ Full _ In Pulse).
 subst r.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same.
 subst st.
 exact (actual _ _ _ _ _ v Full (RFJointBus.execution _ _ _ _ _ Log) Eval Pulse).
Qed.
End Actual.
Print Assumptions history.
End MemoryPayloadLaunch.
