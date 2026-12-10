From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFActualCarryPCEven IBFExtraOddNoValid IMCFCaptureControlFacts IBFIdleOddPacketStall IBFExtraWaitingPCSources IBFCarryPCWaitingEmission IBFExtraTwoInverseStep.
Module IMCFCapturePCEven.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module E:=IBFActualCarryPCEven.IBFActualCarryPCEven.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma low_lsb n word:n<>0 ->lsb(low n word)=lsb word.
Proof. destruct n;first contradiction. move=>_. by destruct word. Qed.
Theorem actual_capture_even choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 F.capturing(A.lane_store(P.actual choices current)) ->
 lsb(Store.acc 51299%num(A.lane_store(P.actual choices current)))=false.
Proof.
 move=>Run Domain Capture.
 have[Valid[_[Ordinary[_[Mask _]]]]]:=F.actual_capture choices initial whole current records Run Domain Capture.
 have Output:=A.lane_reference_connection(P.actual choices current)46226%num 51301%num 1
 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)
 ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have Saved:=E.actual_saved_even choices initial whole current records Run.
 have Width:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.state_size choices initial whole current records Run.
 have StateShape:exists s0 s1,Store.acc 51294%num(A.lane_store(P.actual choices current))=[::s0;s1].
 { destruct(Store.acc 51294%num(A.lane_store(P.actual choices current)))as[|s0[|s1[|s2 rest]]];cbn in Width;try discriminate Width. exists s0,s1. reflexivity. }
 destruct StateShape as[s0[s1 State]]. destruct s0,s1.
 - rewrite(IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.waiting3_first_pc(P.actual choices current)State Mask)E.lsb_fit39. exact Saved.
 - case Odd:(lsb(Store.acc 51299%num(A.lane_store(P.actual choices current))));last reflexivity.
   have PC:=IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.extra_pc(P.actual choices current)State Mask.
   have Effective:=IBFExtraEffectiveOffset.IBFExtraEffectiveOffset.raw_source(P.actual choices current)State.
   have EffectiveOdd:lsb(Store.acc 51406%num(A.lane_store(P.actual choices current)))=true.
   { rewrite PC in Odd. rewrite Effective Fit.fit_uint_low.
     rewrite IBFIdleRetainedNoForcePCStep.IBFIdleRetainedNoForcePCStep.low_three in Odd.
     change(lsb(low 3(Store.acc 51292%num(A.lane_store(P.actual choices current))))=true).
     destruct(Store.acc 51292%num(A.lane_store(P.actual choices current)))as[|x xs];exact Odd. }
   have Invalid:=IBFExtraOddNoValid.IBFExtraOddNoValid.actual_extra_odd_no_valid(P.actual choices current)State EffectiveOdd Mask.
   rewrite Invalid Valid in Output. discriminate Output.
 - rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.waiting2_pc(P.actual choices current)State Mask)E.lsb_fit39. exact Saved.
 - case Odd:(lsb(Store.acc 51299%num(A.lane_store(P.actual choices current))));last reflexivity.
   have PC:=IBFHalfwordPCContract.IBFHalfwordPCContract.normal_first_pc(P.actual choices current)State Mask.
   have RawOdd:lsb(Store.acc 46566%num(A.lane_store(P.actual choices current)))=true.
   { rewrite PC (low_lsb 39 _ ltac:(discriminate))in Odd. exact Odd. }
   have EffectiveOdd:=IBFIdleOddPacketStall.IBFIdleOddPacketStall.raw_odd(P.actual choices current)State RawOdd.
   have Invalid:=IBFIdleOddNoValid.IBFIdleOddNoValid.actual_idle_odd_no_valid(P.actual choices current)State EffectiveOdd Mask.
   rewrite Invalid Valid in Output. discriminate Output.
Qed.
Theorem actual_capture_low_even choices initial whole current records:
 S.execution choices initial whole current records ->D.domain choices initial whole ->
 F.capturing(A.lane_store(P.actual choices current)) ->
 lsb(low 39(Store.acc 51299%num(A.lane_store(P.actual choices current))))=false.
Proof. move=>Run Domain Capture. rewrite(low_lsb 39 _ ltac:(discriminate)). exact(actual_capture_even choices initial whole current records Run Domain Capture). Qed.
Print Assumptions actual_capture_even.
Print Assumptions actual_capture_low_even.
End IMCFCapturePCEven.
