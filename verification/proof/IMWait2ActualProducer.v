From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFWait2ProducerGuardInverse IBFEffectiveSixActualCarry IBFCarryPCInputValid IBFExtraTwoInverseStep IMExtraSixRequestFirstCF.
Module IMWait2ActualProducer.
Module G:=IBFWait2ProducerGuardInverse.IBFWait2ProducerGuardInverse.
Module Common:=IBFExtraTwoInverseStep.IBFExtraTwoInverseStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Fit:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Theorem actual_producer choices initial whole producer first records:
 S.execution choices initial whole producer records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 Cancel.cancel(A.lane_store(P.actual choices producer))=false ->
 O.overwrite(A.lane_store(P.actual choices producer))=true ->
 Store.acc 51294%num(A.lane_store(P.actual choices first))=from_nat 2 2 ->
 exists extra,
 Store.acc 51294%num(A.lane_store(P.actual choices producer))=from_nat 2(if extra then 1 else 0) /\
 Store.acc 51406%num(A.lane_store(P.actual choices producer))=from_nat 3 6 /\
 Store.acc 51324%num(A.lane_store(P.actual choices producer))=[::false] /\
 Store.acc 46570%num(A.lane_store(P.actual choices producer))=[::true] /\
 Store.acc 46488%num(A.lane_store(P.actual choices producer))=[::false] /\
 is_zero(Store.acc 46571%num(A.lane_store(P.actual choices producer)))=true /\
 nth false(Store.acc 46500%num(A.lane_store(P.actual choices producer)))2=false.
Proof.
 move=>Run Link Clear Write Waiting.
 have Active:=IBFCarryPCInputValid.IBFCarryPCInputValid.overwrite_requires_input(P.actual choices producer)Write.
 have[Input[Mask[_ Reset]]]:=IMExtraSixRequestFirstCF.IMExtraSixRequestFirstCF.hot_controls(P.actual choices producer)Active Clear.
 have SW:=Common.state_size choices initial whole producer records Run.
 have StateShape:exists s0 s1,Store.acc 51294%num(A.lane_store(P.actual choices producer))=[::s0;s1].
 { destruct(Store.acc 51294%num(A.lane_store(P.actual choices producer)))as[|s0[|s1[|s2 rest]]];cbn in SW;try discriminate SW. exists s0,s1. reflexivity. }
 destruct StateShape as[s0[s1 State]].
 have ET:=DUTIBFAlignedWords.DUTIBFAlignedWords.field_type(P.actual choices producer)51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto).
 have EW:=Common.node_size(P.actual choices producer)51406%num _(75,115)3 Logic.eq_refl Logic.eq_refl ET.
 have EffectiveShape:exists e0 e1 e2,Store.acc 51406%num(A.lane_store(P.actual choices producer))=[::e0;e1;e2].
 { destruct(Store.acc 51406%num(A.lane_store(P.actual choices producer)))as[|e0[|e1[|e2[|e3 rest]]]];cbn in EW;try discriminate EW. exists e0,e1,e2. reflexivity. }
 destruct EffectiveShape as[e0[e1[e2 Effective]]].
 have[RT _]:=M.equation(P.actual choices producer)(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 51324%num(V.view_types(P.actual choices producer))=Fuint 1)in RT.
 have RW:=Common.node_size(P.actual choices producer)51324%num _(76,7)1 Logic.eq_refl Logic.eq_refl RT.
 have[r RVC]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have Branch:=A.lane_reference_connection(P.actual choices producer)46500%num 46499%num 4 ltac:(eapply B.connection_pending;cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(A.lane_store(P.actual choices producer)))=4 by rewrite Branch Fit.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _ BW.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types(P.actual choices producer))(A.lane_store(P.actual choices producer))(G.frontier s0 s1 e0 e1 e2 r b0 b1 b2 b3).
 { unfold G.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type(P.actual choices producer))State).
   constructor;first exact(conj ET Effective). constructor;first exact(conj RT RVC).
   constructor;first exact(conj(B.field_type(P.actual choices producer)46500%num(Fuint 4)ltac:(cbn[B.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(B.field_type(P.actual choices producer)46570%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(B.field_type(P.actual choices producer)46488%num(Fuint 1)ltac:(cbn[B.typed_fields List.In];tauto))Mask). constructor. }
 have Allowed:=G.actual_allowed(P.actual choices producer)s0 s1 e0 e1 e2 r b0 b1 b2 b3 Front Write.
 have/andP[/andP[Low Offset]Ordinary]:=Allowed.
 have S1:s1=false by destruct s1;first discriminate Low.
 have R:r=false by destruct r;first discriminate Ordinary.
 subst s1 r. move/eqP:Offset=>Offset.
 have State0:Store.acc 51294%num(A.lane_store(P.actual choices producer))=from_nat 2(if s0 then 1 else 0) by rewrite State;destruct s0.
 have Offset0:Store.acc 51406%num(A.lane_store(P.actual choices producer))=from_nat 3 6 by rewrite Effective Offset.
 have[_[_ Next]]:=IBFEffectiveSixActualCarry.IBFEffectiveSixActualCarry.actual_step choices initial whole producer first s0 Link State0 Offset0 RVC Input Mask Reset.
 have Bit2:nth false(Store.acc 46500%num(A.lane_store(P.actual choices producer)))2=false.
 { rewrite Waiting in Next. case Bit:(nth false(Store.acc 46500%num(A.lane_store(P.actual choices producer)))2)in Next|-*;last reflexivity. discriminate Next. }
 exists s0. exact(conj State0(conj Offset0(conj RVC(conj Input(conj Mask(conj Reset Bit2)))))).
Qed.
Print Assumptions actual_producer.
End IMWait2ActualProducer.
