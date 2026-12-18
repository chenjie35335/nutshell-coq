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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA
 CSRPortThreeView EventPortSignals CSRPortQueueRead CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBSource RFPortJointSignatureOne RFPortJointWBNonzero RFPortJointDestination.
Module RFJointZeroSource.
Import RFJointWBSource RFJointSignatureOne.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module writes.
Theorem matching choices initial xs states u w x past issue f pkt n src:
 logged choices initial xs states (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 writer u<>None -> Store.acc 19145%num u<>from_nat 32 19 ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 Store.acc 19145%num u=low 32 (Store.acc 83858%num pkt).
Proof.
 move=> Log Live Dest NotNop [Sel [Push [Pos _]]].
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u w x.
 
 have [Commit _]:=W.committed v wv uv Live NotNop.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices initial _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old. subst pkt.
 have Inst:=RFLoadDispatch.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Old CSRPortQueueRead.CSRPortQueueRead.Instruction.
 rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap true) in Inst.
 change (Store.acc 8978%num issue=C.fit (Fuint 64) (Store.acc 83858%num (C.current_values st))) in Inst.
 have [EX _]:=IssuePorts.ports _ _ _ _ _ _ _ _ _ v Old Sel.
 by rewrite Commit EX /IssuePorts.inst Inst T.fit_idempotent shrink.
Qed.
Theorem origin choices init initial xs states u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 logged choices initial xs states (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 writer u<>None -> Store.acc 19145%num u<>from_nat 32 19 ->
 exists issue f pkt n src, RFJointPCOrigin.packet past issue f pkt n src /\
 Store.acc 19145%num u=low 32 (Store.acc 83858%num pkt).
Proof.
 move=> Init Log Live Dest NotNop.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u w x.
 have NZ:Store.acc 19145%num (lane_store uv)<>zeros 32.
 { unfold writer in Dest. case E:(List.find (RFJointDestination.active (lane_store uv)) writes)=>[rw|] in Dest;last by exfalso;apply Dest.
   have [R Hit]:=@List.find_some _ _ _ _ E.
   have [col [K [Id G]]]:=RFJointSignatureOne.cause rw R Hit.
   exact (proj1 (RFJointWBNonzero.live (RFStorage.snapshot uv) col K G)). }
 have [Commit _]:=W.committed v wv uv Live NotNop.
 have Present:Store.acc 8408%num (lane_store v)<>zeros 64.
 { move=> Zero. apply NZ. rewrite Commit.
   have Ref:=path_value (RFStorage.snapshot v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
   unfold lane_store in Zero |- *. rewrite Ref Zero. reflexivity. }
 have [issue [f [pkt [n [src [Packet _]]]]]]:=RFJointPCOrigin.actual _ _ _ _ _ _ _ Init Mid Present.
 exists issue,f,pkt,n,src. split;first exact Packet.
 exact (matching _ _ _ _ _ _ _ _ _ _ _ _ _ Log Live Dest NotNop Packet).
Qed.
Print Assumptions origin.
End RFJointZeroSource.
