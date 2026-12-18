From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUPacket CSRPortPCFetchResponse.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot CSRPortIFUCachePulse
 CSRPortIFUCacheBridge CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUTagRoute CSRPortIFUValidCell
 CSRPortIFUDirect CSRPortIFULine CSRPortPCFetchResponse CSRPortPCFetchWalk CSRPortIFUFlow.
Module CSRPortIFUTagTransport.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUPacket.CSRPortIFUPacket CSRPortPCFetchResponse.CSRPortPCFetchResponse.
Definition line x:=(CSRPortIFULine.CSRPortIFULine.line x,NBitsDef.extract 3 0 (Store.acc 87086%num x)).
Definition packet word:=(CSRPortPCFetchResponse.CSRPortPCFetchResponse.packet word,NBitsDef.extract 81 78 (user word)).
Definition payload x:=(CSRPortPCFetchWalk.CSRPortPCFetchWalk.payload x,C.fit (Fuint 4) (Store.acc 81543%num x)).
Lemma p81543:chain S.table S.base regs 4 81543%num 87054%num [::16014;9588].
Proof. vm_compute;reflexivity. Qed.
Lemma m87054:check_node dictionary lo_module_0_stmt_9536.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma capture_tag {choices phase states st te}(snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in payload s=packet (reply s).
Proof.
 move=> s. unfold s,payload,packet. apply f_equal2;first exact (capture snap).
 have [_ [A IA]]:=RFJointBits.raw snap 87054%num 81804%num 81 78 m87054.
 change (size (NBitsDef.extract 81 78 (Store.acc 81804%num (C.current_values st)))= 4) in IA.
 by rewrite (path_value snap _ _ _ _ p81543) fitted_twice A (fit_at_width _ _ IA) (sample snap).
Qed.
Lemma fields a b ix:size a= 39 ->size b= 39 ->size ix= 4 ->
 NBitsDef.extract 81 78 (cat a (cat b ix))=ix.
Proof.
 move=> A B I0. have W:size (cat a (cat b ix))= 82 by rewrite !size_cat A B I0.
 change (high 4 (low 82 (cat a (cat b ix)))=ix).
 by rewrite -W low_size catA (@high_size_cat _ _ _ I0).
Qed.
Theorem actual {choices phase previous sample states}
 (v:edge_view choices phase previous sample states):
 packet (Store.acc 192%num (lane_store v))=line (lane_store v).
Proof.
 unfold packet,line. apply f_equal2;first exact (CSRPortIFULine.CSRPortIFULine.actual v).
 unfold user. rewrite extract82 fit_uint_low (low_low _ (Logic.eq_refl true:82<=87)) (actual_packet v).
 exact (fields _ _ _ (size_extract 38 0 _) (size_extract 38 0 _) (size_extract 3 0 _)).
Qed.
Lemma shrink word:packet (C.fit (Fuint 87) word)=packet word.
Proof. by rewrite /packet CSRPortIFULine.CSRPortIFULine.shrink /user fitted_twice. Qed.
Import CSRPortIFUTags.CSRPortIFUTags CSRPortIFUFlow.CSRPortIFUFlow.
Definition active:=CSRPortIFUCachePulse.CSRPortIFUCachePulse.active.
Definition live z:=lsb (Store.acc 5709%num z).
Definition cached z:=packet (Store.acc 5565%num z).
Definition held z:=packet (Store.acc 5697%num z).
Definition cache z:=if active z then Some (cached z) else None.
Definition relay z:=if live z then Some (held z) else None.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation y:=(LoCircuit.next_registers (view_state v)).
Lemma carry_over st:LoCircuit.state_at [::] previous=Some st ->
 cache x=cache (LoCircuit.next_registers st) /\ relay x=relay (LoCircuit.next_registers st).
Proof.
 move=> Root.
 have A:=proj2 (CSRPortIFUCacheBridge.CSRPortIFUCacheBridge.link v _ Root).
 have B:=carry v Cache _ Root. have D:=carry v Relay _ Root.
 have E:=CSRPortIFUValidCell.CSRPortIFUValidCell.carry v CSRPortIFUValidCell.CSRPortIFUValidCell.Live _ Root.
 cbn [reg] in B,D. cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in E.
 by rewrite /cache /active /cached /relay /live /held A B D E;split.
Qed.
Lemma response:payload x=cached x.
Proof.
 have H:=capture_tag (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 have Q:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v.
 unfold lane_store in Q. rewrite /reply Q in H. exact H.
Qed.
Lemma placed:cached y=(if take x then (if vm x then held x else line x) else cached x).
Proof.
 have A:=CSRPortIFUTagStep.CSRPortIFUTagStep.step v Cache.
 cbn [reg CSRPortIFUTagStep.CSRPortIFUTagStep.gate CSRPortIFUTagStep.CSRPortIFUTagStep.incoming] in A.
 rewrite /cached A shrink /take.
 case:(is_zero (Store.acc 5630%num _));first reflexivity.
 rewrite (CSRPortIFUTagRoute.CSRPortIFUTagRoute.route v) shrink /vm.
 case:(is_zero (Store.acc 5851%num _));first reflexivity.
 exact (actual v).
Qed.
Lemma captured:held y=(if load x then line x else held x).
Proof.
 have A:=CSRPortIFUTagStep.CSRPortIFUTagStep.step v Relay.
 cbn [reg CSRPortIFUTagStep.CSRPortIFUTagStep.gate CSRPortIFUTagStep.CSRPortIFUTagStep.incoming] in A.
 rewrite /held A shrink /load.
 case:(is_zero (Store.acc 5860%num _));first reflexivity.
 exact (actual v).
Qed.
End Edge.
Print Assumptions placed.
Print Assumptions captured.
End CSRPortIFUTagTransport.
