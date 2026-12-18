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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUIntrReverse CSRPortIFUIntrTypes CSRPortAccessOrigin CSRPortEventIRQSlices CSRPortDecoderFault CSRPortEventQueueRead CSRPortEventPacket DUTAdd64Cone.
Module CSRPortIFUIntrFlags.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m76694:check_node dictionary lo_module_0_stmt_20723.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Import CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket CSRPortDecoderFault.CSRPortDecoderFault.
Theorem silent p : is_zero (Store.acc (fflag p) x)=true ->
 Store.acc 76694%num x=zeros 12 /\ value Flag26 (Some (x,p))=false /\ value Flag15 (Some (x,p))=false.
Proof.
 move=> Off.
 have [I [P A]]:=CSRPortIFUIntrReverse.CSRPortIFUIntrReverse.clear_flags snap p Off.
 have [Ty [word [_ Raw]]]:=S.nodes snap _ _ (find_member _ m76694).
 have W:=CSRPortIFUIntrTypes.CSRPortIFUIntrTypes.widths snap 76694%num 12 ltac:(vm_compute;reflexivity).
 have Len:size (Store.acc 76694%num x)= 12 by rewrite Raw -Ty W fit_uint_low size_low.
 rewrite (path_value snap _ _ _ _ (CSRPortEventIRQSlices.CSRPortEventIRQSlices.route p)) (dut_fit_at_width _ _ Len) in I.
 split;first exact I.
 have [L _]:=CSRPortAccessOrigin.CSRPortAccessOrigin.routes p.
 rewrite (path_value snap _ _ _ _ L) in A.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (CSRPortAccessOrigin.CSRPortAccessOrigin.blocked p) x))=false /\
   ~~is_zero (C.fit (Fuint 1) (Store.acc (page p) x))=false).
 by rewrite A P.
Qed.
End Edge.
Print Assumptions silent.
End CSRPortIFUIntrFlags.
