From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import EventPortCommit CSRPortEventPacket CSRPortEventQueuePaths CSRPortAccessOrigin CSRPortDecoderFault.
Module CSRPortEventClear.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket
 CSRPortDecoderFault.CSRPortDecoderFault CSRPortAccessOrigin.CSRPortAccessOrigin.
Definition pass (d:option (Store.t*bool)):=match d with
 | Some (pkt,_)=> C.fit (Fuint 12) (Store.acc 76694%num pkt)=zeros 12 /\
    value Flag26 d=false /\ value Flag15 d=false
 | None=>True end.
Lemma pages p:chain S.table S.base regs 1 (page p)
 (if p then 81680%num else 81640%num) (if p then [::13456] else [::13501]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma off word:~~is_zero (C.fit (Fuint 1) word)=false -> C.fit (Fuint 1) word=[::false].
Proof.
 move=> A. apply EventPortCommit.EventPortCommit.bit_false.
 - by rewrite fit_uint_low size_low.
 by move:A;case:(is_zero _).
Qed.
Theorem clear {choices phase states st te} (snap:S.snapshot choices phase states st te) p:
 let s:=C.current_values st in pass (Some (s,p)) -> CSRPortDecoderFault.CSRPortDecoderFault.clear p s.
Proof.
 move=> s [I [A P]]. have [Link [_ [IRQ _]]]:=routes p.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (blocked p) s))=false) in A.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (page p) s))=false) in P.
 split;first by rewrite /s (path_value snap _ _ _ _ IRQ).
 split;last by rewrite /s (path_value snap _ _ _ _ Link) (off _ A).
 have K:=off _ P. unfold s in K |- *.
 by rewrite (path_value snap _ _ _ _ (pages p)) fitted_twice in K;rewrite (path_value snap _ _ _ _ (pages p)).
Qed.
Print Assumptions clear.
End CSRPortEventClear.
