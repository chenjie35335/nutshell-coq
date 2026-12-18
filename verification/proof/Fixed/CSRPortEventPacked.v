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
From NutFixed Require Import CSRPortEventQueuePaths CSRPortEventTrace CSRPortData.
From NutFixed Require Import CSRPortEventPacket CSRPortEventIRQSlices CSRPortVectorBits CSRPortAsyncBits EventPortVector.
Module CSRPortEventPacked.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventQueuePaths.CSRPortEventQueuePaths CSRPortData.CSRPortData
 CSRPortEventPacket.CSRPortEventPacket EventPortVector.EventPortVector.
Import CSRPortEventIRQSlices.CSRPortEventIRQSlices.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition ex x d:=Mask false (value Flag26 d)
  (active x 78525%num || value Flag25 d) (active x 78526%num)
  (active x 76025%num) false (active x 76022%num) false
  (active x 78517%num) (active x 78518%num) false (active x 78516%num)
  (value Flag15 d) (active x 78344%num) false (active x 78342%num).
Definition silent (d:option (Store.t*bool)):=match d with
 | Some (pkt,_)=> Store.acc 76694%num pkt=zeros 12 | None=>True end.
Definition flag (l:CSRPortEventIRQSlices.CSRPortEventIRQSlices.lane):=match l with
 L0=>Flag11 | L1=>Flag10 | L2=>Flag9 | L3=>Flag8 | L4=>Flag7 | L5=>Flag6 | L6=>Flag5 | L7=>Flag4 | L8=>Flag3 | L9=>Flag2 | L10=>Flag1 | L11=>Flag0 end.
Lemma static z d:fixed z=true -> value z d=false.
Proof. move=> T. destruct d as [[pkt p]|];last reflexivity. by rewrite /value /picked /data T. Qed.
Lemma position l p: target (flag l) p=sink l p.
Proof. by destruct l,p. Qed.
Lemma free l:fixed (flag l)=false.
Proof. by destruct l. Qed.
Section Runtime.
Context {choices init start xs states past}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start)
 (Log:RFObservation.logged choices start xs states past).
Lemma low l : silent (origin past) -> value (flag l) (origin past)=false.
Proof.
 case Eq:(origin past)=>[[pkt p]|];last reflexivity.
 have [ph [st [te [ends [Snap <-]]]]]:=CSRPortEventPacket.CSRPortEventPacket.logged _ _ _ _ _ _ _ Log Eq.
 move=> Low. unfold silent in Low. rewrite /value /picked /data free position (quiet Snap p l Low).
 reflexivity.
Qed.
Context {phase sample final} (u:edge_view choices phase states sample final).
Local Notation x:=(lane_store u).
Local Notation d:=(origin past).
Theorem synchronous: Store.acc 78466%num x=vector (ex x d).
Proof.
 have E76012: active x 76012%num=value Flag12 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76012.
 have Q76012: value Flag12 d=false:=static Flag12 d Logic.eq_refl.
 have E76013: active x 76013%num=value Flag13 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76013.
 have Q76013: value Flag13 d=false:=static Flag13 d Logic.eq_refl.
 have E76014: active x 76014%num=value Flag14 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76014.
 have Q76014: value Flag14 d=false:=static Flag14 d Logic.eq_refl.
 have E76015: active x 76015%num=value Flag15 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76015.
 have E76016: active x 76016%num=value Flag16 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76016.
 have Q76016: value Flag16 d=false:=static Flag16 d Logic.eq_refl.
 have E76017: active x 76017%num=value Flag17 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76017.
 have Q76017: value Flag17 d=false:=static Flag17 d Logic.eq_refl.
 have E76018: active x 76018%num=value Flag18 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76018.
 have Q76018: value Flag18 d=false:=static Flag18 d Logic.eq_refl.
 have E76019: active x 76019%num=value Flag19 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76019.
 have Q76019: value Flag19 d=false:=static Flag19 d Logic.eq_refl.
 have E76020: active x 76020%num=value Flag20 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76020.
 have Q76020: value Flag20 d=false:=static Flag20 d Logic.eq_refl.
 have E76023: active x 76023%num=value Flag22 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76023.
 have Q76023: value Flag22 d=false:=static Flag22 d Logic.eq_refl.
 have E76026: active x 76026%num=value Flag24 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76026.
 have Q76026: value Flag24 d=false:=static Flag24 d Logic.eq_refl.
 have E76027: active x 76027%num=value Flag25 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76027.
 have E76028: active x 76028%num=value Flag26 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76028.
 have E76029: active x 76029%num=value Flag27 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76029.
 have Q76029: value Flag27 d=false:=static Flag27 d Logic.eq_refl.
 rewrite (CSRPortVectorBits.CSRPortVectorBits.pack (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)) /CSRPortVectorBits.CSRPortVectorBits.fields.
 rewrite E76012 Q76012.
 rewrite E76013 Q76013.
 rewrite E76014 Q76014.
 rewrite E76015.
 rewrite E76016 Q76016.
 rewrite E76017 Q76017.
 rewrite E76018 Q76018.
 rewrite E76019 Q76019.
 rewrite E76020 Q76020.
 rewrite E76023 Q76023.
 rewrite E76026 Q76026.
 rewrite E76027.
 rewrite E76028.
 rewrite E76029 Q76029.
 by rewrite !orbF.
Qed.
Theorem asynchronous: silent d -> Store.acc 78542%num x=zeros 12.
Proof.
 move=> Silent.
 have E76000: active x 76000%num=value Flag0 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76000.
 have Q76000: value Flag0 d=false:=low L11 Silent.
 have E76001: active x 76001%num=value Flag1 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76001.
 have Q76001: value Flag1 d=false:=low L10 Silent.
 have E76002: active x 76002%num=value Flag2 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76002.
 have Q76002: value Flag2 d=false:=low L9 Silent.
 have E76003: active x 76003%num=value Flag3 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76003.
 have Q76003: value Flag3 d=false:=low L8 Silent.
 have E76004: active x 76004%num=value Flag4 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76004.
 have Q76004: value Flag4 d=false:=low L7 Silent.
 have E76005: active x 76005%num=value Flag5 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76005.
 have Q76005: value Flag5 d=false:=low L6 Silent.
 have E76006: active x 76006%num=value Flag6 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76006.
 have Q76006: value Flag6 d=false:=low L5 Silent.
 have E76007: active x 76007%num=value Flag7 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76007.
 have Q76007: value Flag7 d=false:=low L4 Silent.
 have E76008: active x 76008%num=value Flag8 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76008.
 have Q76008: value Flag8 d=false:=low L3 Silent.
 have E76009: active x 76009%num=value Flag9 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76009.
 have Q76009: value Flag9 d=false:=low L2 Silent.
 have E76010: active x 76010%num=value Flag10 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76010.
 have Q76010: value Flag10 d=false:=low L1 Silent.
 have E76011: active x 76011%num=value Flag11 d:=actual _ _ _ _ _ _ Init Log _ _ _ u CSRPortEventBanks.CSRPortEventBanks.F76011.
 have Q76011: value Flag11 d=false:=low L0 Silent.
 rewrite (CSRPortAsyncBits.CSRPortAsyncBits.pack78542 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)).
 rewrite E76000 Q76000.
 rewrite E76001 Q76001.
 rewrite E76002 Q76002.
 rewrite E76003 Q76003.
 rewrite E76004 Q76004.
 rewrite E76005 Q76005.
 rewrite E76006 Q76006.
 rewrite E76007 Q76007.
 rewrite E76008 Q76008.
 rewrite E76009 Q76009.
 rewrite E76010 Q76010.
 rewrite E76011 Q76011.
 reflexivity.
Qed.
End Runtime.
Print Assumptions synchronous.
Print Assumptions asynchronous.
End CSRPortEventPacked.
