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
Module CSRPortEventPacket.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortEventTrace.CSRPortEventTrace CSRPortEventQueuePaths.CSRPortEventQueuePaths CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition picked z (d:option (Store.t*bool)) :=
 match d with Some (packet,p)=>data z p packet | None=>[::false] end.
Definition value z d:=~~is_zero (picked z d).
Lemma decoded z p {choices phase states st te} (snap:S.snapshot choices phase states st te):
 CSRPortEventQueuePush.CSRPortEventQueuePush.decoded z p (C.current_values st)=data z p (C.current_values st).
Proof.
 change (C.fit (Fuint (bits_of z)) (Store.acc (input z p) (C.current_values st))=data z p (C.current_values st)).
 rewrite (signal snap z p) width1 /data. case:(fixed z);first reflexivity.
 exact (fitted_twice _ _).
Qed.
Lemma logged choices initial xs states past packet p :
 RFObservation.logged choices initial xs states past -> origin past=Some (packet,p) ->
 exists phase st te end_states, S.snapshot choices phase end_states st te /\ C.current_values st=packet.
Proof.
 move=> Log. unfold origin. case:(RFCSRIssue.issued past)=>[issue|];last discriminate.
 move=> Got. exact (RFCSRInstruction.logged_snap _ _ _ _ (RFCSRInstruction.issued _ _ _ _ Got) _ _ Log).
Qed.
Theorem actual choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (u:edge_view choices phase states sample final) b,
 active (lane_store u) (CSRPortEventBanks.CSRPortEventBanks.dest b)=value (field_for b) (origin past).
Proof.
 move=> Init Log phase sample final u b.
 have Val:=captured _ _ _ _ _ _ Init Log _ _ _ u b.
 unfold CSRPortEventCapture.CSRPortEventCapture.held in Val. rewrite /active Val /value.
 case Eq:(origin past)=>[[packet p]|];last reflexivity.
 have [ph [st [te [ends [Snap <-]]]]]:=logged _ _ _ _ _ _ _ Log Eq.
 exact (f_equal (fun w=>~~is_zero w) (decoded (field_for b) p Snap)).
Qed.
Print Assumptions actual.
End CSRPortEventPacket.
