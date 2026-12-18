From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortOpcode CSRPortPattern CSRPortDecoderPaths CSRPortNonzero CSRPortQueueRead
 CSRPortQueuePush CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedIssue
 RFPortObservation RFPortCSRHistory EventPortSignals CSRPortHistoryExtras RFPortProduct.
From NutFixed Require Import DUTAdd64Cone CSRPortEventClear CSRPortEventTrace CSRPortDecoderOverride CSRPortDecoderFault.
From NutFixed Require Import CSRPortLoggedUnit CSRPortCommandInverse CSRPortCommandInverseOverride.
From NutFixed Require Import CSRPortCommandRoute CSRPortCommandFlag CSRPortCommandWords CSRPortCommandInputs
 CSRPortCommandOrigin CSRPortCommandReady CSRPortReturnActive CSRPortEventPacket CSRPortEventQueueRead CSRPortCommandTable.
Module CSRPortCommandFilter.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFObservation CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventQueueRead.CSRPortEventQueueRead
 CSRPortCommandTable.CSRPortCommandTable.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem candidates choices init start samples final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start samples final (x::past) ->
 CSRPortReturnActive.CSRPortReturnActive.ready x=true ->
 CSRPortEventClear.CSRPortEventClear.pass (CSRPortEventTrace.CSRPortEventTrace.origin past) ->
 value Flag25 (CSRPortEventTrace.CSRPortEventTrace.origin past)=false ->
 (exists c,compact c=false /\ instruction (Store.acc 76035%num x)=bits32 c) \/
 low 16 (instruction (Store.acc 76035%num x))=from_nat 12 2 ++ from_nat 4 9.
Proof.
 move=> Init Log Ready Pass Legal.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap choices start (x::past) x
    (or_introl Logic.eq_refl) _ _ Log.
 rewrite -Same in Ready.
 have [U F0]:=CSRPortCommandReady.CSRPortCommandReady.reverse Snap Ready.
 rewrite Same in U. rewrite Same in F0.
 have [pt [q [ty [end_state [p [f [Pkt [Push [Origin [At Result]]]]]]]]]]:=
  CSRPortCommandOrigin.CSRPortCommandOrigin.classify _ _ _ _ _ _ _ Init Log U F0 Pass.
 have [Sel Valid]:=CSRPortCommandRoute.CSRPortCommandRoute.selected Pkt f _ _ Push.
 subst p. rewrite Origin in Pass. rewrite Origin in Legal.
 have Clear:=CSRPortEventClear.CSRPortEventClear.clear Pkt true Pass.
 have Denied:Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.kind true) (C.current_values q)<>zeros 4.
 { move=> K. have Raised:=CSRPortCommandFlag.CSRPortCommandFlag.flag Pkt true Clear Valid K.
   by rewrite Legal in Raised. }
 case:Result=>[D|K];last exact (False_rect _ (Denied K)).
 have [Kind|K]:=CSRPortCommandWords.CSRPortCommandWords.candidates Pkt true D;last exact (False_rect _ (Denied K)).
 rewrite At CSRPortCommandInputs.CSRPortCommandInputs.low_word (low_low _ (Logic.eq_refl true:16<=32)).
 exact Kind.
Qed.
Print Assumptions candidates.
End CSRPortCommandFilter.
