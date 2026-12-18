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
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointPCFetch
 DUTFrontendPipelineHistory FrontendPCTransport CSRPortPCBrIdxStore CSRPortPCBrIdxCapture.
From NutFixed Require Import CSRPortPCFIFO ActualEdgeSnapshot CSRPortPCIntake CSRPortPCIBFEvenHistory.
From NutFixed Require Import CSRPortIFUEvenFetch CSRPortPCProtocol CSRPortPCQueueHistory
 RFPortJointPCDual RFPortJointPCLineage CSRPortPCSpan CSRPortPCResolved CommitPCContract CSRPortPCEdges CSRPortPCIBFEven.
Module CSRPortIFUQueueEven.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortPCResolved.CSRPortPCResolved CSRPortPCIBFEven.CSRPortPCIBFEven.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma pc_low p:lsb (pc (C.fit (Fuint 39) p))=lsb p.
Proof.
 rewrite /pc /CommitPCContract.CommitPCContract.pc_sign_extension39 bottom.
 rewrite fit_uint_low. case:p=>[|b t];first reflexivity.
 by rewrite low_cons.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable start:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma seen pre post pkt n src:
 RFJointPCFetch.walk pre=Some (n,src) ->
 forall xs final rest,samples inputs=cat xs rest ->
 logged choices start xs final (post++pkt::pre) ->lsb (Store.acc 86767%num src)=false.
Proof.
 move=> At. induction post as [|s post IH];move=> xs final rest Split Log;
 have [p [prev [i [v [Tail [Eq [P _]]]]]]]:=peel _ _ _ _ _ _ Log;
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 - exact (CSRPortIFUEvenFetch.CSRPortIFUEvenFetch.issued _ _ _ _ _ _ _ Run Init At _ _ _ Cut Tail).
 exact (IH _ _ _ Cut Tail).
Qed.
Theorem issue xs final rest y x past:
 samples inputs=cat xs rest ->
 logged choices start xs final (y::x::past) ->
 is_zero (Store.acc 8924%num x)=false ->
 lsb (pc (C.fit (Fuint 39) (Store.acc 8977%num x)))=false.
Proof.
 move=> Split Log On.
 have [_ Bus]:=CSRPortPCEdges.CSRPortPCEdges.pair _ _ _ _ _ _ _ _ _ _ Run Init Split Log.
 have [a [First [Out _]]]:=Bus (negbT On).
 have [p [prev [i [v [Tail [Eq [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [older [j [w [Old [_ [Q _]]]]]]]:=peel _ _ _ _ _ _ Tail.
 have Cut:samples inputs=cat q (j::i::rest) by rewrite Split P Q -!cats1 -!catA.
 have [f [packet [_ [Top Write]]]]:=CSRPortPCQueueHistory.CSRPortPCQueueHistory.issue _ _ _ _ _ _ _ Init Tail On.
 rewrite First in Top. injection Top as Same. subst a.
 have [_ [pre [post [n [src [Way [At [PC _]]]]]]]]:=
    RFJointPCLineage.written _ _ _ Init _ _ _ _ Write _ _ Old.
 rewrite Way in Old.
 change (C.fit (Fuint 39) (Store.acc 3387%num packet)=C.fit (Fuint 39) (Store.acc 86767%num src)) in PC.
 rewrite Out /CSRPortPCSpan.CSRPortPCSpan.front PC pc_low.
 exact (seen _ post packet _ _ At _ _ _ Cut Old).
Qed.
End Run.
Print Assumptions issue.
End CSRPortIFUQueueEven.
