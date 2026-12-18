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
From NutFixed Require Import CSRPortPCRegisters CSRPortPCCapture RFPortCSRHistory
 CSRPortPCForecast CSRPortPCForecastTransport CSRPortPCBrIdxFront.
From NutFixed Require Import RFPortJointPCOrigin CSRPortPCBrIdxHistory CSRPortPCBrIdxFields
 CSRPortPCPredFields CSRPortIFUIndexReplay CSRPortIFUIndexSource CSRPortPCIBFPorts
 CSRPortPCIBFForecast CSRPortIFUBranchAdvance EventPortSignals ActualEdgeSnapshot.
Module CSRPortPCBrIdxLink.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFObservation RFJointPCFetch
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortIFUIndexSource.CSRPortIFUIndexSource.
Lemma p8407:chain S.table S.base regs 39 8407%num 7676%num [::94051].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma seen choices initial pre post pkt src n :
 walk pre=Some (n,src) ->
 forall xs states, logged choices initial xs states (post++pkt::pre) ->
 CSRPortIFUIndexReplay.CSRPortIFUIndexReplay.driven src.
Proof.
 move=> At. induction post as [|p ps IH];move=> xs states Log;
 have [prefix [prev [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (CSRPortIFUIndexReplay.CSRPortIFUIndexReplay.issued _ _ _ _ _ At _ _ Tail).
 - exact (IH _ _ Tail).
Qed.
Lemma short_index (b:bool) (a y z:bits):
 lsb (C.fit (Fuint 4) [::~~(if b then a==y else a==z);false;false;false])=false ->
 a=(if b then y else z).
Proof.
 change (~~(if b then a==y else a==z)=false -> a=(if b then y else z)).
 move=> H. have E:=negbT H. rewrite negbK in E.
 destruct b;exact (elimT eqP E).
Qed.
Theorem predicted choices init start xs final x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (x::past) ->
 Store.acc 8408%num x<>zeros 64 ->
 lsb (Store.acc 76079%num x)=false ->
 Store.acc 8406%num x=CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential x.
Proof.
 move=> Init Log NZ.
 have [issue [f [pkt [n [src [[Sel [Push [Pos [pre [post [Eq At]]]]]] [PC [Inst _]]]]]]]]:=
   RFJointPCOrigin.actual _ _ _ _ _ _ _ Init Log NZ.
 have [prefix [prev [i [w [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst x.
 have [B P]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.history _ _ _ _ Sel _ _ _ _ _ w Tail.
 have Q:=PCBrIdxFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 have H:=PCPredFields.fields _ _ _ _ _ _ _ Sel Push Pos _ _ Tail.
 change (Store.acc 8944%num issue=C.fit (Fuint 4) (Store.acc 3354%num pkt)) in Q.
 change (Store.acc 8976%num issue=C.fit (Fuint 39) (Store.acc 3386%num pkt)) in H.
 subst past.
 have [I J]:=CSRPortPCBrIdxHistory.CSRPortPCBrIdxHistory.intake _ _ _ post pkt _ _ At _ _ Tail.
 have [A [W [PN Here]]]:=seen _ _ _ post pkt _ _ At _ _ Tail.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have Field:=path_value Snap _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Addr:=path_value Snap _ _ _ _ p8407.
 unfold lane_store in PC, Inst.
 rewrite Field in Inst.
 rewrite PC !fit_idempotent in Addr.
 rewrite Q I A !fit_idempotent in B.
 rewrite H J !fit_idempotent in P.
 rewrite B P /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential
  /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.small /lane_store Inst W Addr.
 unfold CSRPortPCIBFPorts.CSRPortPCIBFPorts.put in PN,Here |- *.
 rewrite !PN !Here /expect /short /hit /CSRPortPCIBFPorts.CSRPortPCIBFPorts.put.
 have H0:=short_index (extract 1 0 (Store.acc 86768%num src)!=[::true;true]) (Store.acc 86766%num src)
    (C.fit (Fuint 39) (CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc (Store.acc 86767%num src) 2))
    (C.fit (Fuint 39) (CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc (Store.acc 86767%num src) 4)).
 move=> Low. have E:=H0 Low.
 case:(extract 1 0 (Store.acc 86768%num src)!=[::true;true]) E;by move=> E.
Qed.
Print Assumptions predicted.
End CSRPortPCBrIdxLink.
