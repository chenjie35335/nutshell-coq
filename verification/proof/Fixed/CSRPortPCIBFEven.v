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
From NutFixed Require Import CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCIBFForecast CSRPortPCFIFO.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCChoice CSRPortPCIBFOffset
 CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFResult CSRPortIFUOffsets CSRPortIFUGoCases CSRPortIFUBoundaryFacts.
Module CSRPortPCIBFEven.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFForecast.CSRPortPCIBFForecast
 CSRPortPCIBFResult.CSRPortPCIBFResult CSRPortPCIBFPulse.CSRPortPCIBFPulse
 CSRPortPCIBFOffset.CSRPortPCIBFOffset CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCChoice.CSRPortPCChoice
 CSRPortIFUOffsets.CSRPortIFUOffsets.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma bottom n p:lsb (C.fit (Fuint n.+1) p)=lsb p.
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by case:p=>[|a t];last rewrite low_cons.
Qed.
Lemma even s:CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.classes s ->
 (jumping s || special s=true \/ finish s=true \/ more s=true) ->
 lsb (Store.acc 86874%num s)=false.
Proof.
 move=> [a [b [c [r [u [v [j [t [O [_ [_ [F [M [S0 J]]]]]]]]]]]]]].
 rewrite /jumping /special /finish /more O F M S0 J.
 destruct a;last reflexivity.
 case:(entering s);case:(fire s);move=> [Q|[Q|Q]];discriminate.
Qed.
Lemma sliced a h:lsb (NBitsDef.extract 2 0 a++h)=lsb a.
Proof.
 rewrite -(@low_as_extract 3 a (erefl true)).
 by case:a=>[|b t];last rewrite low_cons.
Qed.
Lemma low_bit a:lsb (NBitsDef.extract 2 0 a)=lsb a.
Proof. have M:=sliced a [::]. by rewrite cats0 in M. Qed.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Theorem normal m:Store.acc 86762%num s=code m -> here m=true ->
 CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 (jumping s || special s=true \/ fire s=true) ->
 lsb (Store.acc 86767%num s)=false.
Proof.
 move=> Mode Here Clean On.
 have Off:lsb (Store.acc 86874%num s)=false.
 { apply (even _ (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view)).
   case:On=>[Q|Q];first exact (or_introl Q).
   right. have [Done|Next]:=CSRPortIFUGoCases.CSRPortIFUGoCases.ordinary view m Mode Here Clean Q.
   - exact (or_introl (proj1 Done)).
   - exact (or_intror (proj2 Next)). }
 have Low:=CSRPortIFUGoCases.CSRPortIFUGoCases.offset_source view m Mode.
 rewrite (proj2 (effective snap)) bottom /offset /pick Low in Off.
 rewrite (current_pc snap m Mode Clean) /put bottom.
 destruct m;try discriminate Here.
 - cbn [record_pc]. change (lsb (NBitsDef.extract 2 0 (Store.acc 81781%num s))=false) in Off.
   by rewrite low_bit in Off.
 - cbn [record_pc]. rewrite /extra sliced. exact Off.
Qed.
End Edge.
Print Assumptions normal.
End CSRPortPCIBFEven.
