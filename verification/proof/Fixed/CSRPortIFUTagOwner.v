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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCClock CSRPortPCFIFO CSRPortPCResolved77 CSRPortPCFetchWalk CSRPortPCFetchResponse CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFURequests CSRPortIFUStableHistory CSRPortIFUTagChain CSRPortIFUTagTransport
 CSRPortIFUCacheBridge CSRPortIFUValidCell CSRPortIFUCachePulse CSRPortIFUSequence
 CSRPortPCFetchTrace CSRPortPCFetchSuffix CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUTagRouteHistory CSRPortIFUControl CSRPortIFULine CSRPortIFUPipeOrder.
From NutFixed Require Import CSRPortIFUTagWalk.
Module CSRPortIFUTagOwner.
Import CSRPortIFUControl.CSRPortIFUControl CSRPortIFULine.CSRPortIFULine
 CSRPortIFUPipeOrder.CSRPortIFUPipeOrder CSRPortIFUTagRouteHistory.CSRPortIFUTagRouteHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUTagChain.CSRPortIFUTagChain CSRPortIFUTagTransport.CSRPortIFUTagTransport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition source (past:seq Store.t) (payload:bits*bits*bits):=
 exists after x before,
 past=after++x::before /\
 all (fun z=>~~(cold z || clear z)) (after++[::x]) /\
 issued x=true /\ payload=line x.
Theorem locate past a:List.In a (requests past) ->source past a.
Proof.
 induction past as [|x past IH];first by move=> [].
 cbn [requests]. case Live:(cold x || clear x);first by move=> [].
 rewrite /tick. move=> In.
 have Split:List.In a (requests past) \/ (issued x=true /\ a=line x).
 { case:(List.in_app_or _ _ _ In).
   - move=> Part. left. case:(deq x) Part;last by move=> Part.
     by destruct (requests past) as [|y ys];simpl;auto.
   case E:(issued x);last by move=> [].
   move=> [H|[]]. right. split;[first [exact E|reflexivity]|exact (Logic.eq_sym H)]. }
 case:Split=>[Old|[On Same]].
 - have [post [r [pre [Eq [Reset Both]]]]]:=IH Old.
   exists (x::post),r,pre. split;first by rewrite Eq.
   split;last exact Both. cbn [cat all]. by rewrite Live.
 exists [::],x,past. split;first reflexivity.
 split;last exact (conj On Same). cbn [cat all]. by rewrite Live.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Watch:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Theorem owner start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 entering x=true ->source past (input x,Store.acc 81715%num x).
Proof.
 move=> Init Split Log Hit.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have CX:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [_ Eq]:=link v past (CSRPortIFUTagRouteHistory.CSRPortIFUTagRouteHistory.history _ _ _ Run Watch _ _ Init _ _ _ CX Tail).
 have Tags:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [old [tail [Pos PC]]]:=CSRPortPCFetchWalk.CSRPortPCFetchWalk.read v _ Rep Hit.
 have [a [b [At Tag]]]:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.read v _ Tags Hit.
 change (CSRPortPCFetchWalk.CSRPortPCFetchWalk.pending past=a::b) in At.
 rewrite Pos in At. injection At as O Rest. subst a.
 apply locate. rewrite Eq /CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.chain /fifo Pos /input PC Tag.
 exact (or_introl Logic.eq_refl).
Qed.
End Run.
Print Assumptions owner.
End CSRPortIFUTagOwner.
