From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel CheckerWiring UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCachePulse CSRPortIFUCacheCycle CSRPortIFUCacheRuntime CSRPortIFUFlow CSRPortIFURelayNext
 CSRPortPCFIFO CSRPortPCFetchFrontier CSRPortPCFetchWalk ForwardNodes IBF91Cone
 CSRPortIFUControl CSRPortIFUPipeOrder CSRPortIFURelayFacts CSRPortIFULine CSRPortIFUTagTransport
 CSRPortIFURequests CSRPortIFUShift CSRPortIFUVM.
Module CSRPortIFUTagChain.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCFetchWalk.CSRPortPCFetchWalk CSRPortIFUFlow.CSRPortIFUFlow CSRPortIFUTagTransport.CSRPortIFUTagTransport
 CSRPortIFUPipeOrder.CSRPortIFUPipeOrder
 CSRPortIFURequests.CSRPortIFURequests ForwardNodes.ForwardNodes.
Fixpoint requests (past:seq Store.t):seq (bits*bits*bits) :=
 if past is x::older then
 if cold x || clear x then [::] else tick _ (requests older) (deq x) (issued x) (CSRPortIFUTagTransport.CSRPortIFUTagTransport.line x)
 else [::].
Definition fifo (past:seq Store.t):=map CSRPortIFUTagTransport.CSRPortIFUTagTransport.payload (pending past).
Definition matches past z:=requests past=chain _ (fifo past) (cache z) (relay z).
Definition safe:=CSRPortIFUCachePulse.CSRPortIFUCachePulse.sane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation y:=(C.next_registers (view_state v)).
Lemma relay_step:Store.acc 2%num x=[::cold x] ->
 live y=if cold x ||clear x then false else (load x && vm x || live x && ~~released x).
Proof.
 move=> Bit. have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have A:Store.acc 205%num x=[::cold x].
 { unfold lane_store in Bit. by rewrite /lane_store (path_value snap _ _ _ _ CSRPortIFUVM.CSRPortIFUVM.p205) Bit IBF91Cone.fit_one. }
 unfold live. rewrite (CSRPortIFURelayNext.CSRPortIFURelayNext.advance v) A.
 by case:(cold _).
Qed.
Lemma shifted past: cold x=false -> clear x=false ->
 fifo (x::past)=(if deq x then behead (fifo past) else fifo past) ++
   (if enq x then [::cached x] else [::]).
Proof.
 move=> Warm Clean. rewrite /fifo. cbn [pending]. rewrite Warm Clean map_cat.
 have H:=response v.
 case:(enq x);case:(deq x);case:(pending past)=>[|a b];by cbn [map behead];rewrite ?H.
Qed.
Lemma step past init start xs:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 2%num x=[::cold x] ->
 represented past x ->safe x -> matches past x ->
 (clear x=false ->live x=true ->vm x=true) ->
 safe y /\ matches (x::past) y.
Proof.
 move=> Init Trace Bit Rep Safe Eq Mode.
 have [Next [Cache [Send Insert]]]:=CSRPortIFUCacheRuntime.CSRPortIFUCacheRuntime.observed v _ _ _ Init Trace Safe.
 split;first exact Next.
 change (active y= (~~CSRPortIFUCachePulse.CSRPortIFUCachePulse.reset x &&
   (~~clear x && (take x || (active x && ~~enq x))))) in Cache.
 rewrite (CSRPortIFUCacheRuntime.CSRPortIFUCacheRuntime.cleared v Bit) in Cache.
 have Relay:=relay_step Bit.
 case Warm:(cold x).
 - rewrite Warm in Cache,Relay. by rewrite /matches /cache /relay Cache Relay /fifo /= Warm.
 case Clean:(clear x).
 - rewrite Warm Clean in Cache. rewrite Warm Clean in Relay.
   by rewrite /matches /cache /relay Cache Relay /fifo /= Warm Clean.
 rewrite Warm Clean in Cache. rewrite Warm Clean in Relay.
 have Pop:deq x=true ->fifo past<>[::].
 { move=> Read. have [tail Head]:=position_live v past Rep (pop_live v past Rep Read).
   unfold CSRPortIFURequests.CSRPortIFURequests.fifo in Head.
   rewrite /fifo. by case:(pending past) Head. }
 have Direct:vm x=false ->live x=false /\ take x=issued x.
 { move=> Off. split;last exact (CSRPortIFURelayFacts.CSRPortIFURelayFacts.direct v Off).
   case L:(live x);last reflexivity. by rewrite (Mode Clean L) in Off. }
 rewrite /matches (shifted past Warm Clean) /cache /relay Cache Relay (placed v) (captured v).
 cbn [requests]. rewrite Warm Clean Eq. symmetry.
 exact (CSRPortIFUShift.CSRPortIFUShift.shift _ (fifo past) (active x) (live x)
   (deq x) (enq x) (take x) (vm x) (issued x) (load x) (released x)
   (CSRPortIFUTagTransport.CSRPortIFUTagTransport.line x) (cached x) (held x) Pop Send Insert Direct
   (CSRPortIFURelayFacts.CSRPortIFURelayFacts.transfer v)
   (CSRPortIFURelayFacts.CSRPortIFURelayFacts.exchange v _ _ _ Init Trace)
   (CSRPortIFURelayFacts.CSRPortIFURelayFacts.loading_vm v)
   (CSRPortIFURelayFacts.CSRPortIFURelayFacts.retiring v _ _ _ Init Trace)).
Qed.
End Edge.
Print Assumptions step.
End CSRPortIFUTagChain.
