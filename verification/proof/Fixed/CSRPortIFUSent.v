From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheStateRegister CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStep.
From NutFixed Require Import CheckerWiring CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUCacheRequestOrigin CSRPortIFUCacheResponseState.
From NutFixed Require Import CSRPortIFUTagHistory.
From NutFixed Require Import CSRPortIFURenew CSRPortIFUValidCell CSRPortIFUControl CSRPortIFUClean CSRPortPCFIFO.
From NutFixed Require Import CSRPortIFURelayPath.
From NutFixed Require Import CSRPortIFUPrecise CSRPortIFUActiveCache CSRPortIFUTagRoute CSRPortIFURequest.
From NutFixed Require Import CSRPortIFUAccept CSRPortIFUDirect
 CSRPortIFUTagResponse CSRPortPCFetchFrontier CSRPortPCFetchResponse CSRPortIFULine.
Module CSRPortIFUSent.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFURelayPath.CSRPortIFURelayPath CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortIFUPrecise.CSRPortIFUPrecise CSRPortPCFetchResponse.CSRPortPCFetchResponse CSRPortIFULine.CSRPortIFULine.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Definition transfer choices start xs pair :=
 exists pref i rest before after (v:edge_view choices (F.Cycle (size pref)) before i after),
 xs=pref++i::rest /\ ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after /\
 clear (lane_store v)=false /\ issued (lane_store v)=true /\ pair=line (lane_store v).
Theorem delivered choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.valid (lane_store v)=true ->
 transfer choices start xs (packet (reply (lane_store v))).
Proof.
 move=> Init Trace Enq.
 have Quiet:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v.
 have Live:=CSRPortIFUTagResponse.CSRPortIFUTagResponse.normal v Enq Quiet.
 have Source:=CSRPortIFUAccept.CSRPortIFUAccept.delivered _ _ _ _ _ _ _ _ v Init Trace Live.
 - have [p [i [suffix [before [after [w [Sub [Prefix [Ev [Clean [Issued Tag]]]]]]]]]]]:=Source.
   exists p,i,suffix,before,after,w.
   split;first exact Sub. split;first exact Prefix. split;first exact Ev.
   split;first exact Clean. split;first exact Issued.
   rewrite /reply Quiet Tag /feed shrink. exact (actual w).
Qed.
Print Assumptions delivered.
End CSRPortIFUSent.
