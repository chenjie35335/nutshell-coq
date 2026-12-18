From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheStateRegister CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStep.
From NutFixed Require Import CheckerWiring CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUCacheRequestOrigin CSRPortIFUCacheResponseState.
From NutFixed Require Import CSRPortIFUTagHistory CSRPortIFUTagResponse CSRPortIFUDirect CSRPortIFURequest
 CSRPortIFUTagRoute CSRPortIFUValidHistory CSRPortPCFetchFrontier CSRPortPCFetchResponse CSRPortIFULine.
Module CSRPortIFUSource.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFUTags.CSRPortIFUTags CSRPortIFUTagStep.CSRPortIFUTagStep CSRPortIFUTagHistory.CSRPortIFUTagHistory
 CSRPortPCFetchResponse.CSRPortPCFetchResponse CSRPortIFULine.CSRPortIFULine.
Definition pulse x:=
 (is_zero (Store.acc 5851%num x)=false /\ lsb (Store.acc 187%num x)=true /\ lsb (Store.acc 204%num x)=true) \/
 is_zero (Store.acc 5860%num x)=false.
Definition request choices start xs data:=
 exists prefix sample suffix before after
 (view:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs=prefix ++ sample::suffix /\ ProtocolRun.execute choices start prefix before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before sample false=Some after /\
 pulse (lane_store view) /\ data=line (lane_store view).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem delivered choices init start xs phase previous sample states
 (v:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.valid (lane_store v)=true ->
 request choices start xs (packet (reply (lane_store v))).
Proof.
 move=> Init Trace Enq.
 have Quiet:=CSRPortIFUDirect.CSRPortIFUDirect.quiet v.
 have Active:=CSRPortIFUTagResponse.CSRPortIFUTagResponse.normal v Enq Quiet.
 have [p [i [rest [before [after [w [Eq [Prefix [Eval [Gate Tag]]]]]]]]]]:=
   CSRPortIFUTagHistory.CSRPortIFUTagHistory.response _ _ _ _ _ _ _ _ v Init Trace Active.
 cbn [gate] in Gate. cbn [incoming] in Tag.
 have [Ready Accept]:=CSRPortIFURequest.CSRPortIFURequest.accepted w Gate.
 rewrite /reply Quiet Tag shrink (CSRPortIFUTagRoute.CSRPortIFUTagRoute.route w) shrink.
 case Mode:(is_zero (Store.acc 5851%num (lane_store w)));rewrite Mode in Accept.
 - have [q [j [suffix [s0 [s1 [u [Old [Prior [Ev [Read Stored]]]]]]]]]]:=
    CSRPortIFUValidHistory.CSRPortIFUValidHistory.observed _ _ _ _ _ _ _ _ w Init Prefix Accept.
   cbn [incoming] in Stored.
   exists q,j,(suffix ++ i :: rest),s0,s1,u. split;first by rewrite Eq Old -catA.
   split;first exact Prior. split;first exact Ev. split;first by right.
   rewrite Stored shrink. exact (actual u).
 - exists p,i,rest,before,after,w. split;first exact Eq. split;first exact Prefix.
   split;first exact Eval. split;first exact (or_introl (conj Mode (conj Ready Accept))).
   exact (actual w).
Qed.
Print Assumptions delivered.
End CSRPortIFUSource.
