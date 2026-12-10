From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryCacheCreditHistory DUTMemoryCacheControl DUTMemoryCacheClientControl DUTMemoryArbiterCacheStep DUTMemoryArbiterFrame.
Module EXMemoryCacheClientHistory.
Lemma zero_three word :size word=3 ->is_zero word=true ->word=[::false;false;false].
Proof. move=> Width Zero. have Equal:=@is_zero_zeros word Zero. by rewrite Width in Equal. Qed.
Theorem current_client q choices k states tokens stores entry labels credit :
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history q choices k states tokens stores entry labels credit ->
 forall state,LoCircuit.LoCircuit.state_at [::]states=Some state ->forall captured,credit=Some captured ->
 Store.acc 7196%num(LoCircuit.LoCircuit.current_values state)=LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured)).
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels credit v0 v1 History IH Evaluate];move=> state Root captured At.
 - discriminate At.
 - have Same:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Same. inversion Same;subst state.
   unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance in At.
   case Next:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))))in At;first discriminate At.
   have [prior[PriorRoot[Width Owned]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit _ _ _ _ _ _ _ _ _ History.
   have PriorSame:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite PriorRoot in PriorSame. inversion PriorSame;subst prior.
   change(size(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=3)in Width.
   have Reset:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.next_busy_reset_off v0 Width Next.
   have Carry:=DUTMemoryArbiterFrame.DUTMemoryArbiterFrame.current_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryArbiterStateBindings.DUTMemoryArbiterStateBindings.ArbiterSource.
   change(Store.acc 7196%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=Store.acc 7196%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)))in Carry.
   rewrite Carry(DUTMemoryArbiterCacheStep.DUTMemoryArbiterCacheStep.next_source_cache_fire v0)Reset.
   case Old:(is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0))))in At.
   + inversion At;subst captured.
     have Zero:=zero_three _ Width Old.
     have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active v0 Zero Next.
     have Fire:=DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire v0 Launch.
     rewrite Fire. reflexivity.
   + have NoRequest:=DUTMemoryCacheClientControl.DUTMemoryCacheClientControl.busy_no_request v0 Old.
     rewrite NoRequest.
     have Before:=IH(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)captured At.
     change(Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured)))in Before.
     by rewrite Before ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions current_client.
End EXMemoryCacheClientHistory.
