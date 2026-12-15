From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane LoExecuteSamplesInversion DUTQueuePacketOriginHistory.
Module DUTQueuePacketExecutionPrefixes.




Definition reached choices initial samples id store : Prop :=
 exists prefix suffix states state,
 samples=prefix++suffix /\ size prefix=id.+1 /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) prefix initial=Some states /\
 firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\ store=firrtl.LoCircuit.LoCircuit.current_values state.
Definition sources_reached choices initial samples (origins:nat->NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin) :=
 forall position id second store,origins position=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second store->reached choices initial samples id store.
Lemma advance_reached choices initial samples k te store origins :
 sources_reached choices initial samples origins -> reached choices initial samples k store ->
 sources_reached choices initial samples (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k te store origins).
Proof.
 move=> Old Current position id second source At.
 unfold NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance in At.
 destruct (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store) eqn:Selected.
 - exact (Old _ _ _ _ At).
 - discriminate At.
 - inversion At; subst id source. exact Current.
 - inversion At; subst id source. exact Current.
Qed.
Lemma execute_tail choices initial whole remaining : forall prefix k older inputs states entry final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older inputs states),
 whole=prefix++remaining -> size prefix=k.+1 ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) prefix initial=Some states ->
 NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states entry -> sources_reached choices initial whole entry ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] (0%num) remaining states=Some final ->
 exists last entry, NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final entry /\ sources_reached choices initial whole entry.
Proof.
 induction remaining as [|sample remaining IH]; move=> prefix k older inputs states entry final view Whole Length PrefixRun History Reached Run.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists k,entry. exact (conj History Reached).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have [after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole : whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength : size (prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun : firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) (prefix++[::sample]) initial=Some next.
   { rewrite firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length.
     cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NewHistory:=(NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_next choices k older inputs states sample next entry view after History Evaluate).
   have NewReached : sources_reached choices initial whole (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) entry).
   { apply advance_reached; first exact Reached.
     exists prefix,(sample::remaining),states,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
     exact (conj Whole (conj Length (conj PrefixRun (conj (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) erefl)))). }
   exact (IH (prefix++[::sample]) k.+1 states sample next (NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) entry) final after NewWhole NewLength NewRun NewHistory NewReached Tail).
Qed.
Theorem execute_nonempty choices reset_sample initial sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] reset_sample true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last entry,NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices last final entry /\ sources_reached choices initial (sample::samples) entry.
Proof.
 move=> Initialize Run.
 have [states [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun : firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] (0%num) [::sample] initial=Some states.
 { cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have FirstHistory:=NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_first choices reset_sample initial 0 sample states view Initialize Evaluate.
 have EmptyReached : sources_reached choices initial (sample::samples) (fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared).
 { intros position id second source At. discriminate At. }
 exact (execute_tail choices initial (sample::samples) samples [::sample] 0 initial sample states (fun _=>NutProof.DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared) final view erefl erefl FirstRun FirstHistory EmptyReached Tail).
Qed.
Print Assumptions advance_reached.
Print Assumptions execute_nonempty.
End DUTQueuePacketExecutionPrefixes.
