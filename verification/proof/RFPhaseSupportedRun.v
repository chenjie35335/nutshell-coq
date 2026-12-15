From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require RFPhaseTraceInduction LoExecuteSamplesInversion.
Module RFPhaseSupportedRun.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.




Local Opaque lo_module_0_stmts lo_module_0_ports LoFormalCircuit.LoFormalCircuit.eval_module.
(* Only consecutive views reached by a prefix of this very sample stream. *)
Definition run_support choices initial whole(Allowed:nat->Store.t->Store.t->Prop):Prop:=
 forall prefix future k older edge_inputs states sample next
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states sample next),
 whole=prefix++sample::future ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states sample false=Some next ->
 Allowed k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
Lemma execute_tail choices initial whole Allowed future remaining:
 run_support choices initial whole Allowed ->
 forall prefix k older edge_inputs states tokens stores events final
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states)
 (History:ledger_history choices k states tokens stores events),
 whole=prefix++remaining++future ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some states ->
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Allowed History ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1[::lo_module_0]0%num remaining states=Some final ->
 exists last past last_inputs tokens stores events,
 exists last_view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle last)past last_inputs final,
 exists LastHistory:ledger_history choices last final tokens stores events,
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Allowed LastHistory /\ last.+1=size prefix+size remaining.
Proof.
 move=>Support. induction remaining as[|sample remaining IH];intros prefix k older edge_inputs states tokens stores events final view History Whole Length PrefixRun Supported Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   exists k,older,edge_inputs,tokens,stores,events,view,History. split;first exact Supported. by rewrite addn0 Length.
 - have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[after _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining++future by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some next.
   { rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have Policy:Allowed k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
   { apply(Support prefix(remaining++future)k older edge_inputs states sample next view after);[exact Whole|exact Length|exact PrefixRun|exact Evaluate]. }
   pose NextHistory:=ledger_next choices k older edge_inputs states sample next tokens stores events view after History Evaluate.
   have NextSupported:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Allowed NextHistory:=@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_next choices Allowed k older edge_inputs states sample next tokens stores events view after History Evaluate Supported Policy.
   have[last[past[last_inputs[ts[ss[es[last_view[LastHistory[Result Last]]]]]]]]]:=IH(prefix++[::sample])k.+1 states sample next _ _ _ final after NextHistory NewWhole NewLength NewRun NextSupported Tail.
   exists last,past,last_inputs,ts,ss,es,last_view,LastHistory. split;first exact Result.
   rewrite seq.size_cat /= addn1 addSn -addnS in Last. exact Last.
Qed.
Theorem execute_nonempty choices initial_inputs initial whole Allowed sample samples future final:
 whole=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 run_support choices initial whole Allowed ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists last past last_inputs tokens stores events,
 exists view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle last)past last_inputs final,
 exists History:ledger_history choices last final tokens stores events,
 NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Allowed History /\ last=size samples.
Proof.
 move=>Whole Initialize Support Run.
 have[states[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num[::sample]initial=Some states.
 { cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 pose First:=ledger_first choices initial_inputs initial 0 sample states view Initialize Evaluate.
 have FirstSupport:NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported Allowed First:=@NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.supported_first choices Allowed initial_inputs initial 0 sample states view Initialize Evaluate.
 have[last[past[last_inputs[tokens[stores[events[last_view[History[Supported Last]]]]]]]]]:=execute_tail choices initial whole Allowed future samples Support[::sample]0 initial sample states _ _ _ final view First Whole erefl FirstRun FirstSupport Tail.
 exists last,past,last_inputs,tokens,stores,events,last_view,History. split;first exact Supported.
 cbn[seq.size]in Last. rewrite add1n in Last. injection Last as Last. exact Last.
Qed.
Print Assumptions execute_tail.
Print Assumptions execute_nonempty.
End RFPhaseSupportedRun.
