From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRRFTrackedTraceInductionV2 CSRRFTrackedPrefixContextInduction.
Module CSRRFTrackedLedgerSnapshot.



Theorem previous_ledger_snapshot choices Policy k states tokens stores events
 (History:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices k states tokens stores events)previous tracking:
 CSRRFTrackedTraceInductionV2.CSRRFTrackedTraceInductionV2.supported Policy History(Some previous)tracking ->
 exists cycle older i0 s0 i1 oldtokens oldstores oldevents
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 states)
 (Past:ReferenceRFActiveEffect.ReferenceRFActiveEffect.ledger_history choices cycle s0 oldtokens oldstores oldevents),
 k=cycle.+1 /\
 tokens=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store dut)oldtokens /\
 previous=ActualRegisterLane.ActualRegisterLane.lane_store dut /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some states /\
 CSRRFTrackedPrefixContextInduction.CSRRFTrackedPrefixContextInduction.ledger_prefix Past History.
Proof.
 move=>Support.
 remember (Some previous) as cache eqn:Cache in Support.
 destruct Support as[initial_inputs initial firstcycle firstinputs firststates first Initialize Evaluate|cycle older j0 t0 j1 t1 oldtokens oldstores oldevents dut middle Past Evaluate oldprevious oldtracking newtracking Earlier Event].
 - discriminate Cache.
 - have Same:=Some_inj Cache. subst previous.
   exists cycle,older,j0,t0,j1,oldtokens,oldstores,oldevents,dut,middle,Past.
   split;first reflexivity. split;first reflexivity. split;first reflexivity. split;first exact Evaluate.
   exact(@CSRRFTrackedPrefixContextInduction.CSRRFTrackedPrefixContextInduction.prefix_next choices cycle t0 oldtokens oldstores oldevents Past cycle older j0 t0 j1 t1 oldtokens oldstores oldevents dut middle Past Evaluate(CSRRFTrackedPrefixContextInduction.CSRRFTrackedPrefixContextInduction.prefix_same cycle t0 oldtokens oldstores oldevents Past)).
Qed.
Print Assumptions previous_ledger_snapshot.
End CSRRFTrackedLedgerSnapshot.
