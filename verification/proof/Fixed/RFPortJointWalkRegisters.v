From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseRegister RFPortJointPageAlready RFPortJointPageToken
 RFPortJointTokenLaw RFPortJointTokenStep.
From NutFixed Require Import RFPortObservation CSRPortIFUWalkSilent CSRPortIFUWalkHold.
From NutProof Require Import LoRunPrefixSamples.
Module RFJointWalkRegisters.
Import CheckerWiring CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Lemma stores : forall xs states,
 ProtocolRun.execute choices start xs states ->
 exists past, RFObservation.logged choices start xs states past.
Proof.
 elim/last_ind=>[|xs i IH] states Trace.
 - change (Some start=Some states) in Trace. injection Trace as Eq. subst states.
   exists [::]. constructor.
 - have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i states Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have [past Log]:=IH _ Earlier.
   exists (lane_store v::past). econstructor;[exact Log|exact Eval|exact (view_root v)].
Qed.
Theorem actual:
 forall xs rest before j prev (v:edge_view choices (F.Cycle (size xs)) before j prev)
 phase i states (w:edge_view choices phase prev i states),
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++j::rest -> ProtocolRun.execute choices start xs before ->
 is_zero (Store.acc 1297%num (lane_store v))=true -> Store.acc 8367%num (lane_store v)=from_nat 3 1 ->
 Store.acc 80464%num (lane_store v)=[::false] ->
 Store.acc 80187%num (lane_store v)=[::false] -> Store.acc 80186%num (lane_store v)=[::false] ->
 Store.acc 76599%num (lane_store w)=C.fit (Fuint 64) (Store.acc 76599%num (lane_store v)) /\
 Store.acc 76658%num (lane_store w)=C.fit (Fuint 2) (Store.acc 76658%num (lane_store v)).
Proof.
 move=> xs rest before j prev v phase i states w Split Exec Warm Unit PF LD ST.
 have [past Log]:=stores xs before Exec.
 have Clear:=CSRPortIFUWalkSilent.CSRPortIFUWalkSilent.quiet choices _ start xs before past Init Log _ _ _ v Unit PF LD ST.
 exact (CSRPortIFUWalkHold.CSRPortIFUWalkHold.hold v w Warm Unit Clear).
Qed.
End Prefix.
Print Assumptions actual.
End RFJointWalkRegisters.
