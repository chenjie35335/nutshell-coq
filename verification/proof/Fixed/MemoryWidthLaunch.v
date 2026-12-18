From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts ValueFlowCertificates LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerWiring
 ActualEdgeSnapshot ForwardNodes LSURequestCaptureSlim LSUIdleHistory
 RFPortJointNoAGates RFPortJointClockPins RFPortJointLaunch RFPortJointReadCommand.
Module MemoryWidthLaunch.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes RFJointNoAGates RFJointReadCommand
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples.
Definition silent word:=[::(99%num,(Fuint 4,word));(105%num,(Fuint 1,[::false]))].
Lemma no_report:all (fun w=>
 let table:=V.run_value_flow (silent w) selected in
 V.check_value_target 1835%num [::false] table && V.check_value_target 1852%num [::false] table) (words 4).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition sent s:=~~is_zero (Store.acc 1835%num s) || ~~is_zero (Store.acc 1852%num s).
Lemma valid {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in sent s -> Store.acc 80196%num s=[::true].
Proof.
 move=> s On.
 have Size:size (Store.acc 80196%num s)= 1.
 { unfold s. by rewrite (path_value snap _ _ _ _ LSURequestCaptureSlim.request_path) T.fit_uint_low size_low. }
 have [b B]:=RFJointClockPins.bit _ Size. destruct b;first exact B.
 have W:size (Store.acc 99%num s)= 4.
 { unfold s. by rewrite (path_value snap _ _ _ _ p99) T.fit_uint_low size_low. }
 have Facts:V.frontier_facts te s (silent (Store.acc 99%num s)).
 { constructor;first exact (conj (wire snap _ _ t99) Logic.eq_refl).
   constructor;last constructor. split;first exact (wire snap _ _ t105).
   unfold s in B |- *. by rewrite (path_value snap _ _ _ _ p105) B. }
 have /andP[Read Write]:=elimT allP no_report _ (listed _ _ W).
 have Eq:=equations snap _ checked.
 have A:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Read.
 have D:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Write.
 rewrite /sent A D in On. discriminate On.
Qed.
Theorem launched choices inputs start xs rest previous sample states
 (v:edge_view choices (F.Cycle (size xs)) previous sample states):
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=cat xs rest -> ProtocolRun.execute choices start xs previous ->
 sent (lane_store v) ->
 is_zero (Store.acc 8409%num (lane_store v))=false /\
 Store.acc 8367%num (lane_store v)=from_nat 3 1.
Proof.
 move=> Init Along Split Trace Report.
 have S:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Split Trace.
 have [Input _]:=LSURequestCaptureSlim.source _ _ _ _ _ _ _ _ v Init Trace (valid S Report).
 exact (RFJointLaunch.accepted S Idle Input).
Qed.
Print Assumptions launched.
End MemoryWidthLaunch.
