From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require Import RFPortJointTrapVisible CSRPortTrapPulse MemoryDataRequest EventPortSources.
Module EventReplayLastCause.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation irq:=CSRPortTrapPulse.CSRPortTrapPulse.irq.
Definition upper (word:bits):=nth false (norm word) 63.
Lemma sync_code m:upper (code (cause m))=false.
Proof. unfold cause. split_priority m. Qed.
Lemma irq_code r:upper (run_binop Bor 64 4 (zeros 63++[::true]) (C.fit (Fuint 4) r))=true.
Proof.
 rewrite fit_uint_low.
 have W:size (NBitsDef.low 4 r)=4 by rewrite size_low.
 move:W. generalize (NBitsDef.low 4 r).
 move=> [|a [|b [|c [|d [|e tl]]]]];try discriminate.
 by destruct a,b,c,d.
Qed.
Section DUT.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma wire_irq:Store.acc 77856%num s=[::irq s].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortTrapPulse.CSRPortTrapPulse.member lo_module_0_stmt_20744 ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc 77856%num s=C.fit (Fuint 1) [::irq s]) in V.
 by rewrite V;case:(irq s).
Qed.
Theorem irq_upper m:Store.acc 78466%num s=vector m ->upper (interrupt_or_code s)=irq s.
Proof.
 move=> Bits. have V:=wire_irq.
 case On:(irq s) in V |- *;last first.
 { have [L R0]:=CSRPortCauseInput.CSRPortCauseInput.actual snap m Bits V.
   by rewrite /interrupt_or_code L R0 (extends m) sync_code. }
 have [Ty Priority]:=priority snap m Bits.
 have [T1 T4]:=CSRPortCauseInput.CSRPortCauseInput.widths snap.
 have [_ Left]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortCauseInput.CSRPortCauseInput.member lo_module_0_stmt_20836 ltac:(by left))) Logic.eq_refl.
 have [_ Right]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortCauseInput.CSRPortCauseInput.member lo_module_0_stmt_20837 ltac:(right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in Left. cbn [L.type_of_fexpr] in Left.
 rewrite T1 V in Left.
 change (Store.acc 78463%num s=zeros 63++[::true]) in Left.
 rewrite value_mux !value_ref in Right. cbn [L.type_of_fexpr] in Right.
 rewrite T4 Ty V in Right.
 change (Store.acc 78462%num s=C.fit (Fuint 4) (zext 0 (Store.acc 77853%num s))) in Right.
 by rewrite /interrupt_or_code Left Right irq_code.
Qed.
End DUT.
Theorem visible {choices ph0 state0 st0 env0 ph1 state1 st1 env1}
 (v:S.snapshot choices ph0 state0 st0 env0) (w:S.snapshot choices ph1 state1 st1 env1)
 sup inputs result initial stores st m:
 let x:=C.current_values st0 in let y:=C.current_values st1 in
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some st ->
 CheckerRows.CheckerRows.enabled (line (slot sup)) choices (R.observation_phase inputs) st ->
 last_d (slot sup) stores x -> origin sup x ->
 last_r (slot sup) stores y -> target sup y ->
 Store.acc 78466%num x=vector m ->
 (CheckerRows.CheckerRows.property (line (slot sup)) choices (R.observation_phase inputs) (C.final_state result)
  <-> irq x=false /\ cause m=cause (EventPortSources.EventPortSources.physical y)).
Proof.
 move=> x y Run Init Log Root On HD D HR Ref Bits.
 have Flags:=EventPortSources.EventPortSources.actual_flags w.
 have T:=terminal (slot sup) choices inputs result initial stores st x y _ _
    Run Init Log Root On HD (proj1 D) (writes _ _ D) HR (captures _ _ Ref).
 have [_ W]:=EventPortReferenceVector.EventPortReferenceVector.priority w _ Flags.
 have B:upper (exception_code y)=false.
 { rewrite /exception_code /y W. exact (sync_code (EventPortSources.EventPortSources.physical y)). }
 have Eq:irq x=false -> Store.acc 77856%num x=[::false].
 { move=> Clear. exact (Logic.eq_trans (wire_irq v) (f_equal (fun k=>[::k]) Clear)). }
 split.
 - move=> Check.
   have Clear:irq x=false.
   { rewrite -(irq_upper v m Bits). unfold upper. rewrite (proj1 T Check). exact B. }
   exact (conj Clear (proj1 (priorities v w sup inputs result initial stores st m _ Run Init Log Root On HD D HR Ref Bits (Eq Clear) Flags) Check)).
 move=> [Clear Match].
 exact (proj2 (priorities v w sup inputs result initial stores st m _ Run Init Log Root On HD D HR Ref Bits (Eq Clear) Flags) Match).
Qed.
Print Assumptions visible.
End EventReplayLastCause.
