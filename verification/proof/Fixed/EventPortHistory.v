From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import UpdatedStatic TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortPriority.
Module EventPortHistory.
Import ActualFlatEdgeView ActualRegisterLane ProtocolRun LoRunPrefixSamples.LoRunPrefixSamples
 CheckerRows.CheckerRows EventPortPriority.EventPortPriority.
Lemma master : chain S.table S.base regs 1 76042%num 2%num [::23538;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp.
Lemma reset {choices phase previous sample states} (view:edge_view choices phase previous sample states) b :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.lookup 2%num sample = Some [::b] -> Store.acc 76042%num (lane_store view)=[::b].
Proof.
 move=> Eval Lookup.
 have Valid := successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::b] Lookup) in Top.
 unfold lane_store in Top. by rewrite /lane_store (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ master) Top;destruct b.
Qed.
(* Extra conditions are local to individual payload fields. The reference
   exception decision is checked at retirement and the DUT exception vector
   at execution, two samples earlier. *)
Definition scope choices f start (issue:Store.t->Prop) (report:fault->Store.t->Prop) phase states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => forall state te, S.snapshot choices (F.Cycle k) states state te ->
  let s:=C.current_values state in
   (k = start -> V.frontier_facts te s (input f) /\ (raised f -> issue s)) /\
   (k = start.+2 -> is_zero (Store.acc 11610%num s)=false /\
      ~~is_zero (Store.acc 19315%num s)=raised f /\ (raised f -> report f s))
 end.
Definition supported choices inputs issue report :=
 exists f start, 0<start /\ R.input_count inputs=start.+3 /\
 P.assumptions_along generated_lo_circuit choices inputs (scope choices f start issue report).
Fixpoint history choices (sc:F.formal_phase->C.circuit_state->Prop) n states :=
 match n with
 | 0 => True
 | k.+1 => exists prev sample (v:edge_view choices (F.Cycle k) prev sample states),
    sc (F.Cycle k) states /\ Store.acc 76042%num (lane_store v)=[:: k==0] /\ history choices sc k prev
 end.
Theorem replay choices inputs result sc :
 generated_lo_run choices inputs=Some result ->
 P.assumptions_along generated_lo_circuit choices inputs sc ->
 history choices sc (R.input_count inputs) (C.final_state result).
Proof.
 move=> Run Along. refine (PCPortCursor.PCPortCursor.run choices inputs result sc (history choices sc) _ _ Run Along).
 - by move=> sample states Init.
 - move=> k prev sample states Bound Prior Lookup Eval Legal.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   exists prev,sample,v. exact (conj Legal (conj (reset v _ Eval Lookup) Prior)).
Qed.
Theorem window choices inputs result issue report :
 generated_lo_run choices inputs=Some result -> supported choices inputs issue report ->
 exists f k older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle k) older i0 s0)
 (w:edge_view choices (F.Cycle k.+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle k.+2) s1 i2 (C.final_state result)),
 V.frontier_facts (view_types v) (lane_store v) (input f) /\
 is_zero (Store.acc 76042%num (lane_store v))=true /\
 is_zero (Store.acc 76042%num (lane_store w))=true /\
 is_zero (Store.acc 11610%num (lane_store u))=false /\
 ~~is_zero (Store.acc 19315%num (lane_store u))=raised f /\
 (raised f -> issue (lane_store v)) /\ (raised f -> report f (lane_store u)).
Proof.
 move=> Run [f [k [After [Count Along]]]].
 have Hist:=replay choices inputs result _ Run Along. rewrite Count in Hist.
 have [s1 [i2 [u [Last [_ Prev]]]]]:=Hist.
 have [s0 [i1 [w [_ [Rw Old]]]]]:=Prev.
 have [older [i0 [v [First [Rv _]]]]]:=Old.
 have [Front Req]:=proj1 (First _ _ (PCPortRegisters.PCPortRegisters.snap v)) Logic.eq_refl.
 have [Active [Trap Resp]]:=proj2 (Last _ _ (PCPortRegisters.PCPortRegisters.snap u)) Logic.eq_refl.
 exists f,k,older,i0,s0,i1,s1,i2,v,w,u. split; first exact Front.
 have NZ : k != 0 by rewrite -lt0n. split;first by rewrite Rv (negbTE NZ).
 split;first by rewrite Rw. exact (conj Active (conj Trap (conj Req Resp))).
Qed.
End EventPortHistory.
