From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionOverallRun.
Module IMCExceptionFailureSites.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionObservedRun.IMCExceptionObservedRun.
Import IMCExceptionSavedEndpoints.IMCExceptionSavedEndpoints.
Import IMCExceptionOverallRun.IMCExceptionOverallRun.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionAccessSite.IMCExceptionAccessSite.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceFaultAddress.IMCExceptionReferenceFaultAddress.
Local Opaque lo_module_0_stmts TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module Store.acc.

(* A local site is a candidate explanation. Its existence need not imply
   that a later observation is enabled or that any assertion is false. *)
Definition event_site {choices} (ex after:point choices) :=
 access_site ex \/ compressed_misalignment (wires ex) (wires after) \/
 omitted_word (Store.acc 9773%num(wires after)).
Definition high_address (s:Store.t) :=
 let a:=effective s in high 25 a<>(if is_zero(extract 38 38 a)then zeros 25 else ones 25).
Definition trap_site {choices} (ex after:point choices) :=
 access_site ex \/
 (exists i,memory i /\ selected_fault (wires after) i /\ high_address (wires after)).

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (samples:seq(VarOrder.T*seq bits)).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let last:=Nat.pred(LoFormalCircuit.LoFormalCircuit.input_count samples).
Definition witnessed (site:point choices->point choices->Prop) :=
 exists initial ex before after records, initialized choices samples initial /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole ex records /\
 edge choices samples initial ex before /\ edge choices samples initial before after /\
 invariant choices initial whole before /\ is_zero(Store.acc 9772%num(wires after))=false /\
 site ex after /\ Nat.le (cycle choices after) last.

Lemma at_event : unresolved choices samples -> witnessed event_site.
Proof.
 move=>[start [ex [before [after [records [Init [Run [A [B [Past [_ [Valid [Event Bound]]]]]]]]]]]]].
 exists start,ex,before,after,records. split;first exact Init. split;first exact Run.
 split;first exact A. split;first exact B. split;first exact Past. split;first exact Valid.
 split;last exact Bound. destruct Event as [[_ [_ [Access|Mis]]]|[_ [Omitted _]]].
 - by left.
 - right. by left.
 - right. by right.
Qed.
Lemma at_trap : unresolved_fields choices samples -> witnessed trap_site.
Proof.
 move=>[start [ex [before [after [records [i [Init [Run [A [B [Past [_ [_ [Row [Problem Bound]]]]]]]]]]]]]]].
 exists start,ex,before,after,records. split;first exact Init. split;first exact Run.
 split;first exact A. split;first exact B. split;first exact Past.
 split;first exact(proj1(IMCExceptionReferenceWord.IMCExceptionReferenceWord.selected_raw
    (actual choices after) i (proj1 Row))). split;last exact Bound.
 destruct Problem as [[Site _]|[Mem Different]];first by left.
 right. exists i. split;first exact Mem. split;first exact Row.
 move=>High. apply Different. split;last exact High. by rewrite /effective size_low.
Qed.

(* The only hypotheses are the original generated run and the inherited
   IMC execution and observation conditions. Both witness classes remain
   conclusions, so a trap or a high address may occur anywhere. *)
Theorem locate result :
 generated_lo_run choices samples=Some result -> conditions choices samples ->
 let phase:=LoFormalCircuit.LoFormalCircuit.observation_phase samples in
 let st:=LoCircuit.LoCircuit.final_state result in
 lo_assert_backend_wbu_checker_assert_74_23 choices phase st /\
 lo_assert_backend_wbu_checker_assert_58_39 choices phase st /\
 ((outcomes choices samples phase st /\ (five choices phase st \/ witnessed trap_site)) \/
  witnessed event_site).
Proof.
 move=>Run Domain phase st.
 have [Status [Masked [Agreed|Gap]]]:=alternatives choices samples result Run Domain.
 - split;first exact Status. split;first exact Masked. left.
   destruct Agreed as [Forty [Five|Gap]].
   + exact(conj Forty (or_introl Five)).
   + exact(conj Forty (or_intror (at_trap Gap))).
 - exact(conj Status (conj Masked (or_intror (at_event Gap)))).
Qed.
End Run.
End IMCExceptionFailureSites.
