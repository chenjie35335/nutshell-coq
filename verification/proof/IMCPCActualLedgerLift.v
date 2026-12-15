From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCNoCaptureSpan IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger.
From NutProof Require IMCPCActualCausalRoutes.
Module IMCPCActualLedgerLift.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
























Lemma pending_lift choices initial whole current expected cursor cause:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending choices initial whole current expected cursor cause ->NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected cursor cause.
Proof.
 move=>[parent[first[e[a[cs[Born[Quiet[Member[Expected Cursor]]]]]]]]].
 exists parent,first,e,a,cs. split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Member(conj Expected Cursor))).
Qed.
Lemma cell_lift choices initial whole expected c cause:
 NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.cell_fact choices initial whole expected c cause ->NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.cell_fact choices initial whole expected c cause.
Proof.
 move=>[parent[first[child[records[e[a[cs[Born[Quiet[Run[Capture[Id[Store[Member[Expected PC]]]]]]]]]]]]]]].
 exists parent,first,child,records,e,a,cs.
 split;first exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.legacy choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Run(conj Capture(conj Id(conj Store(conj Member(conj Expected PC))))))).
Qed.
Lemma chain_lift choices initial whole current expected cells cursor debts:
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.instance choices initial whole current)expected cells cursor debts ->
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells_from(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected cells cursor debts.
Proof.
 elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Good|[[cause[Member[Bad Explains]]]|Blocked]].
   + by left.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(pending_lift choices initial whole current expected cursor cause Explains).
   + right;right. exact(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.redirect_blocked choices initial whole current expected cursor Blocked).
 - move=>[Head Tail]. split;last exact(IH _ Tail).
   destruct Head as[Good|[cause[Member[Bad Explains]]]];first by left.
   right. exists cause. split;first exact Member. split;first exact Bad.
   exact(cell_lift choices initial whole expected c cause Explains).
Qed.
Theorem joint_lift choices initial whole current(state:NutProof.IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(NutProof.IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.instance choices initial whole current)):
 NutProof.IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(NutProof.IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current).
Proof.
 refine {|NutProof.IMCPCJointSchema.IMCPCJointSchema.expected:=NutProof.IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.last_retired:=NutProof.IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay:=NutProof.IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.expected_reference:=NutProof.IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cache:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.relay:=NutProof.IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_q:=NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_seed:=NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.pending:=NutProof.IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_history:=NutProof.IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.owners:=NutProof.IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.front_entry:=NutProof.IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.front_last:=NutProof.IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.front_origins:=NutProof.IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.front_items:=NutProof.IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.front_sources:=NutProof.IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.frontend_history:=NutProof.IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cells:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.live_complete:=NutProof.IMCPCJointSchema.IMCPCJointSchema.live_complete _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.live_sources:=NutProof.IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.live_order:=NutProof.IMCPCJointSchema.IMCPCJointSchema.live_order _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.writeback_source:=NutProof.IMCPCJointSchema.IMCPCJointSchema.writeback_source _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.execute_source:=NutProof.IMCPCJointSchema.IMCPCJointSchema.execute_source _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor_source:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ state;
 NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor_causes:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ state|}.
 - move=>c Member cause InCause. have[expected Fact]:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cell_causes_actual _ _ _ _ _ state c Member cause InCause.
   exists expected. exact(cell_lift choices initial whole expected c cause Fact).
 - move=>cause Member. have[expected[cursor Fact]]:=NutProof.IMCPCJointSchema.IMCPCJointSchema.cursor_causes_actual _ _ _ _ _ state cause Member.
   exists expected,cursor. exact(pending_lift choices initial whole current expected cursor cause Fact).
 - move=>Clear. exact(chain_lift choices initial whole current _ _ _ _(NutProof.IMCPCJointSchema.IMCPCJointSchema.captured_pc_chain _ _ _ _ _ state Clear)).
Defined.
Print Assumptions joint_lift.
End IMCPCActualLedgerLift.
