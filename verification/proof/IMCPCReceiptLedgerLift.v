From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
From NutProof Require IMCPCGeneratedCausalLedger.
From NutProof Require IMCPCActualCausalRoutes.
From NutProof Require IMCPCReceiptCausalProvenance.
Module IMCPCReceiptLedgerLift.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Lemma pending_lift choices initial whole current expected cursor cause:
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending choices initial whole current expected cursor cause ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending choices initial whole current expected cursor cause.
Proof.
 move=>[parent[first[e[a[cs[Born[Quiet[Member[Expected Cursor]]]]]]]]].
 exists parent,first,e,a,cs. split;first exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.physical choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Member(conj Expected Cursor))).
Qed.
Lemma cell_lift choices initial whole expected c cause:
 IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.cell_fact choices initial whole expected c cause ->IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.cell_fact choices initial whole expected c cause.
Proof.
 move=>[parent[first[child[records[e[a[cs[Born[Quiet[Run[Capture[Id[Store[Member[Expected PC]]]]]]]]]]]]]]].
 exists parent,first,child,records,e,a,cs.
 split;first exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.physical choices initial whole parent first e a cs Born).
 exact(conj Quiet(conj Run(conj Capture(conj Id(conj Store(conj Member(conj Expected PC))))))).
Qed.
Lemma chain_lift choices initial whole current expected cells cursor debts:
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected cells cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current)expected cells cursor debts.
Proof.
 elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Good|[[cause[Member[Bad Explains]]]|Blocked]].
   + by left.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(pending_lift choices initial whole current expected cursor cause Explains).
   + right;right. exact Blocked.
 - move=>[Head Tail]. split;last exact(IH _ Tail).
   destruct Head as[Good|[cause[Member[Bad Explains]]]];first by left.
   right. exists cause. split;first exact Member. split;first exact Bad.
   exact(cell_lift choices initial whole expected c cause Explains).
Qed.
Theorem joint_lift choices initial whole current(state:IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)):
 IMCPCJointSchema.IMCPCJointSchema.joint choices initial whole current(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current).
Proof.
 refine {|IMCPCJointSchema.IMCPCJointSchema.expected:=IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.last_retired:=IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay:=IMCPCJointSchema.IMCPCJointSchema.actual_effect_replay _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.expected_reference:=IMCPCJointSchema.IMCPCJointSchema.expected_reference _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.cache:=IMCPCJointSchema.IMCPCJointSchema.cache _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.relay:=IMCPCJointSchema.IMCPCJointSchema.relay _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.physical_q:=IMCPCJointSchema.IMCPCJointSchema.physical_q _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.physical_seed:=IMCPCJointSchema.IMCPCJointSchema.physical_seed _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.pending:=IMCPCJointSchema.IMCPCJointSchema.pending _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.physical_history:=IMCPCJointSchema.IMCPCJointSchema.physical_history _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.owners:=IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.front_entry:=IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.front_last:=IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.front_origins:=IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.front_items:=IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.front_sources:=IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.frontend_history:=IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.cells:=IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.cursor:=IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.live_complete:=IMCPCJointSchema.IMCPCJointSchema.live_complete _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.live_sources:=IMCPCJointSchema.IMCPCJointSchema.live_sources _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.live_order:=IMCPCJointSchema.IMCPCJointSchema.live_order _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.writeback_source:=IMCPCJointSchema.IMCPCJointSchema.writeback_source _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.execute_source:=IMCPCJointSchema.IMCPCJointSchema.execute_source _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.cursor_source:=IMCPCJointSchema.IMCPCJointSchema.cursor_source _ _ _ _ _ state;
 IMCPCJointSchema.IMCPCJointSchema.cursor_causes:=IMCPCJointSchema.IMCPCJointSchema.cursor_causes _ _ _ _ _ state|}.
 - move=>c Member cause InCause. have[expected Fact]:=IMCPCJointSchema.IMCPCJointSchema.cell_causes_actual _ _ _ _ _ state c Member cause InCause.
   exists expected. exact(cell_lift choices initial whole expected c cause Fact).
 - move=>cause Member. have[expected[cursor Fact]]:=IMCPCJointSchema.IMCPCJointSchema.cursor_causes_actual _ _ _ _ _ state cause Member.
   exists expected,cursor. exact(pending_lift choices initial whole current expected cursor cause Fact).
 - move=>Clear. exact(chain_lift choices initial whole current _ _ _ _(IMCPCJointSchema.IMCPCJointSchema.captured_pc_chain _ _ _ _ _ state Clear)).
Defined.
End IMCPCReceiptLedgerLift.
