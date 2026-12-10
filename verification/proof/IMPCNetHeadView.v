From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMPCJointHeadInterface.
Module IMPCNetHeadView.
Module H:=IMPCJointHeadInterface.IMPCJointHeadInterface.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module A:=ActualRegisterLane.ActualRegisterLane.
Definition scrub expected(c:J.cell):J.cell:=
 if J.cell_pc c==low 39 expected then
 J.CFCell(J.capture_id c)(J.capture_store c)(J.cell_stage c)[::] else c.
Definition head_cells expected(cells:seq J.cell):seq J.cell:=
 match cells with[::]=>[::]|c::_=>[::scrub expected c]end.
Lemma scrub_pc expected c:J.cell_pc(scrub expected c)=J.cell_pc c.
Proof. rewrite/scrub. by case:(J.cell_pc c==low 39 expected). Qed.
Lemma scrub_stage expected c:J.cell_stage(scrub expected c)=J.cell_stage c.
Proof. rewrite/scrub. by case:(J.cell_pc c==low 39 expected). Qed.
Lemma scrub_owner expected c:J.cell_owner(scrub expected c)=J.cell_owner c.
Proof. by rewrite/J.cell_owner scrub_stage. Qed.
Lemma scrub_head expected c:
 J.cell_pc c=low 39 expected \/J.bad_cause c ->
 J.cell_pc(scrub expected c)=low 39 expected \/J.bad_cause(scrub expected c).
Proof.
 move=>Head. case Equal:(J.cell_pc c==low 39 expected).
 - left. rewrite scrub_pc. exact/eqP.
 - rewrite/scrub Equal. exact Head.
Qed.
Definition view_of choices initial whole current(state:H.view choices initial whole current):H.view choices initial whole current.
Proof.
 refine {|H.expected:=H.expected _ _ _ _ state;H.last_retired:=H.last_retired _ _ _ _ state;
 H.actual_effect_replay:=H.actual_effect_replay _ _ _ _ state;
 H.expected_reference:=H.expected_reference _ _ _ _ state;
 H.cells:=head_cells(H.expected _ _ _ _ state)(H.cells _ _ _ _ state)|}.
 - move=>owner WB. have[c[rest[Shape[Stage PC]]]]:=H.writeback_source _ _ _ _ state owner WB.
   exists(scrub(H.expected _ _ _ _ state)c),[::]. split;first by rewrite/head_cells Shape.
   split;[by rewrite scrub_stage|by rewrite scrub_pc].
 - move=>Clear c rest Shape.
   case Cells:(H.cells _ _ _ _ state)=>[|original tail]in Shape;first discriminate Shape.
   change([::scrub(H.expected _ _ _ _ state)original]=c::rest)in Shape.
   inversion Shape;subst c rest.
   exact(scrub_head _ _ (H.captured_head _ _ _ _ state Clear original tail Cells)).
Defined.
(* Internal consumer only: actual receipt/route analysis must establish this
   head-good premise. It is not an execution-domain assumption. *)
Theorem compatible_from_observed_head choices initial whole current(state:H.view choices initial whole current):
 (forall original tail owner,H.cells _ _ _ _ state=original::tail ->
  J.cell_owner original=Some owner ->J.wb_observed choices initial whole current owner ->
  J.cell_pc original=low 39(H.expected _ _ _ _ state)) ->
 forall c,List.In c(H.cells _ _ _ _(view_of choices initial whole current state)) ->
 J.observed_raw_compatibility choices initial whole current c.
Proof.
 move=>Good c Member. change(List.In c(head_cells(H.expected _ _ _ _ state)(H.cells _ _ _ _ state)))in Member.
 case Cells:(H.cells _ _ _ _ state)=>[|original tail]in Member;first contradiction.
 destruct Member as[Same|Empty];last contradiction. subst c.
 move=>owner Owner Observed cause InCause.
 rewrite scrub_owner in Owner.
 have PC:=Good original tail owner Cells Owner Observed.
 rewrite/scrub PC eqxx /= in InCause. contradiction.
Qed.
Print Assumptions view_of.
Print Assumptions compatible_from_observed_head.
End IMPCNetHeadView.
