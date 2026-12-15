From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require IMCPCJointHeadInterface.
Module IMCPCNetHeadView.





Definition scrub expected(c:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell:=
 if NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c==low 39 expected then
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c)(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_stage c)[::] else c.
Definition head_cells expected(cells:seq NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):seq NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell:=
 match cells with[::]=>[::]|c::_=>[::scrub expected c]end.
Lemma scrub_pc expected c:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(scrub expected c)=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c.
Proof. rewrite/scrub. by case:(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c==low 39 expected). Qed.
Lemma scrub_stage expected c:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_stage(scrub expected c)=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_stage c.
Proof. rewrite/scrub. by case:(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c==low 39 expected). Qed.
Lemma scrub_owner expected c:NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner(scrub expected c)=NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner c.
Proof. by rewrite/NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner scrub_stage. Qed.
Lemma scrub_head expected c:
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 expected \/NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.bad_cause c ->
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc(scrub expected c)=low 39 expected \/NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.bad_cause(scrub expected c).
Proof.
 move=>Head. case Equal:(NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c==low 39 expected).
 - left. rewrite scrub_pc. exact/eqP.
 - rewrite/scrub Equal. exact Head.
Qed.
Definition view_of choices initial whole current(state:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial whole current):NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial whole current.
Proof.
 refine {|NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state;NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.actual_effect_replay:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.actual_effect_replay _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells:=head_cells(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state)(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ state)|}.
 - move=>owner WB. have[c[rest[Shape[Stage PC]]]]:=NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.writeback_source _ _ _ _ state owner WB.
   exists(scrub(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state)c),[::]. split;first by rewrite/head_cells Shape.
   split;[by rewrite scrub_stage|by rewrite scrub_pc].
 - move=>Clear c rest Shape.
   case Cells:(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ state)=>[|original tail]in Shape;first discriminate Shape.
   change([::scrub(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state)original]=c::rest)in Shape.
   inversion Shape;subst c rest.
   exact(scrub_head _ _ (NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.captured_head _ _ _ _ state Clear original tail Cells)).
Defined.
(* Internal consumer only: actual receipt/route analysis must establish this
   head-good premise. It is not an execution-domain assumption. *)
Theorem compatible_from_observed_head choices initial whole current(state:NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial whole current):
 (forall original tail owner,NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ state=original::tail ->
  NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_owner original=Some owner ->NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial whole current owner ->
  NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc original=low 39(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state)) ->
 forall c,List.In c(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _(view_of choices initial whole current state)) ->
 NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.observed_raw_compatibility choices initial whole current c.
Proof.
 move=>Good c Member. change(List.In c(head_cells(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected _ _ _ _ state)(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ state)))in Member.
 case Cells:(NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells _ _ _ _ state)=>[|original tail]in Member;first contradiction.
 destruct Member as[Same|Empty];last contradiction. subst c.
 move=>owner Owner Observed cause InCause.
 rewrite scrub_owner in Owner.
 have PC:=Good original tail owner Cells Owner Observed.
 rewrite/scrub PC eqxx /= in InCause. contradiction.
Qed.
Print Assumptions view_of.
Print Assumptions compatible_from_observed_head.
End IMCPCNetHeadView.
