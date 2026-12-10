From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaLagNextRelation MisaImmediateOwnerFromJoint MisaSameOwnerImmediateUpdates MisaReferenceOwnerLedger MisaReferenceActualChoice MisaActualNoChangeCompatibility MisaReferenceClockEffects MisaRegisterStep MisaResetOverwriteAnchors MisaCompatibilityMasks CSRResetBubbles ReferenceMisaReadMath ParameterizedRFTransitionCone.
Module MisaImmediateLagStep.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module J:=MisaImmediateOwnerFromJoint.MisaImmediateOwnerFromJoint.
Module U:=MisaSameOwnerImmediateUpdates.MisaSameOwnerImmediateUpdates.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module N:=MisaActualNoChangeCompatibility.MisaActualNoChangeCompatibility.
Module K:=MisaCompatibilityMasks.MisaCompatibilityMasks.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition neutral64 kind inactive old operand:Prop:=
 if inactive then match kind with
 |U.Write=>old=operand|U.SetBits=>andB operand(invB old)=zeros 64|U.ClearBits=>andB old operand=zeros 64 end else True.
Lemma paired64_iff kind inactive old operand:size old = 64 ->size operand = 64 ->
 ((if inactive then old else U.update kind old operand)=U.update kind old operand <->neutral64 kind inactive old operand).
Proof.
 move=>WO WS. destruct kind;destruct inactive;cbn[U.update neutral64].
 - reflexivity.
 - split;move=>_;[exact Logic.I|reflexivity].
 - have Mask:=K.rmw_hold_mask true old operand WO WS. split.
   + move=>Equal. exact(proj1 Mask(Logic.eq_sym Equal)).
   + move=>Neutral. exact(Logic.eq_sym(proj2 Mask Neutral)).
 - split;move=>_;[exact Logic.I|reflexivity].
 - have Mask:=K.rmw_hold_mask false old operand WO WS. split.
   + move=>Equal. exact(proj1 Mask(Logic.eq_sym Equal)).
   + move=>Neutral. exact(Logic.eq_sym(proj2 Mask Neutral)).
 - split;move=>_;[exact Logic.I|reflexivity].
Qed.
(* Genuine semantic induction step. IH is the preceding next-state relation,
   with Initial/reset bases proved separately; it is not an environment cut.
   Currentreset is an unconditional recovery branch. Both reachable modes and
   every DUTsuppressed-write case retain exact local mask compatibility. *)
Theorem actual_immediate_step choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events
 (before:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (current:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)kind:
 Q.history choices k s0 tokens origin dut_events ref_events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 S.choice_10205(A.lane_store current)=Some(U.operation kind) ->R.relation before middle ->
 exists zimm,size zimm = 5 /\Store.acc 21679%num(A.lane_store current)=zimm /\
 (R.relation middle current <->
  if is_zero(Store.acc 41544%num(A.lane_store current))then
   if Store.acc 14551%num(A.lane_store current)==from_nat 8 64 then
    neutral64 kind(is_zero(Store.acc 43903%num(A.lane_store before)))(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)))(zext 59 zimm)
   else J.neutral kind(is_zero(Store.acc 43903%num(A.lane_store before)))(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)))(zext 59 zimm)
  else True).
Proof.
 move=>History EvalMiddle EvalCurrent Selected IH.
 have[owner[zimm[Slot[Width[Index[Modes[Older[Dut[Ref ZeroCompatible]]]]]]]]]:=
 J.actual_immediate_interface choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events before middle current kind History EvalMiddle EvalCurrent Selected.
 have[Pattern[Valid Fields]]:=U.selected_fields current kind Selected.
 have[BeforeClear MiddleClear]:=CSRResetBubbles.CSRResetBubbles.valid_requires_two_clear_resets choices _ _ _ _ _ _ _ _ _ _ before middle current Valid.
 have Old:=R.prior_relation_old choices _ _ _ _ _ _ _ _ _ _ before middle current IH BeforeClear MiddleClear.
 have RefOld:Store.acc 14662%num(A.lane_store current)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)).
 { by rewrite(MisaReferenceClockEffects.MisaReferenceClockEffects.actual_old current)Old P.fit_idempotent. }
 have OldWidth:size(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before))) = 64 by rewrite P.fit_uint_low size_low.
 have OperandWidth:size(zext 59 zimm) = 64 by rewrite size_zext Width.
 have Equality:
 (Store.acc 41911%num(C.next_registers(V.view_state before))=Store.acc 9848%num(A.lane_store current) <->
  if Store.acc 14551%num(A.lane_store current)==from_nat 8 64 then
   neutral64 kind(is_zero(Store.acc 43903%num(A.lane_store before)))(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)))(zext 59 zimm)
  else J.neutral kind(is_zero(Store.acc 43903%num(A.lane_store before)))(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)))(zext 59 zimm)).
 { destruct Modes as[Zero|Full].
   - rewrite Zero. exact(ZeroCompatible Zero).
   - rewrite Full.
     have Read:N.read_old(A.lane_store current)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store before)).
     { by rewrite /N.read_old Full /ReferenceMisaReadMath.ReferenceMisaReadMath.read_value RefOld. }
     rewrite Dut Ref Read !(P.fit_at_width _ _(J.update_width kind _ _ OldWidth OperandWidth)).
     exact(paired64_iff kind _ _ _ OldWidth OperandWidth). }
 have DutWidth:size(Store.acc 41911%num(C.next_registers(V.view_state before))) = 64 by rewrite MisaRegisterStep.MisaRegisterStep.misa_dut_next P.fit_uint_low size_low.
 have Relation:
 (R.relation middle current <->if is_zero(Store.acc 41544%num(A.lane_store current))then
  Store.acc 41911%num(C.next_registers(V.view_state before))=Store.acc 9848%num(A.lane_store current)else True).
 { unfold R.relation,R.expected.
   rewrite(R.reference_next_output current)MiddleClear
    (MisaResetOverwriteAnchors.MisaResetOverwriteAnchors.adjacent_dut choices _ _ _ _ _ _ _ before middle)(P.fit_at_width _ _ DutWidth).
   case Reset:(is_zero(Store.acc 41544%num(A.lane_store current))).
   - split;move=>Equal;exact(Logic.eq_sym Equal).
   - split;move=>_;[exact Logic.I|reflexivity]. }
 exists zimm. split;first exact Width. split;first exact Index.
 case Reset:(is_zero(Store.acc 41544%num(A.lane_store current)))in Relation|-*.
 - split.
   + move=>Next. exact(proj1 Equality(proj1 Relation Next)).
   + move=>Compatible. exact(proj2 Relation(proj2 Equality Compatible)).
 - exact Relation.
Qed.
Print Assumptions actual_immediate_step.
End MisaImmediateLagStep.
