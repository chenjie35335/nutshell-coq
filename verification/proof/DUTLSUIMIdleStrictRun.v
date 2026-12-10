From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import FrontendIMNonAtomicOpcode FrontendIMStrictJointRun FrontendIMInstructionDomain DUTPMPIMStrictRun ReferenceRFEventReads EXFunctionHistoryRaw EXTokenHistoryValidity DUTLSUInputOwner EXValidFields EXValidBindings DUTLSUInputFUClass EXLSUNonAtomicFunction SevenBitProjection DUTLSUConditionalIdleEdge DUTLSUStateInitialization LoadSynchronizedReceiptExecution.
Module DUTLSUIMIdleStrictRun.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module IM:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_non_atomic choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 41573%num(A.lane_store(P.actual choices current)))=false ->
 nth false(C.fit(Fuint 7)(Store.acc 7966%num(A.lane_store(P.actual choices current))))5=false.
Proof.
 move=>Init Domain current records Execution Active.
 have[events Ledger]:=DUTPMPIMStrictRun.DUTPMPIMStrictRun.strict_ledger choices initial whole current records Execution.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)events Ledger.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)History.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)Tokens(V.view_state(P.actual choices current))(V.view_root(P.actual choices current)).
 have[owner Slot]:=DUTLSUInputOwner.DUTLSUInputOwner.actual_input_has_ex_owner choices(F.Cycle(P.cycle choices current))(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)(P.tokens choices current)Valid Active.
 have[ValidIM _]:=IM.valid_im_at_point choices reset_sample initial whole Init Domain current records Execution.
 have EXValid:is_zero(Store.acc 8009%num(A.lane_store(P.actual choices current)))=false.
 { case Ex:(is_zero(Store.acc 8009%num(A.lane_store(P.actual choices current))));last reflexivity.
   have Observed:Store.acc 8009%num(A.lane_store(P.actual choices current))=C.fit(Fuint 1)(Store.acc 7680%num(A.lane_store(P.actual choices current))).
   { apply(EXValidFields.EXValidFields.control_reference(P.actual choices current)).
     - cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto.
     - cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto. }
   have Width:size(Store.acc 8009%num(A.lane_store(P.actual choices current)))= 1 by rewrite Observed ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   have EXZero:=is_zero_zeros Ex. rewrite Width in EXZero.
   have NoInput:=DUTLSUInputOwner.DUTLSUInputOwner.invalid_ex_disables_lsu choices(F.Cycle(P.cycle choices current))(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)EXZero.
   rewrite NoInput in Active. discriminate Active. }
 have Opcode:=FrontendIMNonAtomicOpcode.FrontendIMNonAtomicOpcode.im_non_atomic _(ValidIM EXValid).
 have FU:=DUTLSUInputFUClass.DUTLSUInputFUClass.input_active_fu_one choices(F.Cycle(P.cycle choices current))(P.previous choices current)(P.inputs choices current)(P.states choices current)(P.actual choices current)Active.
 have Clear:=EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.same_owner_lsu_bit5 choices(P.cycle choices current)(P.states choices current)(P.tokens choices current)(P.stores choices current)History _(V.view_root(P.actual choices current))owner Slot Opcode FU.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low SevenBitProjection.SevenBitProjection.low7_fields. cbn. exact Clear.
Qed.
Theorem actual_idle choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->Store.acc 44938%num(A.lane_store(P.actual choices current))=zeros 3.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exact(DUTLSUStateInitialization.DUTLSUStateInitialization.first_edge_idle choices reset_inputs initial(F.Cycle 0)inputs states view Init).
 - have NonAtomic:=actual_non_atomic choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.actual]in IH,NonAtomic|-*.
   exact(DUTLSUConditionalIdleEdge.DUTLSUConditionalIdleEdge.idle_preserved choices(F.Cycle cycle)(F.Cycle cycle.+1)older i0 s0 i1 s1 v0 v1 IH NonAtomic).
Qed.
End DUTLSUIMIdleStrictRun.
Print Assumptions DUTLSUIMIdleStrictRun.actual_non_atomic.
Print Assumptions DUTLSUIMIdleStrictRun.actual_idle.
