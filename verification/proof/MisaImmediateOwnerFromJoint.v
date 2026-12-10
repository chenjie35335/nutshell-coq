From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceOwnerLedger MisaJointEffectHistory MisaPendingEffect MscratchJointEffectHistory EXFunctionHistory CSRProofSupportMscratchLocalRegisterOperandAgreement MisaSameOwnerImmediateRead MisaSameOwnerImmediateUpdates MisaReferenceModeInvariant MisaReferenceConsumerOrder MisaReferenceModeNeutralMasks MisaActualNoChangeCompatibility ReferenceMisaReadMath ParameterizedRFTransitionCone MscratchWDataMath.
Module MisaImmediateOwnerFromJoint.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MisaReferenceOwnerLedger.MisaReferenceOwnerLedger.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
Module X:=MisaPendingEffect.MisaPendingEffect.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module S:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module W:=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.
Module U:=MisaSameOwnerImmediateUpdates.MisaSameOwnerImmediateUpdates.
Module N:=MisaActualNoChangeCompatibility.MisaActualNoChangeCompatibility.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module R:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Definition neutral kind inactive old operand:Prop:=
 match kind with
 |U.Write=>if inactive then old=operand else True
 |U.SetBits=>if inactive then old=operand else andB old(invB operand)=zeros 64
 |U.ClearBits=>if inactive then old=zeros 64 else andB old(invB operand)=zeros 64 end.
Lemma update_width kind old operand:size old = 64 ->size operand = 64 ->size(U.update kind old operand) = 64.
Proof. move=>WO WS. destruct kind;rewrite /U.update ?size_orB ?size_andB ?size_invB ?WO ?WS ?maxnn;reflexivity. Qed.
Lemma zero_mode_neutral kind inactive old operand:size old = 64 ->size operand = 64 ->
 ((if inactive then old else U.update kind old operand)=U.update kind(zeros 64)operand <->neutral kind inactive old operand).
Proof.
 move=>WO WS. destruct kind;destruct inactive;cbn[U.update neutral].
 - reflexivity.
 - split;move=>_;[exact Logic.I|reflexivity].
 - by rewrite(MscratchWDataMath.MscratchWDataMath.or_zero_left operand WS).
 - exact(MisaReferenceModeNeutralMasks.MisaReferenceModeNeutralMasks.set_mode_zero_compatible old operand WO WS).
 - by rewrite(MisaReferenceModeNeutralMasks.MisaReferenceModeNeutralMasks.clear_zero64 operand WS).
 - exact(MisaReferenceModeNeutralMasks.MisaReferenceModeNeutralMasks.clear_mode_zero_compatible old operand WO WS).
Qed.
(* All provenance and owner joins come from the one prior joint history and
   its two actual successor evaluations; stores/owner are not caller inputs. *)
Theorem actual_immediate_interface choices k older i0 s0 i1 s1 i2 s2 tokens origin dut_events ref_events
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)kind:
 Q.history choices k s0 tokens origin dut_events ref_events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]s1 i2 false=Some s2 ->
 R.choice_10205(A.lane_store reference)=Some(U.operation kind) ->
 exists owner zimm,
 S.ex_token tokens=Some owner /\size zimm = 5 /\
 Store.acc 21679%num(A.lane_store reference)=zimm /\
 (Store.acc 14551%num(A.lane_store reference)=from_nat 8 0 \/Store.acc 14551%num(A.lane_store reference)=from_nat 8 64) /\
 (forall event,List.In event ref_events ->forall earlier,E.effect_ex_token event=Some earlier ->Nat.lt earlier owner) /\
 Store.acc 41911%num(C.next_registers(V.view_state dut))=
 (if is_zero(Store.acc 43903%num(A.lane_store dut))then C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut))
 else C.fit(Fuint 64)(U.update kind(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)))(zext 59 zimm))) /\
 Store.acc 9848%num(A.lane_store reference)=C.fit(Fuint 64)(U.update kind(N.read_old(A.lane_store reference))(zext 59 zimm)) /\
 (Store.acc 14551%num(A.lane_store reference)=from_nat 8 0 ->
  (Store.acc 41911%num(C.next_registers(V.view_state dut))=Store.acc 9848%num(A.lane_store reference) <->
   neutral kind(is_zero(Store.acc 43903%num(A.lane_store dut)))(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)))(zext 59 zimm))).
Proof.
 move=>History EvalMiddle EvalReference Selected.
 pose t1:=S.advance_tokens k(A.lane_store dut)tokens.
 pose o1:=W.record_issue k(A.lane_store dut)origin.
 pose d1:=X.actual_effect dut k(S.ex_token tokens)(S.wb_token tokens)(S.checker_token tokens)::dut_events.
 pose r1:=Q.actual_effect dut k tokens::ref_events.
 have Middle:=Q.advance choices k older i0 s0 i1 s1 tokens origin dut_events ref_events dut middle History EvalMiddle.
 pose t2:=S.advance_tokens k.+1(A.lane_store middle)t1.
 pose o2:=W.record_issue k.+1(A.lane_store middle)o1.
 pose d2:=X.actual_effect middle k.+1(S.ex_token t1)(S.wb_token t1)(S.checker_token t1)::d1.
 pose r2:=Q.actual_effect middle k.+1 t1::r1.
 have Future:=Q.advance choices k.+1 s0 i1 s1 i2 s2 t1 o1 d1 r1 middle reference Middle EvalReference.
 have Active:E.effect_write(Q.actual_effect reference k.+2 t2)=true.
 { change(match R.choice_10205(A.lane_store reference)with Some _=>true|None=>false end=true). by rewrite Selected. }
 have[owner[Checker[CurrentOwner CurrentWord]]]:=Q.actual_write_consumer choices k.+2 s2 t2 o2 d2 r2 s1 i2 reference Future Active.
 have[Slot Gates]:=CSRProofSupportMscratchLocalRegisterOperandAgreement.CSRProofSupportMscratchLocalRegisterOperandAgreement.checker_gates choices k older i0 s0 i1 s1 dut middle tokens owner Checker.
 have Joint:=Q.projects_dut choices k s0 tokens origin dut_events ref_events History.
 have[common[Common Keys]]:=H.projects_common choices k s0 tokens origin dut_events Joint.
 have TokenHistory:=MscratchJointEffectHistory.MscratchJointEffectHistory.projects_tokens choices k s0 tokens origin common Common.
 have[state[stores[Root[Function Correspondence]]]]:=EXFunctionHistory.EXFunctionHistory.token_history_functions choices k s0 tokens TokenHistory.
 have[zimm[Width[Index[Raw[Dut Ref]]]]]:=MisaSameOwnerImmediateRead.MisaSameOwnerImmediateRead.actual_pair_with_misa_read choices k older i0 s0 i1 s1 i2 s2 tokens stores owner dut middle reference kind Function Slot Selected.
 have Modes:=MisaReferenceModeInvariant.MisaReferenceModeInvariant.actual_mode_cases choices k.+2 s2 t2 o2 d2 s1 i2 reference(Q.projects_dut choices k.+2 s2 t2 o2 d2 r2 Future).
 exists owner,zimm. split;first exact Slot. split;first exact Width. split;first exact Index.
 split;first exact Modes. split.
 - move=>event Member earlier Owner.
   have InFuture:List.In event r2 by right;right;exact Member.
   exact(MisaReferenceConsumerOrder.MisaReferenceConsumerOrder.prior_consumers_strictly_older choices k.+2 s2 t2 o2 d2 r2 owner Future Checker event InFuture earlier Owner).
 - split;first exact Dut. split;first exact Ref. move=>Zero.
   have ReadZero:N.read_old(A.lane_store reference)=zeros 64.
   { by rewrite /N.read_old Zero /ReferenceMisaReadMath.ReferenceMisaReadMath.read_value. }
   have OldWidth:size(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut))) = 64 by rewrite P.fit_uint_low size_low.
   have OperandWidth:size(zext 59 zimm) = 64 by rewrite size_zext Width.
   have UpdatedWidth:=update_width kind _ _ OldWidth OperandWidth.
   have RefWidth:=update_width kind(zeros 64)(zext 59 zimm)(size_zeros 64)OperandWidth.
   rewrite Dut Ref ReadZero(P.fit_at_width _ _ UpdatedWidth)(P.fit_at_width _ _ RefWidth).
   exact(zero_mode_neutral kind _ _ _ OldWidth OperandWidth).
Qed.
Print Assumptions actual_immediate_interface.
End MisaImmediateOwnerFromJoint.
