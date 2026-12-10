From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusPriorityUpdate MstatusReferenceIMNormalHold MstatusOldStateHistory CSRResetBubbles ParameterizedRFTransitionCone FrontendIMInstructionDomain IMNoExceptionExecutionDomain ActualFlatEdgeView ActualRegisterLane.
Module MstatusNoExceptionClockAgreement.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module U:=MstatusPriorityUpdate.MstatusPriorityUpdate.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module NE:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque lo_module_0_stmts C.type_env TE.vtyp Store.acc.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
(* Local control facts are consumed by the actual clock step. The intended
   whole-run adapter derives them from the same execution; these are not a
   proposed replacement environment boundary. *)
Lemma dut_data_hold:
 is_zero(Store.acc 42680%num(A.lane_store view))=true ->
 is_zero(Store.acc 42818%num(A.lane_store view))=true ->
 is_zero(Store.acc 42916%num(A.lane_store view))=true ->
 is_zero(Store.acc 43018%num(A.lane_store view))=true ->
 is_zero(Store.acc 43890%num(A.lane_store view))=true ->
 is_zero(Store.acc 43946%num(A.lane_store view))=true ->
 U.dut_data(A.lane_store view)=C.fit(Fuint 64)(Store.acc 41901%num(A.lane_store view)).
Proof.
 move=>Trap MRet SRet URet MWrite SWrite.
 rewrite /U.dut_data /U.select64. rewrite Trap MRet SRet URet MWrite SWrite.
 by rewrite !P.fit_idempotent.
Qed.
Theorem next_live_equal:
 Store.acc 41901%num(A.lane_store view)=Store.acc 9687%num(A.lane_store view) ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->
 (is_zero(Store.acc 41544%num(A.lane_store view))=true ->
 is_zero(Store.acc 42680%num(A.lane_store view))=true /\
 is_zero(Store.acc 42818%num(A.lane_store view))=true /\
 is_zero(Store.acc 42916%num(A.lane_store view))=true /\
 is_zero(Store.acc 43018%num(A.lane_store view))=true /\
 is_zero(Store.acc 43890%num(A.lane_store view))=true /\
 is_zero(Store.acc 43946%num(A.lane_store view))=true) ->
 Store.acc 41901%num(C.next_registers(V.view_state view))=Store.acc 9687%num(C.next_registers(V.view_state view)).
Proof.
 move=>Equal IM NoExc Controls.
 rewrite(U.actual_dut_next view)(U.actual_reference_next view).
 change(U.dut_next(A.lane_store view)=U.reference_next(A.lane_store view)).
 rewrite /U.dut_next /U.reference_next.
 rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view).
 case Reset:(is_zero(Store.acc 41544%num(A.lane_store view)));last reflexivity.
 have[Trap[MRet[SRet[URet[MWrite SWrite]]]]]:=Controls Reset.
 have RefReset:is_zero(Store.acc 8902%num(A.lane_store view))=true.
 { rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view). exact Reset. }
 rewrite(dut_data_hold Trap MRet SRet URet MWrite SWrite).
 rewrite(MstatusReferenceIMNormalHold.MstatusReferenceIMNormalHold.reference_data_hold view IM NoExc RefReset).
 rewrite(MstatusOldStateHistory.MstatusOldStateHistory.actual_reference_old_field view).
 by rewrite !P.fit_idempotent Equal.
Qed.
End Actual.
End MstatusNoExceptionClockAgreement.
Print Assumptions MstatusNoExceptionClockAgreement.next_live_equal.
