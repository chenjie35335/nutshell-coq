From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusPriorityUpdate MstatusReferenceIMCLegalNormalHold MstatusOldStateHistory CSRResetBubbles ParameterizedRFTransitionCone FrontendIMCLegalInstructionDomain IMCLegalNoExceptionExecutionDomain ActualFlatEdgeView ActualRegisterLane.
Module MstatusIMCLegalNoExceptionClockAgreement.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
(* Local control facts are consumed by the actual clock step. The intended
   whole-run adapter derives them from the same execution; these are not a
   proposed replacement environment boundary. *)
Lemma dut_data_hold:
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42818%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42916%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43890%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 MstatusPriorityUpdate.MstatusPriorityUpdate.dut_data(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Trap MRet SRet URet MWrite SWrite.
 rewrite /MstatusPriorityUpdate.MstatusPriorityUpdate.dut_data /MstatusPriorityUpdate.MstatusPriorityUpdate.select64. rewrite Trap MRet SRet URet MWrite SWrite.
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem next_live_equal:
 Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9687%num(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 (is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 42818%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 42916%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43018%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43890%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc 41901%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=Store.acc 9687%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 move=>Equal IM NoExc Controls.
 rewrite(MstatusPriorityUpdate.MstatusPriorityUpdate.actual_dut_next view)(MstatusPriorityUpdate.MstatusPriorityUpdate.actual_reference_next view).
 change(MstatusPriorityUpdate.MstatusPriorityUpdate.dut_next(ActualRegisterLane.ActualRegisterLane.lane_store view)=MstatusPriorityUpdate.MstatusPriorityUpdate.reference_next(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite /MstatusPriorityUpdate.MstatusPriorityUpdate.dut_next /MstatusPriorityUpdate.MstatusPriorityUpdate.reference_next.
 rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view).
 case Reset:(is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have[Trap[MRet[SRet[URet[MWrite SWrite]]]]]:=Controls Reset.
 have RefReset:is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite(CSRResetBubbles.CSRResetBubbles.resets_equal view). exact Reset. }
 rewrite(dut_data_hold Trap MRet SRet URet MWrite SWrite).
 rewrite(MstatusReferenceIMCLegalNormalHold.MstatusReferenceIMCLegalNormalHold.reference_data_hold view IM NoExc RefReset).
 rewrite(MstatusOldStateHistory.MstatusOldStateHistory.actual_reference_old_field view).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Equal.
Qed.
End Actual.
End MstatusIMCLegalNoExceptionClockAgreement.
