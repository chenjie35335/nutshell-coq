From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require Import NutCoreModel.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceFrontendIMCLegalCSRChoice DecoderMaskDisjoint FrontendIMCLegalInstructionDomain ReferenceIMReturnGuardBindings ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
From NutProof Require MstatusPriorityUpdate IMCLegalNoExceptionExecutionDomain ReferenceFrontendIMCLegalReturnExclusion.
Module MstatusReferenceIMCLegalNormalHold.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Theorem reference_data_hold{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 MstatusPriorityUpdate.MstatusPriorityUpdate.reference_data(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 14665%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>IM NoExc Reset. case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite /MstatusPriorityUpdate.MstatusPriorityUpdate.reference_data /MstatusPriorityUpdate.MstatusPriorityUpdate.select64. by rewrite Valid.
 - have C14810:=NoExc Reset Valid.
   have Clear:=ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_no_csr view(ReferenceFrontendIMCLegalCSRChoice.ReferenceFrontendIMCLegalCSRChoice.decoded_imc view(IM Valid)Valid).
   destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
   have[Ret0 Ret1]:=ReferenceFrontendIMCLegalReturnExclusion.ReferenceFrontendIMCLegalReturnExclusion.no_returns view(IM Valid)Valid.
   rewrite /MstatusPriorityUpdate.MstatusPriorityUpdate.reference_data /MstatusPriorityUpdate.MstatusPriorityUpdate.select64.
   rewrite Valid C14810 C15276 C16207 C17133 C18066 C18992 C19917 Ret0 Ret1.
   by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End MstatusReferenceIMCLegalNormalHold.
