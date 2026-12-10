From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require Import NutCoreModel.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceFrontendIMCSRChoice DecoderMaskDisjoint FrontendIMInstructionDomain ReferenceIMReturnGuardBindings ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
From NutProof Require MstatusPriorityUpdate IMNoExceptionExecutionDomain ReferenceFrontendIMReturnExclusion.
Module MstatusReferenceIMNormalHold.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module U:=MstatusPriorityUpdate.MstatusPriorityUpdate.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module NE:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque lo_module_0_stmts C.type_env TE.vtyp Store.acc.
Theorem reference_data_hold{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 NE.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 U.reference_data(A.lane_store view)=C.fit(Fuint 64)(Store.acc 14665%num(A.lane_store view)).
Proof.
 move=>IM NoExc Reset. case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
 - rewrite /U.reference_data /U.select64. by rewrite Valid.
 - have C14810:=NoExc Reset Valid.
   have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
   destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
   have[Ret0 Ret1]:=ReferenceFrontendIMReturnExclusion.ReferenceFrontendIMReturnExclusion.no_returns view(IM Valid)Valid.
   rewrite /U.reference_data /U.select64.
   rewrite Valid C14810 C15276 C16207 C17133 C18066 C18992 C19917 Ret0 Ret1.
   by rewrite !P.fit_idempotent.
Qed.
End MstatusReferenceIMNormalHold.
Print Assumptions MstatusReferenceIMNormalHold.reference_data_hold.
