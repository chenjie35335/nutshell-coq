From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require BranchPCRFJointResolvedStep IBFIMCPredictionBitExact IBFBranchIndexSequential EXIssueBranchIndexHistory EXBranchIndexCFSource IssuePacketPCOwnerChain ReferenceRFStandardSourceLeaves PCPendingFetchQueue FrontendIMInstructionDomain EXFunctionExecutionPrefixes.
Module EXIMCSequentialPredictionExact.










Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem same_owner_sequential_iff choices k previous inputs states tokens stores owner issue source fid
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices fid source ->
 Store.acc 8141%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num source) ->
 Store.acc 8140%num issue=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num source) ->
 Store.acc 8108%num issue=LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 51296%num source) ->
 (Store.acc 45784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] <->
 Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view))
 (if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then from_nat 2 2 else from_nat 3 4))).
Proof.
 move=>History Owner At Capture PC Prediction Branch.
 have Index:=EXIssueBranchIndexHistory.EXIssueBranchIndexHistory.same_history choices k states tokens stores History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Owner.
 rewrite At in Index. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Index.
 rewrite(EXBranchIndexCFSource.EXBranchIndexCFSource.recorded_alias choices k states tokens stores owner issue History At)Branch !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Index.
 have NPC:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.same_owner_ex choices k previous inputs states tokens stores owner issue view History Owner At.
 unfold IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.predicted in NPC. rewrite At in NPC. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in NPC.
 rewrite Prediction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in NPC.
 have EPC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc choices k states tokens stores previous inputs view owner issue History Owner At.
 have Extract:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 45784%num 41581%num 0 0(133,61)(erefl _)(erefl true).
 destruct Capture as[older[oldinputs[oldstates[entry[oldview[Old[Same Conditions]]]]]]].
 have Flag:=IBFIMCPredictionBitExact.IBFIMCPredictionBitExact.actual_prediction_bit oldview. rewrite -Same in Flag.
 have EBit:Store.acc 45784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 51296%num source.
 { rewrite Extract(DUTALUBranchIndexRoute.DUTALUBranchIndexRoute.actual_route view)Index ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Flag.
   case:(Store.acc 51298%num source==low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then from_nat 2 2 else from_nat 3 4)));reflexivity. }
 have Width:size(Store.acc 51298%num source)=39 by rewrite Same;exact(IBFBranchIndexSequential.IBFBranchIndexSequential.npc_size oldview).
 have Seq:low 39(LoFirrtl.addB_ext(Store.acc 7676%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then from_nat 2 2 else from_nat 3 4))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then from_nat 2 2 else from_nat 3 4)).
 { rewrite EPC PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   apply BranchPCRFJointResolvedStep.BranchPCRFJointResolvedStep.add_low39.
   by rewrite(low_low _(leqnn 39)). }
 rewrite EBit NPC(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 39 _ Width)Seq Flag.
 case Equal:(Store.acc 51298%num source==low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(if IBFHalfwordPCContract.IBFHalfwordPCContract.compressed(Store.acc 51300%num source)then from_nat 2 2 else from_nat 3 4))).
 - split;move=>_;first exact(eqP Equal). reflexivity.
 - split;first discriminate. move=>SameWord. rewrite SameWord eqxx in Equal. discriminate Equal.
Qed.
Print Assumptions same_owner_sequential_iff.
End EXIMCSequentialPredictionExact.
