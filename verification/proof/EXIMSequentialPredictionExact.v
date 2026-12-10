From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFIMPredictionBitExact IBFBranchIndexSequential IBFCapturedIMWord EXBranchIndexCFSource IssuePacketPCOwnerChain ReferenceRFStandardSourceLeaves PCPendingFetchQueue FrontendIMInstructionDomain EXFunctionExecutionPrefixes.
Module EXIMSequentialPredictionExact.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module I:=IBFIMPredictionBitExact.IBFIMPredictionBitExact.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem same_owner_sequential_iff choices reset_inputs initial whole k previous inputs states tokens stores owner issue
 (view:V.edge_view choices(F.Cycle k)previous inputs states):
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 D.domain choices initial whole ->H.origin_history choices k states tokens stores ->
 EXFunctionExecutionPrefixes.EXFunctionExecutionPrefixes.sources_reached choices initial whole stores ->
 T.ex_token tokens=Some owner ->stores owner=Some issue ->
 (Store.acc 45784%num(A.lane_store view)=[::false] <->
 Store.acc 7674%num(A.lane_store view)=low 39(LoFirrtl.addB_ext(Store.acc 7676%num(A.lane_store view))(from_nat 3 4))).
Proof.
 move=>Initialize Domain History Sources Owner At.
 have[fid[source[Earlier[Capture[Reached[PC[Prediction Index]]]]]]]:=EXBranchIndexCFSource.EXBranchIndexCFSource.same_owner_source choices reset_inputs initial whole k previous inputs states tokens stores owner issue view Initialize History Sources Owner At.
 have RawIM:=IBFCapturedIMWord.IBFCapturedIMWord.captured_word choices initial whole fid source Domain Reached Capture.
 have EPC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc choices k states tokens stores previous inputs view owner issue History Owner At.
 have Extract:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 45784%num 41581%num 0 0(133,61)(erefl _)(erefl true).
 destruct Capture as[older[oldinputs[oldstates[entry[oldview[Old[Same Conditions]]]]]]].
 have Flag:=I.actual_prediction_bit oldview.
 rewrite -Same in Flag.
 have FlagValue:=Flag RawIM.
 have NPCWidth:size(Store.acc 51298%num source)= 39.
 { rewrite Same. exact(IBFBranchIndexSequential.IBFBranchIndexSequential.npc_size oldview). }
 have SourceIff:=I.actual_sequential_iff oldview.
 rewrite -Same in SourceIff. have SourceExact:=SourceIff RawIM.
 have EBit:Store.acc 45784%num(A.lane_store view)=Store.acc 51296%num source.
 { rewrite Extract Index FlagValue.
   case:(Store.acc 51298%num source==low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(from_nat 3 4)));reflexivity. }
 have Seq:low 39(LoFirrtl.addB_ext(Store.acc 7676%num(A.lane_store view))(from_nat 3 4))=
 low 39(LoFirrtl.addB_ext(Store.acc 51299%num source)(from_nat 3 4)).
 { rewrite EPC PC P.fit_idempotent P.fit_uint_low.
   exact(PCPendingFetchQueue.PCPendingFetchQueue.low39_advance(Store.acc 51299%num source)). }
 rewrite EBit Prediction(P.fit_at_width 39 _ NPCWidth)Seq. exact SourceExact.
Qed.
Print Assumptions same_owner_sequential_iff.
End EXIMSequentialPredictionExact.
