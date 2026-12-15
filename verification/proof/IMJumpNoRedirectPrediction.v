From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTBranchPredictionControl DUTBranchTakenArithmetic ALUPredictionTypes ALUPredictionAgreement DUTALUPredictedPCSource.
Module IMJumpNoRedirectPrediction.









Definition front code taken:seq(VarOrder.T*(fgtyp*bits)):=
 [::(41617%num,(Fuint 7,from_nat 7 code));(45573%num,(Fuint 1,[::taken]))].
Lemma certificate code taken:List.In code [::88;90;92;94] ->
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 45637%num(Fuint 1)[::true](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front code taken)DUTBranchPredictionControl.DUTBranchPredictionControl.nodes)&&
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 45785%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(front code taken)DUTBranchPredictionControl.DUTBranchPredictionControl.nodes)=true.
Proof. move=>[<-|[<-|[<-|[<-|[]]]]];destruct taken;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)code:
 List.In code [::88;90;92;94] ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 code ->
 Store.acc 45637%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 45785%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Code Function.
 have[taken Taken]:=ALUPredictionAgreement.ALUPredictionAgreement.bit view 45573%num(@Eprim_binop VarOrder.T Bxor(@Eref VarOrder.T 45795%num)(@Eref VarOrder.T 45794%num))(133,54)(erefl _)(erefl true)(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.field view 45573%num(Fuint 1)ltac:(cbn[DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.fields List.In];tauto)).
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(front code taken).
 { unfold front. repeat constructor.
 - exact(ALUPredictionTypes.ALUPredictionTypes.frontier_type view 41617%num(Fuint 7)ltac:(cbn[ALUPredictionTypes.ALUPredictionTypes.frontier List.In];tauto)).
 - exact Function.
 - exact(DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.field view 45573%num(Fuint 1)ltac:(cbn[DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.fields List.In];tauto)).
 - exact Taken. }
 have/andP[First Second]:=certificate code taken Code. split.
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(DUTBranchPredictionControl.DUTBranchPredictionControl.equations view)First)).
 - exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(DUTBranchPredictionControl.DUTBranchPredictionControl.equations view)Second)).
Qed.
Theorem no_redirect_prediction {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)code:
 List.In code [::88;90;92;94] ->Store.acc 41617%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 code ->
 Store.acc 41621%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41782%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7674%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Code Function Valid NoRedirect. have[Bru Selector]:=actual_control view code Code Function.
 have[[Bad _]|[_ Equal]]:=ALUPredictionAgreement.ALUPredictionAgreement.no_redirect_cases view Valid Bru NoRedirect.
 - rewrite Selector in Bad. discriminate Bad.
 - rewrite Equal. exact(DUTALUPredictedPCSource.DUTALUPredictedPCSource.actual_route view).
Qed.
End IMJumpNoRedirectPrediction.
