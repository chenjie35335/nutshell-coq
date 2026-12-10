From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require DUTBranchPredictionControl DUTBranchTakenArithmetic ALUPredictionTypes ALUPredictionAgreement DUTALUPredictedPCSource.
Module IMJumpNoRedirectPrediction.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.
Module B:=ALUPredictionTypes.ALUPredictionTypes.
Module AP:=ALUPredictionAgreement.ALUPredictionAgreement.
Module BC:=DUTBranchPredictionControl.DUTBranchPredictionControl.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition front code taken:seq(VarOrder.T*(fgtyp*bits)):=
 [::(41617%num,(Fuint 7,from_nat 7 code));(45573%num,(Fuint 1,[::taken]))].
Lemma certificate code taken:List.In code [::88;90;92;94] ->
 T.check_typed_value_target 45637%num(Fuint 1)[::true](F.run_value_flow(front code taken)BC.nodes)&&
 T.check_typed_value_target 45785%num(Fuint 1)[::false](F.run_value_flow(front code taken)BC.nodes)=true.
Proof. move=>[<-|[<-|[<-|[<-|[]]]]];destruct taken;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp F.run_value_flow T.check_typed_value_target.
Theorem actual_control {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)code:
 List.In code [::88;90;92;94] ->Store.acc 41617%num(A.lane_store view)=from_nat 7 code ->
 Store.acc 45637%num(A.lane_store view)=[::true] /\Store.acc 45785%num(A.lane_store view)=[::false].
Proof.
 move=>Code Function.
 have[taken Taken]:=AP.bit view 45573%num(@Eprim_binop VarOrder.T Bxor(@Eref VarOrder.T 45795%num)(@Eref VarOrder.T 45794%num))(133,54)(erefl _)(erefl true)(D.field view 45573%num(Fuint 1)ltac:(cbn[D.fields List.In];tauto)).
 have Front:F.frontier_facts(V.view_types view)(A.lane_store view)(front code taken).
 { unfold front. repeat constructor.
 - exact(B.frontier_type view 41617%num(Fuint 7)ltac:(cbn[B.frontier List.In];tauto)).
 - exact Function.
 - exact(D.field view 45573%num(Fuint 1)ltac:(cbn[D.fields List.In];tauto)).
 - exact Taken. }
 have/andP[First Second]:=certificate code taken Code. split.
 - exact(proj2(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(BC.equations view)First)).
 - exact(proj2(T.checked_typed_value_target_sound _ _ _ _ _ choices phase[::] _ _ Front(BC.equations view)Second)).
Qed.
Theorem no_redirect_prediction {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)code:
 List.In code [::88;90;92;94] ->Store.acc 41617%num(A.lane_store view)=from_nat 7 code ->
 Store.acc 41621%num(A.lane_store view)=[::true] ->Store.acc 45566%num(A.lane_store view)=[::false] ->
 Store.acc 41782%num(A.lane_store view)=C.fit(Fuint 39)(Store.acc 7674%num(A.lane_store view)).
Proof.
 move=>Code Function Valid NoRedirect. have[Bru Selector]:=actual_control view code Code Function.
 have[[Bad _]|[_ Equal]]:=AP.no_redirect_cases view Valid Bru NoRedirect.
 - rewrite Selector in Bad. discriminate Bad.
 - rewrite Equal. exact(DUTALUPredictedPCSource.DUTALUPredictedPCSource.actual_route view).
Qed.
End IMJumpNoRedirectPrediction.
