From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceJALNormalException ReferenceMExceptionBindings ReferenceADDIInstructionFields ReferenceADDIGuardExclusion ReferenceBranchNoExceptionPC ReferenceJumpNoExceptionPC IMNoExceptionPCControl IMNoExceptionExecutionDomain.
Module ReferenceADDINoExceptionUnblocked.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=ReferenceMExceptionBindings.ReferenceMExceptionBindings.
Module G:=ReferenceADDIGuardExclusion.ReferenceADDIGuardExclusion.
Module Q:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.
Module J:=ReferenceJumpNoExceptionPC.ReferenceJumpNoExceptionPC.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Domain:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma normalization_blocked:is_zero(Store.acc 41233%num(L.lane_store view))=true ->Store.acc 33016%num(L.lane_store view)=[::true].
Proof.
 move=>Original.
 have [T41235 E41235]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41235%num _ ltac:(member))Logic.eq_refl.
 have [T41234 E41234]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41234%num _ ltac:(member))Logic.eq_refl.
 have [T41233 E41233]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 41233%num _ ltac:(member))Logic.eq_refl.
 have [T34919 E34919]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 34919%num _ ltac:(member))Logic.eq_refl.
 have [_ E33016]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 33016%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41235,T34919.
 rewrite P.value_mux !P.value_ref !P.value_literal in E41235.
 rewrite P.value_mux !P.value_ref !P.value_literal in E34919.
 have Source:Store.acc 41235%num(L.lane_store view)=[::~~is_zero(Store.acc 34931%num(L.lane_store view))].
 { rewrite E41235. case:(is_zero(Store.acc 34931%num(L.lane_store view)));reflexivity. }
 have Fault:Store.acc 34919%num(L.lane_store view)=[::is_zero(Store.acc 34931%num(L.lane_store view))].
 { rewrite E34919. case:(is_zero(Store.acc 34931%num(L.lane_store view)));reflexivity. }
 cbn[LoFirrtl.type_of_fexpr]in T41234. rewrite T41235 in T41234.
 change(TE.vtyp 41234%num(V.view_types view)=Fuint 1)in T41234.
 rewrite P.value_ref in E41233. cbn[LoFirrtl.type_of_fexpr]in E41233.
 rewrite T41234 in E41233.
 rewrite P.value_mux !P.value_ref P.value_literal in E41234.
 rewrite P.value_mux !P.value_ref P.value_literal in E33016.
 cbn[LoFirrtl.type_of_fexpr]in E41234,E33016.
 rewrite T41235 Source in E41234.
 rewrite T34919 Fault in E33016.
 rewrite E41233 E41234 in Original.
 rewrite E33016.
 case:(is_zero(Store.acc 34920%num(L.lane_store view)))in Original *;
 case:(is_zero(Store.acc 34931%num(L.lane_store view)))in Original *;
 try reflexivity;discriminate Original.
Qed.
Theorem blocked_raises:is_zero(Store.acc 34651%num(L.lane_store view))=false ->is_zero(Store.acc 41233%num(L.lane_store view))=true ->Store.acc 14810%num(L.lane_store view)=[::true].
Proof.
 move=>Selected Blocked.
 have Valid:=ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.valid_instruction view Selected.
 have Normalization:=normalization_blocked Blocked.
 have Clause:Store.acc 22228%num(L.lane_store view)=[::true].
 {
 have Z15276:=G.family_excludes view Selected 15276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22228 view)Z15276.
 have Z16207:=G.family_excludes view Selected 16207%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22230 view)Z16207.
 have Z17133:=G.family_excludes view Selected 17133%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22236 view)Z17133.
 have Z18066:=G.family_excludes view Selected 18066%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22242 view)Z18066.
 have Z18992:=G.family_excludes view Selected 18992%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22247 view)Z18992.
 have Z19917:=G.family_excludes view Selected 19917%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22253 view)Z19917.
 have Z20870:=G.family_excludes view Selected 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22259 view)Z20870.
 have Z21070:=G.family_excludes view Selected 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22264 view)Z21070.
 have Z23905:=G.family_excludes view Selected 23905%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_22266 view)Z23905.
 have Z24204:=G.family_excludes view Selected 24204%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_23908 view)Z24204.
 have Z24549:=G.family_excludes view Selected 24549%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_24268 view)Z24549.
 have Z24778:=G.family_excludes view Selected 24778%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_24551 view)Z24778.
 have Z26844:=G.family_excludes view Selected 26844%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_24842 view)Z26844.
 have Z27167:=G.family_excludes view Selected 27167%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_26847 view)Z27167.
 have Z27562:=G.family_excludes view Selected 27562%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_27231 view)Z27562.
 have Z27790:=G.family_excludes view Selected 27790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_27564 view)Z27790.
 have Z28098:=G.family_excludes view Selected 28098%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_27854 view)Z28098.
 have Z28347:=G.family_excludes view Selected 28347%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_28101 view)Z28347.
 have Z28704:=G.family_excludes view Selected 28704%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_28412 view)Z28704.
 have Z30276:=G.family_excludes view Selected 30276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_28769 view)Z30276.
 have Z30289:=G.family_excludes view Selected 30289%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_30274 view)Z30289.
 have Z30298:=G.family_excludes view Selected 30298%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_30288 view)Z30298.
 have Z30547:=G.family_excludes view Selected 30547%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_30301 view)Z30547.
 have Z30795:=G.family_excludes view Selected 30795%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_30550 view)Z30795.
 have Z31021:=G.family_excludes view Selected 31021%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_30823 view)Z31021.
 have Z31377:=G.family_excludes view Selected 31377%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_31086 view)Z31377.
 have Z31682:=G.family_excludes view Selected 31682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_31470 view)Z31682.
 have Z32041:=G.family_excludes view Selected 32041%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 89 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_31747 view)Z32041.
 have Z32400:=G.family_excludes view Selected 32400%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 90 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32106 view)Z32400.
 have Z32743:=G.family_excludes view Selected 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32464 view)Z32743.
 have Z32768:=G.family_excludes view Selected 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32741 view)Z32768.
 have Z32793:=G.family_excludes view Selected 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32766 view)Z32793.
 have Z32818:=G.family_excludes view Selected 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32791 view)Z32818.
 have Z32843:=G.family_excludes view Selected 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32816 view)Z32843.
 have Z32868:=G.family_excludes view Selected 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
 rewrite(Q.value_32841 view)Z32868.
 have Z32893:=G.family_excludes view Selected 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
 rewrite(J.value_32866 view)Z32893.
 have Z33018:=G.family_excludes view Selected 33018%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 98 right;left;reflexivity])Logic.eq_refl.
 rewrite(J.value_32891 view)Z33018.
 by rewrite Normalization.
 }
 rewrite(Q.value_14810 view)(Q.value_22226 view)Valid(Q.value_22227 view)Clause.
 case:(is_zero(Store.acc 22229%num(L.lane_store view)));reflexivity.
Qed.
Theorem selected_unblocked:is_zero(Store.acc 34651%num(L.lane_store view))=false ->Domain.reference_clear(L.lane_store view) ->is_zero(Store.acc 8902%num(L.lane_store view))=true ->is_zero(Store.acc 41233%num(L.lane_store view))=false.
Proof.
 move=>Selected NoException Reset.
 case Blocked:(is_zero(Store.acc 41233%num(L.lane_store view)));last reflexivity.
 have Raised:=blocked_raises Selected Blocked.
 have Clear:=IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view NoException Reset.
 rewrite Raised in Clear. discriminate Clear.
Qed.
End Actual.
Print Assumptions selected_unblocked.
End ReferenceADDINoExceptionUnblocked.
