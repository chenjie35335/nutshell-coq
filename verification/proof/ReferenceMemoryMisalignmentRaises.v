From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require Import NutCoreModel.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceOrdinaryMemoryGuardExclusion ReferenceMemoryAlignmentFailureClause ReferenceBranchNoExceptionPC.
Module ReferenceMemoryMisalignmentRaises.







Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma other_zero n id:NutProof.ReferenceOrdinaryMemoryGuardExclusion.ReferenceOrdinaryMemoryGuardExclusion.ordinary n=true ->
 is_zero(Store.acc(NutProof.ReferenceOrdinaryMemoryGuardExclusion.ReferenceOrdinaryMemoryGuardExclusion.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 List.In id NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets ->id != NutProof.ReferenceOrdinaryMemoryGuardExclusion.ReferenceOrdinaryMemoryGuardExclusion.guard n ->
 is_zero(Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. move=>Bound Active Member Different. by rewrite(NutProof.ReferenceOrdinaryMemoryGuardExclusion.ReferenceOrdinaryMemoryGuardExclusion.family_excludes n view Bound Active id Member Different). Qed.
Theorem clause_32041:
 is_zero(Store.acc 32041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 32143%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 5 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 5 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 5 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 5 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 5 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 5 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 5 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 5 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 5 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 5 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 5 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 5 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 5 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 5 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 5 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 5 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 5 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 5 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 have Z28704:=other_zero 5 28704%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 have Z30276:=other_zero 5 30276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 have Z30289:=other_zero 5 30289%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 have Z30298:=other_zero 5 30298%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
 have Z30547:=other_zero 5 30547%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
 have Z30795:=other_zero 5 30795%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
 have Z31021:=other_zero 5 31021%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])Logic.eq_refl.
 have Z31377:=other_zero 5 31377%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])Logic.eq_refl.
 have Z31682:=other_zero 5 31682%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Z28704.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28769 view) Z30276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30274 view) Z30289.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30288 view) Z30298.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30301 view) Z30547.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30550 view) Z30795.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30823 view) Z31021.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_31086 view) Z31377.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_31470 view) Z31682.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_31747 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_32143 view Failure). reflexivity.
Qed.
Theorem raises_32041:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 32041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 32143%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_32041 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_31682:
 is_zero(Store.acc 31682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 6 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 6 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 6 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 6 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 6 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 6 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 6 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 6 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 6 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 6 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 6 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 6 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 6 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 6 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 6 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 6 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 6 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 6 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 have Z28704:=other_zero 6 28704%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 have Z30276:=other_zero 6 30276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 have Z30289:=other_zero 6 30289%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 have Z30298:=other_zero 6 30298%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
 have Z30547:=other_zero 6 30547%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
 have Z30795:=other_zero 6 30795%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
 have Z31021:=other_zero 6 31021%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])Logic.eq_refl.
 have Z31377:=other_zero 6 31377%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Z28704.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28769 view) Z30276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30274 view) Z30289.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30288 view) Z30298.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30301 view) Z30547.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30550 view) Z30795.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30823 view) Z31021.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_31086 view) Z31377.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_31470 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_31784 view Failure). reflexivity.
Qed.
Theorem raises_31682:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_31682 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_31021:
 is_zero(Store.acc 31021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31123%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 8 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 8 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 8 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 8 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 8 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 8 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 8 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 8 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 8 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 8 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 8 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 8 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 8 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 8 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 8 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 8 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 8 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 8 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 have Z28704:=other_zero 8 28704%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 have Z30276:=other_zero 8 30276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 have Z30289:=other_zero 8 30289%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 have Z30298:=other_zero 8 30298%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
 have Z30547:=other_zero 8 30547%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
 have Z30795:=other_zero 8 30795%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Z28704.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28769 view) Z30276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30274 view) Z30289.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30288 view) Z30298.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30301 view) Z30547.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30550 view) Z30795.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30823 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_31123 view Failure). reflexivity.
Qed.
Theorem raises_31021:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 31123%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_31021 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_28704:
 is_zero(Store.acc 28704%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28806%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 9 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 9 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 9 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 9 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 9 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 9 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 9 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 9 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 9 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 9 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 9 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 9 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 9 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 9 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 9 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 9 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 9 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 9 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_28806 view Failure). reflexivity.
Qed.
Theorem raises_28704:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28704%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28806%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_28704 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_28347:
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 10 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 10 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 10 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 10 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 10 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 10 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 10 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 10 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 10 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 10 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 10 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 10 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 10 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 10 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 10 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 10 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 10 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_28449 view Failure). reflexivity.
Qed.
Theorem raises_28347:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28449%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_28347 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_30547:
 is_zero(Store.acc 30547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 1 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 1 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 1 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 1 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 1 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 1 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 1 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 1 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 1 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 1 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 1 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 1 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 1 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 1 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 1 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 1 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 1 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 1 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 have Z28704:=other_zero 1 28704%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 have Z30276:=other_zero 1 30276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 have Z30289:=other_zero 1 30289%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 have Z30298:=other_zero 1 30298%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Z28704.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28769 view) Z30276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30274 view) Z30289.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30288 view) Z30298.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30301 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_30587 view Failure). reflexivity.
Qed.
Theorem raises_30547:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_30547 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_30298:
 is_zero(Store.acc 30298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 2 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 2 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 2 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 2 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 2 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 2 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 2 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 2 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 2 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 2 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 2 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 2 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 2 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 2 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 2 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 2 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 have Z28098:=other_zero 2 28098%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
 have Z28347:=other_zero 2 28347%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
 have Z28704:=other_zero 2 28704%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
 have Z30276:=other_zero 2 30276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
 have Z30289:=other_zero 2 30289%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Z28098.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28101 view) Z28347.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28412 view) Z28704.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_28769 view) Z30276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30274 view) Z30289.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_30288 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_30338 view Failure). reflexivity.
Qed.
Theorem raises_30298:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 30338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_30298 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem clause_28098:
 is_zero(Store.acc 28098%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28138%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have Z15276:=other_zero 3 15276%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
 have Z16207:=other_zero 3 16207%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
 have Z17133:=other_zero 3 17133%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
 have Z18066:=other_zero 3 18066%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
 have Z18992:=other_zero 3 18992%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
 have Z19917:=other_zero 3 19917%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
 have Z20870:=other_zero 3 20870%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
 have Z21070:=other_zero 3 21070%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
 have Z23905:=other_zero 3 23905%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
 have Z24204:=other_zero 3 24204%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
 have Z24549:=other_zero 3 24549%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
 have Z24778:=other_zero 3 24778%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
 have Z26844:=other_zero 3 26844%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
 have Z27167:=other_zero 3 27167%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
 have Z27562:=other_zero 3 27562%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
 have Z27790:=other_zero 3 27790%num Logic.eq_refl Active
 ltac:(unfold NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22228 view) Z15276.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22230 view) Z16207.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22236 view) Z17133.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22242 view) Z18066.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22247 view) Z18992.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22253 view) Z19917.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22259 view) Z20870.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22264 view) Z21070.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22266 view) Z23905.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_23908 view) Z24204.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24268 view) Z24549.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24551 view) Z24778.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_24842 view) Z26844.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_26847 view) Z27167.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27231 view) Z27562.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27564 view) Z27790.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_27854 view) Active.
 rewrite(NutProof.ReferenceMemoryAlignmentFailureClause.ReferenceMemoryAlignmentFailureClause.failed_28138 view Failure). reflexivity.
Qed.
Theorem raises_28098:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28098%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 28138%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid Active Failure.
 rewrite(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(NutProof.ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)(clause_28098 Active Failure).
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
End Actual.
End ReferenceMemoryMisalignmentRaises.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_32041.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_31682.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_31021.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_28704.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_28347.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_30547.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_30298.
Print Assumptions ReferenceMemoryMisalignmentRaises.raises_28098.
