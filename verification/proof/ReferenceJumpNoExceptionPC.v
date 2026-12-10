From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBranchNoExceptionPC ReferenceBranchExceptionBindings ReferenceJALGuardExclusion ReferenceJALRGuardExclusion ReferenceJALInstructionFields ReferenceJALRInstructionFields ReferenceJumpNormalPC IMNoExceptionPCControl IMNoExceptionExecutionDomain.
Module ReferenceJumpNoExceptionPC.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module Q:=ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.
Module B:=ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.
Module GJ:=ReferenceJALGuardExclusion.ReferenceJALGuardExclusion.
Module GR:=ReferenceJALRGuardExclusion.ReferenceJALRGuardExclusion.
Module Domain:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PC:=IMNoExceptionPCControl.IMNoExceptionPCControl.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Lemma value_32866:Store.acc 32866%num(A.lane_store view)=C.fit(Fuint 1)(if is_zero(Store.acc 32893%num(A.lane_store view))then Store.acc 32891%num(A.lane_store view)else Store.acc 32892%num(A.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(251,102)32866%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32892:TE.vtyp 32892%num(V.view_types view)=Fuint 1 by field.
 rewrite T32892 in Value.
 have T32891:TE.vtyp 32891%num(V.view_types view)=Fuint 1 by field.
 rewrite T32891 in Value.
 rewrite !P.value_ref ?P.value_literal in Value. cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32893%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32891:Store.acc 32891%num(A.lane_store view)=C.fit(Fuint 1)(if is_zero(Store.acc 33018%num(A.lane_store view))then Store.acc 33016%num(A.lane_store view)else Store.acc 33017%num(A.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,109)32891%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T33017:TE.vtyp 33017%num(V.view_types view)=Fuint 1 by field.
 rewrite T33017 in Value.
 have T33016:TE.vtyp 33016%num(V.view_types view)=Fuint 1 by field.
 rewrite T33016 in Value.
 rewrite !P.value_ref ?P.value_literal in Value. cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33018%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_33017:Store.acc 33017%num(A.lane_store view)=C.fit(Fuint 1)(if is_zero(Store.acc 33088%num(A.lane_store view))then [::true]else Store.acc 33016%num(A.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(250,72)33017%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T33016:TE.vtyp 33016%num(V.view_types view)=Fuint 1 by field.
 rewrite T33016 in Value.
 rewrite !P.value_ref ?P.value_literal in Value. cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 33088%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32892:Store.acc 32892%num(A.lane_store view)=C.fit(Fuint 1)(if is_zero(Store.acc 32968%num(A.lane_store view))then [::true]else Store.acc 32891%num(A.lane_store view)).
Proof.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (M.equation view(251,64)32892%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32891:TE.vtyp 32891%num(V.view_types view)=Fuint 1 by field.
 rewrite T32891 in Value.
 rewrite !P.value_ref ?P.value_literal in Value. cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32968%num(A.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem jal_bad_raises:is_zero(Store.acc 33018%num(A.lane_store view))=false ->is_zero(Store.acc 33088%num(A.lane_store view))=true ->Store.acc 14810%num(A.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have[Valid _]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Active.
 have Clause:Store.acc 22228%num(A.lane_store view)=[::true].
 {
   have Z15276:=GJ.family_excludes tt view Logic.eq_refl Active 15276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22228 view) Z15276.
   have Z16207:=GJ.family_excludes tt view Logic.eq_refl Active 16207%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22230 view) Z16207.
   have Z17133:=GJ.family_excludes tt view Logic.eq_refl Active 17133%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22236 view) Z17133.
   have Z18066:=GJ.family_excludes tt view Logic.eq_refl Active 18066%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22242 view) Z18066.
   have Z18992:=GJ.family_excludes tt view Logic.eq_refl Active 18992%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22247 view) Z18992.
   have Z19917:=GJ.family_excludes tt view Logic.eq_refl Active 19917%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22253 view) Z19917.
   have Z20870:=GJ.family_excludes tt view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22259 view) Z20870.
   have Z21070:=GJ.family_excludes tt view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22264 view) Z21070.
   have Z23905:=GJ.family_excludes tt view Logic.eq_refl Active 23905%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22266 view) Z23905.
   have Z24204:=GJ.family_excludes tt view Logic.eq_refl Active 24204%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_23908 view) Z24204.
   have Z24549:=GJ.family_excludes tt view Logic.eq_refl Active 24549%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24268 view) Z24549.
   have Z24778:=GJ.family_excludes tt view Logic.eq_refl Active 24778%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24551 view) Z24778.
   have Z26844:=GJ.family_excludes tt view Logic.eq_refl Active 26844%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24842 view) Z26844.
   have Z27167:=GJ.family_excludes tt view Logic.eq_refl Active 27167%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_26847 view) Z27167.
   have Z27562:=GJ.family_excludes tt view Logic.eq_refl Active 27562%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27231 view) Z27562.
   have Z27790:=GJ.family_excludes tt view Logic.eq_refl Active 27790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27564 view) Z27790.
   have Z28098:=GJ.family_excludes tt view Logic.eq_refl Active 28098%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27854 view) Z28098.
   have Z28347:=GJ.family_excludes tt view Logic.eq_refl Active 28347%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28101 view) Z28347.
   have Z28704:=GJ.family_excludes tt view Logic.eq_refl Active 28704%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28412 view) Z28704.
   have Z30276:=GJ.family_excludes tt view Logic.eq_refl Active 30276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28769 view) Z30276.
   have Z30289:=GJ.family_excludes tt view Logic.eq_refl Active 30289%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30274 view) Z30289.
   have Z30298:=GJ.family_excludes tt view Logic.eq_refl Active 30298%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30288 view) Z30298.
   have Z30547:=GJ.family_excludes tt view Logic.eq_refl Active 30547%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30301 view) Z30547.
   have Z30795:=GJ.family_excludes tt view Logic.eq_refl Active 30795%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30550 view) Z30795.
   have Z31021:=GJ.family_excludes tt view Logic.eq_refl Active 31021%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30823 view) Z31021.
   have Z31377:=GJ.family_excludes tt view Logic.eq_refl Active 31377%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31086 view) Z31377.
   have Z31682:=GJ.family_excludes tt view Logic.eq_refl Active 31682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31470 view) Z31682.
   have Z32041:=GJ.family_excludes tt view Logic.eq_refl Active 32041%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 89 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31747 view) Z32041.
   have Z32400:=GJ.family_excludes tt view Logic.eq_refl Active 32400%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 90 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32106 view) Z32400.
   have Z32743:=GJ.family_excludes tt view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32464 view) Z32743.
   have Z32768:=GJ.family_excludes tt view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32741 view) Z32768.
   have Z32793:=GJ.family_excludes tt view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32766 view) Z32793.
   have Z32818:=GJ.family_excludes tt view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32791 view) Z32818.
   have Z32843:=GJ.family_excludes tt view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32816 view) Z32843.
   have Z32868:=GJ.family_excludes tt view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32841 view) Z32868.
   have Z32893:=GJ.family_excludes tt view Logic.eq_refl Active 32893%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 97 right;left;reflexivity])Logic.eq_refl.
   rewrite value_32866 Z32893.
   rewrite value_32891 Active value_33017 Failure. reflexivity.
 }
 rewrite(Q.value_14810 view)(Q.value_22226 view)Valid(Q.value_22227 view)Clause.
 case:(is_zero(Store.acc 22229%num(A.lane_store view)));reflexivity.
Qed.
Theorem jal_success:is_zero(Store.acc 33018%num(A.lane_store view))=false ->Domain.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->is_zero(Store.acc 33088%num(A.lane_store view))=false.
Proof.
 move=>Active NoException Reset.
 case Failure:(is_zero(Store.acc 33088%num(A.lane_store view)));last reflexivity.
 have Raised:=jal_bad_raises Active Failure.
 have Clear:=PC.reference_raise_clear view NoException Reset.
 rewrite Raised in Clear. discriminate Clear.
Qed.
Theorem jal_next:is_zero(Store.acc 33018%num(A.lane_store view))=false ->Domain.reference_clear(A.lane_store view) ->Store.acc 9699%num(C.next_registers(V.view_state view))=if is_zero(Store.acc 8902%num(A.lane_store view))then low 64(Store.acc 33122%num(A.lane_store view))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active NoException.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view))).
 - have Success:=jal_success Active NoException Reset.
   rewrite(ReferenceJumpNormalPC.ReferenceJumpNormalPC.jal_next_success view Active Success)Reset. reflexivity.
 - rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)Reset. reflexivity.
Qed.
Theorem jalr_bad_raises:is_zero(Store.acc 32893%num(A.lane_store view))=false ->is_zero(Store.acc 32968%num(A.lane_store view))=true ->Store.acc 14810%num(A.lane_store view)=[::true].
Proof.
 move=>Active Failure.
 have[Valid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Active.
 have Clause:Store.acc 22228%num(A.lane_store view)=[::true].
 {
   have Z15276:=GR.family_excludes tt view Logic.eq_refl Active 15276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22228 view) Z15276.
   have Z16207:=GR.family_excludes tt view Logic.eq_refl Active 16207%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22230 view) Z16207.
   have Z17133:=GR.family_excludes tt view Logic.eq_refl Active 17133%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22236 view) Z17133.
   have Z18066:=GR.family_excludes tt view Logic.eq_refl Active 18066%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22242 view) Z18066.
   have Z18992:=GR.family_excludes tt view Logic.eq_refl Active 18992%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22247 view) Z18992.
   have Z19917:=GR.family_excludes tt view Logic.eq_refl Active 19917%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22253 view) Z19917.
   have Z20870:=GR.family_excludes tt view Logic.eq_refl Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22259 view) Z20870.
   have Z21070:=GR.family_excludes tt view Logic.eq_refl Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22264 view) Z21070.
   have Z23905:=GR.family_excludes tt view Logic.eq_refl Active 23905%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_22266 view) Z23905.
   have Z24204:=GR.family_excludes tt view Logic.eq_refl Active 24204%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_23908 view) Z24204.
   have Z24549:=GR.family_excludes tt view Logic.eq_refl Active 24549%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24268 view) Z24549.
   have Z24778:=GR.family_excludes tt view Logic.eq_refl Active 24778%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24551 view) Z24778.
   have Z26844:=GR.family_excludes tt view Logic.eq_refl Active 26844%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_24842 view) Z26844.
   have Z27167:=GR.family_excludes tt view Logic.eq_refl Active 27167%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_26847 view) Z27167.
   have Z27562:=GR.family_excludes tt view Logic.eq_refl Active 27562%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27231 view) Z27562.
   have Z27790:=GR.family_excludes tt view Logic.eq_refl Active 27790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27564 view) Z27790.
   have Z28098:=GR.family_excludes tt view Logic.eq_refl Active 28098%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_27854 view) Z28098.
   have Z28347:=GR.family_excludes tt view Logic.eq_refl Active 28347%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28101 view) Z28347.
   have Z28704:=GR.family_excludes tt view Logic.eq_refl Active 28704%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28412 view) Z28704.
   have Z30276:=GR.family_excludes tt view Logic.eq_refl Active 30276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_28769 view) Z30276.
   have Z30289:=GR.family_excludes tt view Logic.eq_refl Active 30289%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30274 view) Z30289.
   have Z30298:=GR.family_excludes tt view Logic.eq_refl Active 30298%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30288 view) Z30298.
   have Z30547:=GR.family_excludes tt view Logic.eq_refl Active 30547%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30301 view) Z30547.
   have Z30795:=GR.family_excludes tt view Logic.eq_refl Active 30795%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30550 view) Z30795.
   have Z31021:=GR.family_excludes tt view Logic.eq_refl Active 31021%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_30823 view) Z31021.
   have Z31377:=GR.family_excludes tt view Logic.eq_refl Active 31377%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31086 view) Z31377.
   have Z31682:=GR.family_excludes tt view Logic.eq_refl Active 31682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31470 view) Z31682.
   have Z32041:=GR.family_excludes tt view Logic.eq_refl Active 32041%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 89 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_31747 view) Z32041.
   have Z32400:=GR.family_excludes tt view Logic.eq_refl Active 32400%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 90 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32106 view) Z32400.
   have Z32743:=GR.family_excludes tt view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32464 view) Z32743.
   have Z32768:=GR.family_excludes tt view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32741 view) Z32768.
   have Z32793:=GR.family_excludes tt view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32766 view) Z32793.
   have Z32818:=GR.family_excludes tt view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32791 view) Z32818.
   have Z32843:=GR.family_excludes tt view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32816 view) Z32843.
   have Z32868:=GR.family_excludes tt view Logic.eq_refl Active 32868%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 96 right;left;reflexivity])Logic.eq_refl.
   rewrite(Q.value_32841 view) Z32868.
   rewrite value_32866 Active value_32892 Failure. reflexivity.
 }
 rewrite(Q.value_14810 view)(Q.value_22226 view)Valid(Q.value_22227 view)Clause.
 case:(is_zero(Store.acc 22229%num(A.lane_store view)));reflexivity.
Qed.
Theorem jalr_success:is_zero(Store.acc 32893%num(A.lane_store view))=false ->Domain.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->is_zero(Store.acc 32968%num(A.lane_store view))=false.
Proof.
 move=>Active NoException Reset.
 case Failure:(is_zero(Store.acc 32968%num(A.lane_store view)));last reflexivity.
 have Raised:=jalr_bad_raises Active Failure.
 have Clear:=PC.reference_raise_clear view NoException Reset.
 rewrite Raised in Clear. discriminate Clear.
Qed.
Theorem jalr_next:is_zero(Store.acc 32893%num(A.lane_store view))=false ->Domain.reference_clear(A.lane_store view) ->Store.acc 9699%num(C.next_registers(V.view_state view))=if is_zero(Store.acc 8902%num(A.lane_store view))then low 64(Store.acc 33002%num(A.lane_store view))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active NoException.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view))).
 - have Success:=jalr_success Active NoException Reset.
   rewrite(ReferenceJumpNormalPC.ReferenceJumpNormalPC.jalr_next_success view Active Success)Reset. reflexivity.
 - rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)Reset. reflexivity.
Qed.
End Actual.
Print Assumptions jalr_next.
End ReferenceJumpNoExceptionPC.
