From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterAddReferenceExclusion ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves ReferenceRFIndexedRead.
Module CRegisterAddReferenceReads.
Module O:=CRegisterAddSourceTags.CRegisterAddSourceTags.
Module F:=CRegisterAddReferenceFactors.CRegisterAddReferenceFactors.
Module Pat:=CRegisterAddReferencePattern.CRegisterAddReferencePattern.
Module E:=CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module I:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma tree_0 op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc 40182%num(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof. move=>Active. destruct op.
 -  have M15269:List.In 15269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
    have Z15269:is_zero(Store.acc 15269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M15269 Logic.eq_refl).
    have N40182:=S.row_value view false(S.Branch (40182%num) (15269%num) (40184%num) (Some (40183%num)) 19 15 (190,45))ltac:(unfold S.rows,S.rows0;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40182.
    have M15276:List.In 15276%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
    have Z15276:is_zero(Store.acc 15276%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M15276 Logic.eq_refl).
    have N40183:=S.row_value view false(S.Branch (40183%num) (15276%num) (40186%num) (Some (40185%num)) 19 15 (190,44))ltac:(unfold S.rows,S.rows0;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40183.
    have M16207:List.In 16207%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
    have Z16207:is_zero(Store.acc 16207%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M16207 Logic.eq_refl).
    have N40185:=S.row_value view false(S.Branch (40185%num) (16207%num) (40188%num) (Some (40187%num)) 19 15 (190,43))ltac:(unfold S.rows,S.rows0;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40185.
    have M17133:List.In 17133%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
    have Z17133:is_zero(Store.acc 17133%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M17133 Logic.eq_refl).
    have N40187:=S.row_value view false(S.Branch (40187%num) (17133%num) (40190%num) (Some (40189%num)) 19 15 (190,42))ltac:(unfold S.rows,S.rows0;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40187.
    have M18066:List.In 18066%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
    have Z18066:is_zero(Store.acc 18066%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M18066 Logic.eq_refl).
    have N40189:=S.row_value view false(S.Branch (40189%num) (18066%num) (40192%num) (Some (40191%num)) 19 15 (190,41))ltac:(unfold S.rows,S.rows0;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40189.
    have M18992:List.In 18992%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
    have Z18992:is_zero(Store.acc 18992%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M18992 Logic.eq_refl).
    have N40191:=S.row_value view false(S.Branch (40191%num) (18992%num) (40194%num) (Some (40193%num)) 19 15 (190,40))ltac:(unfold S.rows,S.rows0;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40191.
    have M19917:List.In 19917%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
    have Z19917:is_zero(Store.acc 19917%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M19917 Logic.eq_refl).
    have N40193:=S.row_value view false(S.Branch (40193%num) (19917%num) (40196%num) (Some (40195%num)) 19 15 (190,39))ltac:(unfold S.rows,S.rows0;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40193.
    have M20856:List.In 20856%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
    have Z20856:is_zero(Store.acc 20856%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20856 Logic.eq_refl).
    have N40195:=S.row_value view false(S.Branch (40195%num) (20856%num) (40198%num) (Some (40197%num)) 19 15 (190,38))ltac:(unfold S.rows,S.rows0;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40195.
    have M20863:List.In 20863%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
    have Z20863:is_zero(Store.acc 20863%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20863 Logic.eq_refl).
    have N40197:=S.row_value view false(S.Branch (40197%num) (20863%num) (40200%num) (Some (40199%num)) 19 15 (190,37))ltac:(unfold S.rows,S.rows0;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40197.
    have M20870:List.In 20870%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
    have Z20870:is_zero(Store.acc 20870%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20870 Logic.eq_refl).
    have N40199:=S.row_value view false(S.Branch (40199%num) (20870%num) (40202%num) (Some (40201%num)) 19 15 (190,36))ltac:(unfold S.rows,S.rows0;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40199.
    have M21070:List.In 21070%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
    have Z21070:is_zero(Store.acc 21070%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M21070 Logic.eq_refl).
    have N40201:=S.row_value view false(S.Branch (40201%num) (21070%num) (40204%num) (Some (40203%num)) 19 15 (190,35))ltac:(unfold S.rows,S.rows0;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40201.
    have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22386 Logic.eq_refl).
    have N40203:=S.row_value view false(S.Branch (40203%num) (22386%num) (40206%num) (Some (40205%num)) 19 15 (190,34))ltac:(unfold S.rows,S.rows0;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40203.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22472 Logic.eq_refl).
    have N40205:=S.row_value view false(S.Branch (40205%num) (22472%num) (40208%num) (Some (40207%num)) 19 15 (190,33))ltac:(unfold S.rows,S.rows0;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40205.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22568 Logic.eq_refl).
    have N40207:=S.row_value view false(S.Branch (40207%num) (22568%num) (40210%num) (Some (40209%num)) 19 15 (190,32))ltac:(unfold S.rows,S.rows0;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40207.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22654 Logic.eq_refl).
    have N40209:=S.row_value view false(S.Branch (40209%num) (22654%num) (40212%num) (Some (40211%num)) 19 15 (190,31))ltac:(unfold S.rows,S.rows0;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40209.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22754 Logic.eq_refl).
    have N40211:=S.row_value view false(S.Branch (40211%num) (22754%num) (40214%num) (Some (40213%num)) 19 15 (190,30))ltac:(unfold S.rows,S.rows0;do 15 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40211.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22838 Logic.eq_refl).
    have N40213:=S.row_value view false(S.Branch (40213%num) (22838%num) (40216%num) (Some (40215%num)) 19 15 (190,29))ltac:(unfold S.rows,S.rows0;do 16 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40213.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22919 Logic.eq_refl).
    have N40215:=S.row_value view false(S.Branch (40215%num) (22919%num) (40218%num) (Some (40217%num)) 19 15 (190,28))ltac:(unfold S.rows,S.rows0;do 17 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40215.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23013 Logic.eq_refl).
    have N40217:=S.row_value view false(S.Branch (40217%num) (23013%num) (40220%num) (Some (40219%num)) 19 15 (190,27))ltac:(unfold S.rows,S.rows0;do 18 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40217.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23094 Logic.eq_refl).
    have N40219:=S.row_value view false(S.Branch (40219%num) (23094%num) (40222%num) (Some (40221%num)) 19 15 (190,26))ltac:(unfold S.rows,S.rows0;do 19 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40219.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23191 Logic.eq_refl).
    have N40221:=S.row_value view false(S.Branch (40221%num) (23191%num) (40224%num) (Some (40223%num)) 19 15 (190,25))ltac:(unfold S.rows,S.rows0;do 20 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40221.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23269 Logic.eq_refl).
    have N40223:=S.row_value view false(S.Branch (40223%num) (23269%num) (40226%num) (Some (40225%num)) 19 15 (190,24))ltac:(unfold S.rows,S.rows0;do 21 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40223.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23352 Logic.eq_refl).
    have N40225:=S.row_value view false(S.Branch (40225%num) (23352%num) (40228%num) (Some (40227%num)) 19 15 (190,23))ltac:(unfold S.rows,S.rows0;do 22 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40225.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23433 Logic.eq_refl).
    have N40227:=S.row_value view false(S.Branch (40227%num) (23433%num) (40230%num) (Some (40229%num)) 19 15 (190,22))ltac:(unfold S.rows,S.rows0;do 23 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40227.
    have M23817:List.In 23817%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
    have Z23817:is_zero(Store.acc 23817%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23817 Logic.eq_refl).
    have N40229:=S.row_value view false(S.Branch (40229%num) (23817%num) (40232%num) (Some (40231%num)) 11 7 (190,21))ltac:(unfold S.rows,S.rows0;do 24 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40229.
    have M24778:List.In 24778%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
    have Z24778:is_zero(Store.acc 24778%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M24778 Logic.eq_refl).
    have N40231:=S.row_value view false(S.Branch (40231%num) (24778%num) (40234%num) (Some (40233%num)) 11 7 (190,20))ltac:(unfold S.rows,S.rows0;do 25 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40231.
    have M25087:List.In 25087%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
    have Z25087:is_zero(Store.acc 25087%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M25087 Logic.eq_refl).
    have N40233:=S.row_value view false(S.Branch (40233%num) (25087%num) (40236%num) (Some (40235%num)) 11 7 (190,19))ltac:(unfold S.rows,S.rows0;do 26 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40233.
    have M25679:List.In 25679%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25679)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 42 right;left;reflexivity. }
    have Z25679:is_zero(Store.acc 25679%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M25679 Logic.eq_refl).
    have N40235:=S.row_value view false(S.Branch (40235%num) (25679%num) (40238%num) (Some (40237%num)) 11 7 (190,18))ltac:(unfold S.rows,S.rows0;do 27 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40235.
    have N40237:=S.row_value view false(S.Branch (40237%num) (25755%num) (40240%num) (Some (40239%num)) 11 7 (190,17))ltac:(unfold S.rows,S.rows0;do 28 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40237.
    rewrite N40182 N40183 N40185 N40187 N40189 N40191 N40193 N40195 N40197 N40199 N40201 N40203 N40205 N40207 N40209 N40211 N40213 N40215 N40217 N40219 N40221 N40223 N40225 N40227 N40229 N40231 N40233 N40235 N40237 Z15269 Z15276 Z16207 Z17133 Z18066 Z18992 Z19917 Z20856 Z20863 Z20870 Z21070 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z23817 Z24778 Z25087 Z25679 Active.
    rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40240 view).
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
    -  have M15269:List.In 15269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
    have Z15269:is_zero(Store.acc 15269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M15269 Logic.eq_refl).
    have N40182:=S.row_value view false(S.Branch (40182%num) (15269%num) (40184%num) (Some (40183%num)) 19 15 (190,45))ltac:(unfold S.rows,S.rows0;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40182.
    have M15276:List.In 15276%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
    have Z15276:is_zero(Store.acc 15276%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M15276 Logic.eq_refl).
    have N40183:=S.row_value view false(S.Branch (40183%num) (15276%num) (40186%num) (Some (40185%num)) 19 15 (190,44))ltac:(unfold S.rows,S.rows0;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40183.
    have M16207:List.In 16207%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
    have Z16207:is_zero(Store.acc 16207%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M16207 Logic.eq_refl).
    have N40185:=S.row_value view false(S.Branch (40185%num) (16207%num) (40188%num) (Some (40187%num)) 19 15 (190,43))ltac:(unfold S.rows,S.rows0;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40185.
    have M17133:List.In 17133%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
    have Z17133:is_zero(Store.acc 17133%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M17133 Logic.eq_refl).
    have N40187:=S.row_value view false(S.Branch (40187%num) (17133%num) (40190%num) (Some (40189%num)) 19 15 (190,42))ltac:(unfold S.rows,S.rows0;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40187.
    have M18066:List.In 18066%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
    have Z18066:is_zero(Store.acc 18066%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M18066 Logic.eq_refl).
    have N40189:=S.row_value view false(S.Branch (40189%num) (18066%num) (40192%num) (Some (40191%num)) 19 15 (190,41))ltac:(unfold S.rows,S.rows0;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40189.
    have M18992:List.In 18992%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
    have Z18992:is_zero(Store.acc 18992%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M18992 Logic.eq_refl).
    have N40191:=S.row_value view false(S.Branch (40191%num) (18992%num) (40194%num) (Some (40193%num)) 19 15 (190,40))ltac:(unfold S.rows,S.rows0;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40191.
    have M19917:List.In 19917%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
    have Z19917:is_zero(Store.acc 19917%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M19917 Logic.eq_refl).
    have N40193:=S.row_value view false(S.Branch (40193%num) (19917%num) (40196%num) (Some (40195%num)) 19 15 (190,39))ltac:(unfold S.rows,S.rows0;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40193.
    have M20856:List.In 20856%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
    have Z20856:is_zero(Store.acc 20856%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20856 Logic.eq_refl).
    have N40195:=S.row_value view false(S.Branch (40195%num) (20856%num) (40198%num) (Some (40197%num)) 19 15 (190,38))ltac:(unfold S.rows,S.rows0;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40195.
    have M20863:List.In 20863%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
    have Z20863:is_zero(Store.acc 20863%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20863 Logic.eq_refl).
    have N40197:=S.row_value view false(S.Branch (40197%num) (20863%num) (40200%num) (Some (40199%num)) 19 15 (190,37))ltac:(unfold S.rows,S.rows0;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40197.
    have M20870:List.In 20870%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
    have Z20870:is_zero(Store.acc 20870%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20870 Logic.eq_refl).
    have N40199:=S.row_value view false(S.Branch (40199%num) (20870%num) (40202%num) (Some (40201%num)) 19 15 (190,36))ltac:(unfold S.rows,S.rows0;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40199.
    have M21070:List.In 21070%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
    have Z21070:is_zero(Store.acc 21070%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M21070 Logic.eq_refl).
    have N40201:=S.row_value view false(S.Branch (40201%num) (21070%num) (40204%num) (Some (40203%num)) 19 15 (190,35))ltac:(unfold S.rows,S.rows0;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40201.
    have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22386 Logic.eq_refl).
    have N40203:=S.row_value view false(S.Branch (40203%num) (22386%num) (40206%num) (Some (40205%num)) 19 15 (190,34))ltac:(unfold S.rows,S.rows0;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40203.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22472 Logic.eq_refl).
    have N40205:=S.row_value view false(S.Branch (40205%num) (22472%num) (40208%num) (Some (40207%num)) 19 15 (190,33))ltac:(unfold S.rows,S.rows0;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40205.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22568 Logic.eq_refl).
    have N40207:=S.row_value view false(S.Branch (40207%num) (22568%num) (40210%num) (Some (40209%num)) 19 15 (190,32))ltac:(unfold S.rows,S.rows0;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40207.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22654 Logic.eq_refl).
    have N40209:=S.row_value view false(S.Branch (40209%num) (22654%num) (40212%num) (Some (40211%num)) 19 15 (190,31))ltac:(unfold S.rows,S.rows0;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40209.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22754 Logic.eq_refl).
    have N40211:=S.row_value view false(S.Branch (40211%num) (22754%num) (40214%num) (Some (40213%num)) 19 15 (190,30))ltac:(unfold S.rows,S.rows0;do 15 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40211.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22838 Logic.eq_refl).
    have N40213:=S.row_value view false(S.Branch (40213%num) (22838%num) (40216%num) (Some (40215%num)) 19 15 (190,29))ltac:(unfold S.rows,S.rows0;do 16 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40213.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22919 Logic.eq_refl).
    have N40215:=S.row_value view false(S.Branch (40215%num) (22919%num) (40218%num) (Some (40217%num)) 19 15 (190,28))ltac:(unfold S.rows,S.rows0;do 17 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40215.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23013 Logic.eq_refl).
    have N40217:=S.row_value view false(S.Branch (40217%num) (23013%num) (40220%num) (Some (40219%num)) 19 15 (190,27))ltac:(unfold S.rows,S.rows0;do 18 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40217.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23094 Logic.eq_refl).
    have N40219:=S.row_value view false(S.Branch (40219%num) (23094%num) (40222%num) (Some (40221%num)) 19 15 (190,26))ltac:(unfold S.rows,S.rows0;do 19 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40219.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23191 Logic.eq_refl).
    have N40221:=S.row_value view false(S.Branch (40221%num) (23191%num) (40224%num) (Some (40223%num)) 19 15 (190,25))ltac:(unfold S.rows,S.rows0;do 20 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40221.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23269 Logic.eq_refl).
    have N40223:=S.row_value view false(S.Branch (40223%num) (23269%num) (40226%num) (Some (40225%num)) 19 15 (190,24))ltac:(unfold S.rows,S.rows0;do 21 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40223.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23352 Logic.eq_refl).
    have N40225:=S.row_value view false(S.Branch (40225%num) (23352%num) (40228%num) (Some (40227%num)) 19 15 (190,23))ltac:(unfold S.rows,S.rows0;do 22 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40225.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23433 Logic.eq_refl).
    have N40227:=S.row_value view false(S.Branch (40227%num) (23433%num) (40230%num) (Some (40229%num)) 19 15 (190,22))ltac:(unfold S.rows,S.rows0;do 23 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40227.
    have M23817:List.In 23817%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
    have Z23817:is_zero(Store.acc 23817%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23817 Logic.eq_refl).
    have N40229:=S.row_value view false(S.Branch (40229%num) (23817%num) (40232%num) (Some (40231%num)) 11 7 (190,21))ltac:(unfold S.rows,S.rows0;do 24 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40229.
    have M24778:List.In 24778%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
    have Z24778:is_zero(Store.acc 24778%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M24778 Logic.eq_refl).
    have N40231:=S.row_value view false(S.Branch (40231%num) (24778%num) (40234%num) (Some (40233%num)) 11 7 (190,20))ltac:(unfold S.rows,S.rows0;do 25 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40231.
    have M25087:List.In 25087%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
    have Z25087:is_zero(Store.acc 25087%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M25087 Logic.eq_refl).
    have N40233:=S.row_value view false(S.Branch (40233%num) (25087%num) (40236%num) (Some (40235%num)) 11 7 (190,19))ltac:(unfold S.rows,S.rows0;do 26 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40233.
    have N40235:=S.row_value view false(S.Branch (40235%num) (25679%num) (40238%num) (Some (40237%num)) 11 7 (190,18))ltac:(unfold S.rows,S.rows0;do 27 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N40235.
    rewrite N40182 N40183 N40185 N40187 N40189 N40191 N40193 N40195 N40197 N40199 N40201 N40203 N40205 N40207 N40209 N40211 N40213 N40215 N40217 N40219 N40221 N40223 N40225 N40227 N40229 N40231 N40233 N40235 Z15269 Z15276 Z16207 Z17133 Z18066 Z18992 Z19917 Z20856 Z20863 Z20870 Z21070 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z23817 Z24778 Z25087 Active.
    rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40238 view).
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
   Qed.
Lemma tree_1 op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc 36354%num(L.lane_store view)=extract 6 2(Store.acc 14936%num(L.lane_store view)).
Proof. move=>Active. destruct op.
 -  have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22386 Logic.eq_refl).
    have N36354:=S.row_value view true(S.Branch (36354%num) (22386%num) (36356%num) (Some (36355%num)) 24 20 (223,79))ltac:(unfold S.rows,S.rows1;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36354.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22472 Logic.eq_refl).
    have N36355:=S.row_value view true(S.Branch (36355%num) (22472%num) (36358%num) (Some (36357%num)) 24 20 (223,78))ltac:(unfold S.rows,S.rows1;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36355.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22568 Logic.eq_refl).
    have N36357:=S.row_value view true(S.Branch (36357%num) (22568%num) (36360%num) (Some (36359%num)) 24 20 (223,77))ltac:(unfold S.rows,S.rows1;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36357.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22654 Logic.eq_refl).
    have N36359:=S.row_value view true(S.Branch (36359%num) (22654%num) (36362%num) (Some (36361%num)) 24 20 (223,76))ltac:(unfold S.rows,S.rows1;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36359.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22754 Logic.eq_refl).
    have N36361:=S.row_value view true(S.Branch (36361%num) (22754%num) (36364%num) (Some (36363%num)) 24 20 (223,75))ltac:(unfold S.rows,S.rows1;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36361.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22838 Logic.eq_refl).
    have N36363:=S.row_value view true(S.Branch (36363%num) (22838%num) (36366%num) (Some (36365%num)) 24 20 (223,74))ltac:(unfold S.rows,S.rows1;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36363.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22919 Logic.eq_refl).
    have N36365:=S.row_value view true(S.Branch (36365%num) (22919%num) (36368%num) (Some (36367%num)) 24 20 (223,73))ltac:(unfold S.rows,S.rows1;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36365.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23013 Logic.eq_refl).
    have N36367:=S.row_value view true(S.Branch (36367%num) (23013%num) (36370%num) (Some (36369%num)) 24 20 (223,72))ltac:(unfold S.rows,S.rows1;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36367.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23094 Logic.eq_refl).
    have N36369:=S.row_value view true(S.Branch (36369%num) (23094%num) (36372%num) (Some (36371%num)) 24 20 (223,71))ltac:(unfold S.rows,S.rows1;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36369.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23191 Logic.eq_refl).
    have N36371:=S.row_value view true(S.Branch (36371%num) (23191%num) (36374%num) (Some (36373%num)) 24 20 (223,70))ltac:(unfold S.rows,S.rows1;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36371.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23269 Logic.eq_refl).
    have N36373:=S.row_value view true(S.Branch (36373%num) (23269%num) (36376%num) (Some (36375%num)) 24 20 (223,69))ltac:(unfold S.rows,S.rows1;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36373.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23352 Logic.eq_refl).
    have N36375:=S.row_value view true(S.Branch (36375%num) (23352%num) (36378%num) (Some (36377%num)) 24 20 (223,68))ltac:(unfold S.rows,S.rows1;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36375.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23433 Logic.eq_refl).
    have N36377:=S.row_value view true(S.Branch (36377%num) (23433%num) (36380%num) (Some (36379%num)) 24 20 (223,67))ltac:(unfold S.rows,S.rows1;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36377.
    have M24549:List.In 24549%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24549)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 38 right;left;reflexivity. }
    have Z24549:is_zero(Store.acc 24549%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M24549 Logic.eq_refl).
    have N36379:=S.row_value view true(S.Branch (36379%num) (24549%num) (36382%num) (Some (36381%num)) 6 2 (223,66))ltac:(unfold S.rows,S.rows1;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36379.
    have M25679:List.In 25679%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25679)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 42 right;left;reflexivity. }
    have Z25679:is_zero(Store.acc 25679%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M25679 Logic.eq_refl).
    have N36381:=S.row_value view true(S.Branch (36381%num) (25679%num) (36384%num) (Some (36383%num)) 6 2 (223,65))ltac:(unfold S.rows,S.rows1;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36381.
    have N36383:=S.row_value view true(S.Branch (36383%num) (25755%num) (36386%num) (Some (36385%num)) 6 2 (223,64))ltac:(unfold S.rows,S.rows1;do 15 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36383.
    rewrite N36354 N36355 N36357 N36359 N36361 N36363 N36365 N36367 N36369 N36371 N36373 N36375 N36377 N36379 N36381 N36383 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z24549 Z25679 Active.
    rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_36386 view).
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 6 2 _).
    -  have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22386 Logic.eq_refl).
    have N36354:=S.row_value view true(S.Branch (36354%num) (22386%num) (36356%num) (Some (36355%num)) 24 20 (223,79))ltac:(unfold S.rows,S.rows1;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36354.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22472 Logic.eq_refl).
    have N36355:=S.row_value view true(S.Branch (36355%num) (22472%num) (36358%num) (Some (36357%num)) 24 20 (223,78))ltac:(unfold S.rows,S.rows1;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36355.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22568 Logic.eq_refl).
    have N36357:=S.row_value view true(S.Branch (36357%num) (22568%num) (36360%num) (Some (36359%num)) 24 20 (223,77))ltac:(unfold S.rows,S.rows1;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36357.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22654 Logic.eq_refl).
    have N36359:=S.row_value view true(S.Branch (36359%num) (22654%num) (36362%num) (Some (36361%num)) 24 20 (223,76))ltac:(unfold S.rows,S.rows1;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36359.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22754 Logic.eq_refl).
    have N36361:=S.row_value view true(S.Branch (36361%num) (22754%num) (36364%num) (Some (36363%num)) 24 20 (223,75))ltac:(unfold S.rows,S.rows1;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36361.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22838 Logic.eq_refl).
    have N36363:=S.row_value view true(S.Branch (36363%num) (22838%num) (36366%num) (Some (36365%num)) 24 20 (223,74))ltac:(unfold S.rows,S.rows1;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36363.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22919 Logic.eq_refl).
    have N36365:=S.row_value view true(S.Branch (36365%num) (22919%num) (36368%num) (Some (36367%num)) 24 20 (223,73))ltac:(unfold S.rows,S.rows1;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36365.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23013 Logic.eq_refl).
    have N36367:=S.row_value view true(S.Branch (36367%num) (23013%num) (36370%num) (Some (36369%num)) 24 20 (223,72))ltac:(unfold S.rows,S.rows1;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36367.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23094 Logic.eq_refl).
    have N36369:=S.row_value view true(S.Branch (36369%num) (23094%num) (36372%num) (Some (36371%num)) 24 20 (223,71))ltac:(unfold S.rows,S.rows1;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36369.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23191 Logic.eq_refl).
    have N36371:=S.row_value view true(S.Branch (36371%num) (23191%num) (36374%num) (Some (36373%num)) 24 20 (223,70))ltac:(unfold S.rows,S.rows1;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36371.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23269 Logic.eq_refl).
    have N36373:=S.row_value view true(S.Branch (36373%num) (23269%num) (36376%num) (Some (36375%num)) 24 20 (223,69))ltac:(unfold S.rows,S.rows1;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36373.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23352 Logic.eq_refl).
    have N36375:=S.row_value view true(S.Branch (36375%num) (23352%num) (36378%num) (Some (36377%num)) 24 20 (223,68))ltac:(unfold S.rows,S.rows1;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36375.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23433 Logic.eq_refl).
    have N36377:=S.row_value view true(S.Branch (36377%num) (23433%num) (36380%num) (Some (36379%num)) 24 20 (223,67))ltac:(unfold S.rows,S.rows1;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36377.
    have M24549:List.In 24549%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24549)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 38 right;left;reflexivity. }
    have Z24549:is_zero(Store.acc 24549%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M24549 Logic.eq_refl).
    have N36379:=S.row_value view true(S.Branch (36379%num) (24549%num) (36382%num) (Some (36381%num)) 6 2 (223,66))ltac:(unfold S.rows,S.rows1;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36379.
    have N36381:=S.row_value view true(S.Branch (36381%num) (25679%num) (36384%num) (Some (36383%num)) 6 2 (223,65))ltac:(unfold S.rows,S.rows1;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N36381.
    rewrite N36354 N36355 N36357 N36359 N36361 N36363 N36365 N36367 N36369 N36371 N36373 N36375 N36377 N36379 N36381 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z24549 Active.
    rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_36384 view).
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 6 2 _).
   Qed.
Theorem actual_source_indices op:
 is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->
 Store.acc 21679%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)) /\
 Store.acc 36247%num(L.lane_store view)=extract 6 2(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=Pat.active_instruction view op Active.
 have Left:=tree_0 op Active. have Right:=tree_1 op Active.
 split.
 - rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)Left Decode.
   by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
 - rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(223,81)36247%num 36353%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view true 36353%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(223,80)36353%num 36354%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view true 36354%num(or_introl Logic.eq_refl))Valid)Right Decode.
   by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 6 2 _).
Qed.
Lemma destination_tree op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc 34688%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Left _]:=actual_source_indices op Active. destruct op.
 -  have M15269:List.In 15269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
    have Z15269:is_zero(Store.acc 15269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M15269 Logic.eq_refl).
    have N34688:=D.row_value view(S.Branch (34688%num) (15269%num) (34690%num) (Some (34689%num)) 11 7 (237,126))ltac:(unfold D.rows;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34688.
    have M15276:List.In 15276%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
    have Z15276:is_zero(Store.acc 15276%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M15276 Logic.eq_refl).
    have N34689:=D.row_value view(S.Branch (34689%num) (15276%num) (34692%num) (Some (34691%num)) 11 7 (237,125))ltac:(unfold D.rows;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34689.
    have M16207:List.In 16207%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
    have Z16207:is_zero(Store.acc 16207%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M16207 Logic.eq_refl).
    have N34691:=D.row_value view(S.Branch (34691%num) (16207%num) (34694%num) (Some (34693%num)) 11 7 (237,124))ltac:(unfold D.rows;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34691.
    have M17133:List.In 17133%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
    have Z17133:is_zero(Store.acc 17133%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M17133 Logic.eq_refl).
    have N34693:=D.row_value view(S.Branch (34693%num) (17133%num) (34696%num) (Some (34695%num)) 11 7 (237,123))ltac:(unfold D.rows;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34693.
    have M18066:List.In 18066%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
    have Z18066:is_zero(Store.acc 18066%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M18066 Logic.eq_refl).
    have N34695:=D.row_value view(S.Branch (34695%num) (18066%num) (34698%num) (Some (34697%num)) 11 7 (237,122))ltac:(unfold D.rows;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34695.
    have M18992:List.In 18992%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
    have Z18992:is_zero(Store.acc 18992%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M18992 Logic.eq_refl).
    have N34697:=D.row_value view(S.Branch (34697%num) (18992%num) (34700%num) (Some (34699%num)) 11 7 (237,121))ltac:(unfold D.rows;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34697.
    have M19917:List.In 19917%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
    have Z19917:is_zero(Store.acc 19917%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M19917 Logic.eq_refl).
    have N34699:=D.row_value view(S.Branch (34699%num) (19917%num) (34702%num) (Some (34701%num)) 11 7 (237,120))ltac:(unfold D.rows;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34699.
    have M20856:List.In 20856%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
    have Z20856:is_zero(Store.acc 20856%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20856 Logic.eq_refl).
    have N34701:=D.row_value view(S.Branch (34701%num) (20856%num) (34704%num) (Some (34703%num)) 11 7 (237,119))ltac:(unfold D.rows;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34701.
    have M20863:List.In 20863%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
    have Z20863:is_zero(Store.acc 20863%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20863 Logic.eq_refl).
    have N34703:=D.row_value view(S.Branch (34703%num) (20863%num) (34706%num) (Some (34705%num)) 11 7 (237,118))ltac:(unfold D.rows;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34703.
    have M20870:List.In 20870%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
    have Z20870:is_zero(Store.acc 20870%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M20870 Logic.eq_refl).
    have N34705:=D.row_value view(S.Branch (34705%num) (20870%num) (34708%num) (Some (34707%num)) 11 7 (237,117))ltac:(unfold D.rows;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34705.
    have M21070:List.In 21070%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
    have Z21070:is_zero(Store.acc 21070%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M21070 Logic.eq_refl).
    have N34707:=D.row_value view(S.Branch (34707%num) (21070%num) (34710%num) (Some (34709%num)) 11 7 (237,116))ltac:(unfold D.rows;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34707.
    have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22386 Logic.eq_refl).
    have N34709:=D.row_value view(S.Branch (34709%num) (22386%num) (34712%num) (Some (34711%num)) 11 7 (237,115))ltac:(unfold D.rows;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34709.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22472 Logic.eq_refl).
    have N34711:=D.row_value view(S.Branch (34711%num) (22472%num) (34714%num) (Some (34713%num)) 11 7 (237,114))ltac:(unfold D.rows;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34711.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22568 Logic.eq_refl).
    have N34713:=D.row_value view(S.Branch (34713%num) (22568%num) (34716%num) (Some (34715%num)) 11 7 (237,113))ltac:(unfold D.rows;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34713.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22654 Logic.eq_refl).
    have N34715:=D.row_value view(S.Branch (34715%num) (22654%num) (34718%num) (Some (34717%num)) 11 7 (237,112))ltac:(unfold D.rows;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34715.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22754 Logic.eq_refl).
    have N34717:=D.row_value view(S.Branch (34717%num) (22754%num) (34720%num) (Some (34719%num)) 11 7 (237,111))ltac:(unfold D.rows;do 15 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34717.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22838 Logic.eq_refl).
    have N34719:=D.row_value view(S.Branch (34719%num) (22838%num) (34722%num) (Some (34721%num)) 11 7 (237,110))ltac:(unfold D.rows;do 16 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34719.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M22919 Logic.eq_refl).
    have N34721:=D.row_value view(S.Branch (34721%num) (22919%num) (34724%num) (Some (34723%num)) 11 7 (237,109))ltac:(unfold D.rows;do 17 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34721.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23013 Logic.eq_refl).
    have N34723:=D.row_value view(S.Branch (34723%num) (23013%num) (34726%num) (Some (34725%num)) 11 7 (237,108))ltac:(unfold D.rows;do 18 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34723.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23094 Logic.eq_refl).
    have N34725:=D.row_value view(S.Branch (34725%num) (23094%num) (34728%num) (Some (34727%num)) 11 7 (237,107))ltac:(unfold D.rows;do 19 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34725.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23191 Logic.eq_refl).
    have N34727:=D.row_value view(S.Branch (34727%num) (23191%num) (34730%num) (Some (34729%num)) 11 7 (237,106))ltac:(unfold D.rows;do 20 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34727.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23269 Logic.eq_refl).
    have N34729:=D.row_value view(S.Branch (34729%num) (23269%num) (34732%num) (Some (34731%num)) 11 7 (237,105))ltac:(unfold D.rows;do 21 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34729.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23352 Logic.eq_refl).
    have N34731:=D.row_value view(S.Branch (34731%num) (23352%num) (34734%num) (Some (34733%num)) 11 7 (237,104))ltac:(unfold D.rows;do 22 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34731.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23433 Logic.eq_refl).
    have N34733:=D.row_value view(S.Branch (34733%num) (23433%num) (34736%num) (Some (34735%num)) 11 7 (237,103))ltac:(unfold D.rows;do 23 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34733.
    have M23817:List.In 23817%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
    have Z23817:is_zero(Store.acc 23817%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M23817 Logic.eq_refl).
    have N34735:=D.row_value view(S.Branch (34735%num) (23817%num) (21679%num) (Some (34737%num)) 11 7 (237,102))ltac:(unfold D.rows;do 24 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34735.
    have M24778:List.In 24778%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
    have Z24778:is_zero(Store.acc 24778%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M24778 Logic.eq_refl).
    have N34737:=D.row_value view(S.Branch (34737%num) (24778%num) (21679%num) (Some (34738%num)) 11 7 (237,101))ltac:(unfold D.rows;do 25 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34737.
    have M25087:List.In 25087%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
    have Z25087:is_zero(Store.acc 25087%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M25087 Logic.eq_refl).
    have N34738:=D.row_value view(S.Branch (34738%num) (25087%num) (21679%num) (Some (34739%num)) 11 7 (237,100))ltac:(unfold D.rows;do 26 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34738.
    have M25679:List.In 25679%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25679)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 42 right;left;reflexivity. }
    have Z25679:is_zero(Store.acc 25679%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CMV Active _ M25679 Logic.eq_refl).
    have N34739:=D.row_value view(S.Branch (34739%num) (25679%num) (21679%num) (Some (34740%num)) 11 7 (237,99))ltac:(unfold D.rows;do 27 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34739.
    have N34740:=D.row_value view(S.Branch (34740%num) (25755%num) (21679%num) (Some (34741%num)) 11 7 (237,98))ltac:(unfold D.rows;do 28 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34740.
    rewrite N34688 N34689 N34691 N34693 N34695 N34697 N34699 N34701 N34703 N34705 N34707 N34709 N34711 N34713 N34715 N34717 N34719 N34721 N34723 N34725 N34727 N34729 N34731 N34733 N34735 N34737 N34738 N34739 N34740 Z15269 Z15276 Z16207 Z17133 Z18066 Z18992 Z19917 Z20856 Z20863 Z20870 Z21070 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z23817 Z24778 Z25087 Z25679 Active.
    rewrite Left.
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
    -  have M15269:List.In 15269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
    have Z15269:is_zero(Store.acc 15269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M15269 Logic.eq_refl).
    have N34688:=D.row_value view(S.Branch (34688%num) (15269%num) (34690%num) (Some (34689%num)) 11 7 (237,126))ltac:(unfold D.rows;do 0 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34688.
    have M15276:List.In 15276%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
    have Z15276:is_zero(Store.acc 15276%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M15276 Logic.eq_refl).
    have N34689:=D.row_value view(S.Branch (34689%num) (15276%num) (34692%num) (Some (34691%num)) 11 7 (237,125))ltac:(unfold D.rows;do 1 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34689.
    have M16207:List.In 16207%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
    have Z16207:is_zero(Store.acc 16207%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M16207 Logic.eq_refl).
    have N34691:=D.row_value view(S.Branch (34691%num) (16207%num) (34694%num) (Some (34693%num)) 11 7 (237,124))ltac:(unfold D.rows;do 2 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34691.
    have M17133:List.In 17133%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
    have Z17133:is_zero(Store.acc 17133%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M17133 Logic.eq_refl).
    have N34693:=D.row_value view(S.Branch (34693%num) (17133%num) (34696%num) (Some (34695%num)) 11 7 (237,123))ltac:(unfold D.rows;do 3 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34693.
    have M18066:List.In 18066%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
    have Z18066:is_zero(Store.acc 18066%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M18066 Logic.eq_refl).
    have N34695:=D.row_value view(S.Branch (34695%num) (18066%num) (34698%num) (Some (34697%num)) 11 7 (237,122))ltac:(unfold D.rows;do 4 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34695.
    have M18992:List.In 18992%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
    have Z18992:is_zero(Store.acc 18992%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M18992 Logic.eq_refl).
    have N34697:=D.row_value view(S.Branch (34697%num) (18992%num) (34700%num) (Some (34699%num)) 11 7 (237,121))ltac:(unfold D.rows;do 5 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34697.
    have M19917:List.In 19917%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
    have Z19917:is_zero(Store.acc 19917%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M19917 Logic.eq_refl).
    have N34699:=D.row_value view(S.Branch (34699%num) (19917%num) (34702%num) (Some (34701%num)) 11 7 (237,120))ltac:(unfold D.rows;do 6 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34699.
    have M20856:List.In 20856%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
    have Z20856:is_zero(Store.acc 20856%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20856 Logic.eq_refl).
    have N34701:=D.row_value view(S.Branch (34701%num) (20856%num) (34704%num) (Some (34703%num)) 11 7 (237,119))ltac:(unfold D.rows;do 7 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34701.
    have M20863:List.In 20863%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
    have Z20863:is_zero(Store.acc 20863%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20863 Logic.eq_refl).
    have N34703:=D.row_value view(S.Branch (34703%num) (20863%num) (34706%num) (Some (34705%num)) 11 7 (237,118))ltac:(unfold D.rows;do 8 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34703.
    have M20870:List.In 20870%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
    have Z20870:is_zero(Store.acc 20870%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M20870 Logic.eq_refl).
    have N34705:=D.row_value view(S.Branch (34705%num) (20870%num) (34708%num) (Some (34707%num)) 11 7 (237,117))ltac:(unfold D.rows;do 9 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34705.
    have M21070:List.In 21070%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
    have Z21070:is_zero(Store.acc 21070%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M21070 Logic.eq_refl).
    have N34707:=D.row_value view(S.Branch (34707%num) (21070%num) (34710%num) (Some (34709%num)) 11 7 (237,116))ltac:(unfold D.rows;do 10 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34707.
    have M22386:List.In 22386%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
    have Z22386:is_zero(Store.acc 22386%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22386 Logic.eq_refl).
    have N34709:=D.row_value view(S.Branch (34709%num) (22386%num) (34712%num) (Some (34711%num)) 11 7 (237,115))ltac:(unfold D.rows;do 11 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34709.
    have M22472:List.In 22472%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
    have Z22472:is_zero(Store.acc 22472%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22472 Logic.eq_refl).
    have N34711:=D.row_value view(S.Branch (34711%num) (22472%num) (34714%num) (Some (34713%num)) 11 7 (237,114))ltac:(unfold D.rows;do 12 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34711.
    have M22568:List.In 22568%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
    have Z22568:is_zero(Store.acc 22568%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22568 Logic.eq_refl).
    have N34713:=D.row_value view(S.Branch (34713%num) (22568%num) (34716%num) (Some (34715%num)) 11 7 (237,113))ltac:(unfold D.rows;do 13 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34713.
    have M22654:List.In 22654%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
    have Z22654:is_zero(Store.acc 22654%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22654 Logic.eq_refl).
    have N34715:=D.row_value view(S.Branch (34715%num) (22654%num) (34718%num) (Some (34717%num)) 11 7 (237,112))ltac:(unfold D.rows;do 14 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34715.
    have M22754:List.In 22754%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
    have Z22754:is_zero(Store.acc 22754%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22754 Logic.eq_refl).
    have N34717:=D.row_value view(S.Branch (34717%num) (22754%num) (34720%num) (Some (34719%num)) 11 7 (237,111))ltac:(unfold D.rows;do 15 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34717.
    have M22838:List.In 22838%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
    have Z22838:is_zero(Store.acc 22838%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22838 Logic.eq_refl).
    have N34719:=D.row_value view(S.Branch (34719%num) (22838%num) (34722%num) (Some (34721%num)) 11 7 (237,110))ltac:(unfold D.rows;do 16 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34719.
    have M22919:List.In 22919%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
    have Z22919:is_zero(Store.acc 22919%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M22919 Logic.eq_refl).
    have N34721:=D.row_value view(S.Branch (34721%num) (22919%num) (34724%num) (Some (34723%num)) 11 7 (237,109))ltac:(unfold D.rows;do 17 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34721.
    have M23013:List.In 23013%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
    have Z23013:is_zero(Store.acc 23013%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23013 Logic.eq_refl).
    have N34723:=D.row_value view(S.Branch (34723%num) (23013%num) (34726%num) (Some (34725%num)) 11 7 (237,108))ltac:(unfold D.rows;do 18 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34723.
    have M23094:List.In 23094%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
    have Z23094:is_zero(Store.acc 23094%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23094 Logic.eq_refl).
    have N34725:=D.row_value view(S.Branch (34725%num) (23094%num) (34728%num) (Some (34727%num)) 11 7 (237,107))ltac:(unfold D.rows;do 19 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34725.
    have M23191:List.In 23191%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
    have Z23191:is_zero(Store.acc 23191%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23191 Logic.eq_refl).
    have N34727:=D.row_value view(S.Branch (34727%num) (23191%num) (34730%num) (Some (34729%num)) 11 7 (237,106))ltac:(unfold D.rows;do 20 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34727.
    have M23269:List.In 23269%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
    have Z23269:is_zero(Store.acc 23269%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23269 Logic.eq_refl).
    have N34729:=D.row_value view(S.Branch (34729%num) (23269%num) (34732%num) (Some (34731%num)) 11 7 (237,105))ltac:(unfold D.rows;do 21 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34729.
    have M23352:List.In 23352%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
    have Z23352:is_zero(Store.acc 23352%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23352 Logic.eq_refl).
    have N34731:=D.row_value view(S.Branch (34731%num) (23352%num) (34734%num) (Some (34733%num)) 11 7 (237,104))ltac:(unfold D.rows;do 22 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34731.
    have M23433:List.In 23433%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
    have Z23433:is_zero(Store.acc 23433%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23433 Logic.eq_refl).
    have N34733:=D.row_value view(S.Branch (34733%num) (23433%num) (34736%num) (Some (34735%num)) 11 7 (237,103))ltac:(unfold D.rows;do 23 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34733.
    have M23817:List.In 23817%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
    have Z23817:is_zero(Store.acc 23817%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M23817 Logic.eq_refl).
    have N34735:=D.row_value view(S.Branch (34735%num) (23817%num) (21679%num) (Some (34737%num)) 11 7 (237,102))ltac:(unfold D.rows;do 24 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34735.
    have M24778:List.In 24778%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
    have Z24778:is_zero(Store.acc 24778%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M24778 Logic.eq_refl).
    have N34737:=D.row_value view(S.Branch (34737%num) (24778%num) (21679%num) (Some (34738%num)) 11 7 (237,101))ltac:(unfold D.rows;do 25 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34737.
    have M25087:List.In 25087%num G.targets.
    { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
    have Z25087:is_zero(Store.acc 25087%num(L.lane_store view))=true by rewrite(E.family_excludes view O.CADD Active _ M25087 Logic.eq_refl).
    have N34738:=D.row_value view(S.Branch (34738%num) (25087%num) (21679%num) (Some (34739%num)) 11 7 (237,100))ltac:(unfold D.rows;do 26 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34738.
    have N34739:=D.row_value view(S.Branch (34739%num) (25679%num) (21679%num) (Some (34740%num)) 11 7 (237,99))ltac:(unfold D.rows;do 27 right;left;reflexivity).
    unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N34739.
    rewrite N34688 N34689 N34691 N34693 N34695 N34697 N34699 N34701 N34703 N34705 N34707 N34709 N34711 N34713 N34715 N34717 N34719 N34721 N34723 N34725 N34727 N34729 N34731 N34733 N34735 N34737 N34738 N34739 Z15269 Z15276 Z16207 Z17133 Z18066 Z18992 Z19917 Z20856 Z20863 Z20870 Z21070 Z22386 Z22472 Z22568 Z22654 Z22754 Z22838 Z22919 Z23013 Z23094 Z23191 Z23269 Z23352 Z23433 Z23817 Z24778 Z25087 Active.
    rewrite Left.
    by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
   Qed.
Theorem actual_destination op:is_zero(Store.acc(F.guard op)(L.lane_store view))=false ->Store.acc 15936%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=Pat.active_instruction view op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree op Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Definition left_port:=nth(I.ReadPort 0%num[::]0%num)I.ports 7.
Definition right_port:=nth(I.ReadPort 0%num[::]0%num)I.ports 1.
Theorem actual_reads:
 Store.acc 23898%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(I.bank_identifier(to_nat(Store.acc 15936%num(L.lane_store view))))(L.lane_store view)) /\
 Store.acc 22466%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(I.bank_identifier(to_nat(Store.acc 36247%num(L.lane_store view))))(L.lane_store view)).
Proof. split.
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read left_port view ltac:(unfold left_port,I.ports;do 7 right;left;reflexivity)).
 - exact(ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read right_port view ltac:(unfold right_port,I.ports;right;left;reflexivity)).
Qed.
End Actual.
End CRegisterAddReferenceReads.
