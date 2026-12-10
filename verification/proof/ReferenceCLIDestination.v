From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceCLIGuardExclusion CBasicImmediateReferenceSelection ReferenceRFStandardSources ReferenceBitwiseDestination ReferenceBitwiseImmediateI ReferenceRFStandardSourceLeaves.
Module ReferenceCLIDestination.
Module S:=ReferenceRFStandardSources.ReferenceRFStandardSources.
Module D:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma off id:
 is_zero(Store.acc 26604%num(L.lane_store view))=false ->List.In id G.targets ->id!=26604%num ->is_zero(Store.acc id(L.lane_store view))=true.
Proof. move=>Active Member Different. by rewrite(ReferenceCLIGuardExclusion.ReferenceCLIGuardExclusion.family_excludes view Active id Member Different). Qed.
Lemma source_tree:is_zero(Store.acc 26604%num(L.lane_store view))=false ->Store.acc 40182%num(L.lane_store view)=extract 11 7(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active.
 have M15269:List.In 15269%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
 have Z15269:=off 15269%num Active M15269 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40182%num) (15269%num) (40184%num) (Some (40183%num)) 19 15 (190,45)) ltac:(unfold S.rows,S.rows0;do 0 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z15269. clear N.
 have M15276:List.In 15276%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
 have Z15276:=off 15276%num Active M15276 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40183%num) (15276%num) (40186%num) (Some (40185%num)) 19 15 (190,44)) ltac:(unfold S.rows,S.rows0;do 1 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z15276. clear N.
 have M16207:List.In 16207%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
 have Z16207:=off 16207%num Active M16207 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40185%num) (16207%num) (40188%num) (Some (40187%num)) 19 15 (190,43)) ltac:(unfold S.rows,S.rows0;do 2 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z16207. clear N.
 have M17133:List.In 17133%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
 have Z17133:=off 17133%num Active M17133 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40187%num) (17133%num) (40190%num) (Some (40189%num)) 19 15 (190,42)) ltac:(unfold S.rows,S.rows0;do 3 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z17133. clear N.
 have M18066:List.In 18066%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
 have Z18066:=off 18066%num Active M18066 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40189%num) (18066%num) (40192%num) (Some (40191%num)) 19 15 (190,41)) ltac:(unfold S.rows,S.rows0;do 4 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z18066. clear N.
 have M18992:List.In 18992%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
 have Z18992:=off 18992%num Active M18992 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40191%num) (18992%num) (40194%num) (Some (40193%num)) 19 15 (190,40)) ltac:(unfold S.rows,S.rows0;do 5 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z18992. clear N.
 have M19917:List.In 19917%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
 have Z19917:=off 19917%num Active M19917 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40193%num) (19917%num) (40196%num) (Some (40195%num)) 19 15 (190,39)) ltac:(unfold S.rows,S.rows0;do 6 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z19917. clear N.
 have M20856:List.In 20856%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
 have Z20856:=off 20856%num Active M20856 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40195%num) (20856%num) (40198%num) (Some (40197%num)) 19 15 (190,38)) ltac:(unfold S.rows,S.rows0;do 7 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20856. clear N.
 have M20863:List.In 20863%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
 have Z20863:=off 20863%num Active M20863 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40197%num) (20863%num) (40200%num) (Some (40199%num)) 19 15 (190,37)) ltac:(unfold S.rows,S.rows0;do 8 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20863. clear N.
 have M20870:List.In 20870%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
 have Z20870:=off 20870%num Active M20870 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40199%num) (20870%num) (40202%num) (Some (40201%num)) 19 15 (190,36)) ltac:(unfold S.rows,S.rows0;do 9 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20870. clear N.
 have M21070:List.In 21070%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
 have Z21070:=off 21070%num Active M21070 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40201%num) (21070%num) (40204%num) (Some (40203%num)) 19 15 (190,35)) ltac:(unfold S.rows,S.rows0;do 10 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z21070. clear N.
 have M22386:List.In 22386%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
 have Z22386:=off 22386%num Active M22386 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40203%num) (22386%num) (40206%num) (Some (40205%num)) 19 15 (190,34)) ltac:(unfold S.rows,S.rows0;do 11 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22386. clear N.
 have M22472:List.In 22472%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
 have Z22472:=off 22472%num Active M22472 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40205%num) (22472%num) (40208%num) (Some (40207%num)) 19 15 (190,33)) ltac:(unfold S.rows,S.rows0;do 12 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22472. clear N.
 have M22568:List.In 22568%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
 have Z22568:=off 22568%num Active M22568 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40207%num) (22568%num) (40210%num) (Some (40209%num)) 19 15 (190,32)) ltac:(unfold S.rows,S.rows0;do 13 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22568. clear N.
 have M22654:List.In 22654%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
 have Z22654:=off 22654%num Active M22654 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40209%num) (22654%num) (40212%num) (Some (40211%num)) 19 15 (190,31)) ltac:(unfold S.rows,S.rows0;do 14 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22654. clear N.
 have M22754:List.In 22754%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
 have Z22754:=off 22754%num Active M22754 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40211%num) (22754%num) (40214%num) (Some (40213%num)) 19 15 (190,30)) ltac:(unfold S.rows,S.rows0;do 15 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22754. clear N.
 have M22838:List.In 22838%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
 have Z22838:=off 22838%num Active M22838 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40213%num) (22838%num) (40216%num) (Some (40215%num)) 19 15 (190,29)) ltac:(unfold S.rows,S.rows0;do 16 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22838. clear N.
 have M22919:List.In 22919%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
 have Z22919:=off 22919%num Active M22919 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40215%num) (22919%num) (40218%num) (Some (40217%num)) 19 15 (190,28)) ltac:(unfold S.rows,S.rows0;do 17 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22919. clear N.
 have M23013:List.In 23013%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
 have Z23013:=off 23013%num Active M23013 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40217%num) (23013%num) (40220%num) (Some (40219%num)) 19 15 (190,27)) ltac:(unfold S.rows,S.rows0;do 18 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23013. clear N.
 have M23094:List.In 23094%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
 have Z23094:=off 23094%num Active M23094 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40219%num) (23094%num) (40222%num) (Some (40221%num)) 19 15 (190,26)) ltac:(unfold S.rows,S.rows0;do 19 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23094. clear N.
 have M23191:List.In 23191%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
 have Z23191:=off 23191%num Active M23191 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40221%num) (23191%num) (40224%num) (Some (40223%num)) 19 15 (190,25)) ltac:(unfold S.rows,S.rows0;do 20 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23191. clear N.
 have M23269:List.In 23269%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
 have Z23269:=off 23269%num Active M23269 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40223%num) (23269%num) (40226%num) (Some (40225%num)) 19 15 (190,24)) ltac:(unfold S.rows,S.rows0;do 21 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23269. clear N.
 have M23352:List.In 23352%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
 have Z23352:=off 23352%num Active M23352 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40225%num) (23352%num) (40228%num) (Some (40227%num)) 19 15 (190,23)) ltac:(unfold S.rows,S.rows0;do 22 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23352. clear N.
 have M23433:List.In 23433%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
 have Z23433:=off 23433%num Active M23433 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40227%num) (23433%num) (40230%num) (Some (40229%num)) 19 15 (190,22)) ltac:(unfold S.rows,S.rows0;do 23 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23433. clear N.
 have M23817:List.In 23817%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
 have Z23817:=off 23817%num Active M23817 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40229%num) (23817%num) (40232%num) (Some (40231%num)) 11 7 (190,21)) ltac:(unfold S.rows,S.rows0;do 24 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23817. clear N.
 have M24778:List.In 24778%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
 have Z24778:=off 24778%num Active M24778 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40231%num) (24778%num) (40234%num) (Some (40233%num)) 11 7 (190,20)) ltac:(unfold S.rows,S.rows0;do 25 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z24778. clear N.
 have M25087:List.In 25087%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
 have Z25087:=off 25087%num Active M25087 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40233%num) (25087%num) (40236%num) (Some (40235%num)) 11 7 (190,19)) ltac:(unfold S.rows,S.rows0;do 26 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25087. clear N.
 have M25679:List.In 25679%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25679)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 42 right;left;reflexivity. }
 have Z25679:=off 25679%num Active M25679 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40235%num) (25679%num) (40238%num) (Some (40237%num)) 11 7 (190,18)) ltac:(unfold S.rows,S.rows0;do 27 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25679. clear N.
 have M25755:List.In 25755%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25755)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 43 right;left;reflexivity. }
 have Z25755:=off 25755%num Active M25755 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40237%num) (25755%num) (40240%num) (Some (40239%num)) 11 7 (190,17)) ltac:(unfold S.rows,S.rows0;do 28 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25755. clear N.
 have M26176:List.In 26176%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26176)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 47 right;left;reflexivity. }
 have Z26176:=off 26176%num Active M26176 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40239%num) (26176%num) (40242%num) (Some (40241%num)) 11 7 (190,16)) ltac:(unfold S.rows,S.rows0;do 29 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26176. clear N.
 have M26351:List.In 26351%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26351)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 49 right;left;reflexivity. }
 have Z26351:=off 26351%num Active M26351 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40241%num) (26351%num) (40244%num) (Some (40243%num)) 11 7 (190,15)) ltac:(unfold S.rows,S.rows0;do 30 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26351. clear N.
 have M26383:List.In 26383%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26383)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 50 right;left;reflexivity. }
 have Z26383:=off 26383%num Active M26383 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40243%num) (26383%num) (40246%num) (Some (40245%num)) 11 7 (190,14)) ltac:(unfold S.rows,S.rows0;do 31 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26383. clear N.
 have M26510:List.In 26510%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26510)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 51 right;left;reflexivity. }
 have Z26510:=off 26510%num Active M26510 Logic.eq_refl.
 have N:= S.row_value view false(S.Branch (40245%num) (26510%num) (40248%num) (Some (40247%num)) 11 7 (190,13)) ltac:(unfold S.rows,S.rows0;do 32 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26510. clear N.
 have N:= S.row_value view false(S.Branch (40247%num) (26604%num) (40250%num) (Some (40249%num)) 11 7 (190,12)) ltac:(unfold S.rows,S.rows0;do 33 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Active. clear N.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaf_40250 view).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma source_index:is_zero(Store.acc 26604%num(L.lane_store view))=false ->Store.acc 21679%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid Decode]:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.active_instruction view CBasicImmediateSelection.CBasicImmediateSelection.CLI Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(190,47)21679%num 40181%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40181%num(or_intror(or_introl Logic.eq_refl))))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(190,46)40181%num 40182%num 5 Logic.eq_refl Logic.eq_refl(S.source_type view false 40182%num(or_introl Logic.eq_refl))Valid)(source_tree Active)Decode.
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma destination_tree:is_zero(Store.acc 26604%num(L.lane_store view))=false ->Store.acc 34688%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active.
 have Index:=source_index Active.
 have M15269:List.In 15269%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 9 right;left;reflexivity. }
 have Z15269:=off 15269%num Active M15269 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34688%num) (15269%num) (34690%num) (Some (34689%num)) 11 7 (237,126)) ltac:(unfold D.rows;do 0 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z15269. clear N.
 have M15276:List.In 15276%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_15276)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 10 right;left;reflexivity. }
 have Z15276:=off 15276%num Active M15276 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34689%num) (15276%num) (34692%num) (Some (34691%num)) 11 7 (237,125)) ltac:(unfold D.rows;do 1 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z15276. clear N.
 have M16207:List.In 16207%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_16207)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 11 right;left;reflexivity. }
 have Z16207:=off 16207%num Active M16207 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34691%num) (16207%num) (34694%num) (Some (34693%num)) 11 7 (237,124)) ltac:(unfold D.rows;do 2 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z16207. clear N.
 have M17133:List.In 17133%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_17133)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 12 right;left;reflexivity. }
 have Z17133:=off 17133%num Active M17133 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34693%num) (17133%num) (34696%num) (Some (34695%num)) 11 7 (237,123)) ltac:(unfold D.rows;do 3 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z17133. clear N.
 have M18066:List.In 18066%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18066)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 13 right;left;reflexivity. }
 have Z18066:=off 18066%num Active M18066 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34695%num) (18066%num) (34698%num) (Some (34697%num)) 11 7 (237,122)) ltac:(unfold D.rows;do 4 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z18066. clear N.
 have M18992:List.In 18992%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_18992)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 14 right;left;reflexivity. }
 have Z18992:=off 18992%num Active M18992 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34697%num) (18992%num) (34700%num) (Some (34699%num)) 11 7 (237,121)) ltac:(unfold D.rows;do 5 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z18992. clear N.
 have M19917:List.In 19917%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_19917)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 15 right;left;reflexivity. }
 have Z19917:=off 19917%num Active M19917 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34699%num) (19917%num) (34702%num) (Some (34701%num)) 11 7 (237,120)) ltac:(unfold D.rows;do 6 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z19917. clear N.
 have M20856:List.In 20856%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20856)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 16 right;left;reflexivity. }
 have Z20856:=off 20856%num Active M20856 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34701%num) (20856%num) (34704%num) (Some (34703%num)) 11 7 (237,119)) ltac:(unfold D.rows;do 7 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20856. clear N.
 have M20863:List.In 20863%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20863)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 17 right;left;reflexivity. }
 have Z20863:=off 20863%num Active M20863 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34703%num) (20863%num) (34706%num) (Some (34705%num)) 11 7 (237,118)) ltac:(unfold D.rows;do 8 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20863. clear N.
 have M20870:List.In 20870%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_20870)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 18 right;left;reflexivity. }
 have Z20870:=off 20870%num Active M20870 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34705%num) (20870%num) (34708%num) (Some (34707%num)) 11 7 (237,117)) ltac:(unfold D.rows;do 9 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z20870. clear N.
 have M21070:List.In 21070%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_21070)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 19 right;left;reflexivity. }
 have Z21070:=off 21070%num Active M21070 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34707%num) (21070%num) (34710%num) (Some (34709%num)) 11 7 (237,116)) ltac:(unfold D.rows;do 10 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z21070. clear N.
 have M22386:List.In 22386%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22386)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 20 right;left;reflexivity. }
 have Z22386:=off 22386%num Active M22386 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34709%num) (22386%num) (34712%num) (Some (34711%num)) 11 7 (237,115)) ltac:(unfold D.rows;do 11 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22386. clear N.
 have M22472:List.In 22472%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22472)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 21 right;left;reflexivity. }
 have Z22472:=off 22472%num Active M22472 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34711%num) (22472%num) (34714%num) (Some (34713%num)) 11 7 (237,114)) ltac:(unfold D.rows;do 12 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22472. clear N.
 have M22568:List.In 22568%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22568)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 22 right;left;reflexivity. }
 have Z22568:=off 22568%num Active M22568 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34713%num) (22568%num) (34716%num) (Some (34715%num)) 11 7 (237,113)) ltac:(unfold D.rows;do 13 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22568. clear N.
 have M22654:List.In 22654%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22654)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 23 right;left;reflexivity. }
 have Z22654:=off 22654%num Active M22654 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34715%num) (22654%num) (34718%num) (Some (34717%num)) 11 7 (237,112)) ltac:(unfold D.rows;do 14 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22654. clear N.
 have M22754:List.In 22754%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22754)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 24 right;left;reflexivity. }
 have Z22754:=off 22754%num Active M22754 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34717%num) (22754%num) (34720%num) (Some (34719%num)) 11 7 (237,111)) ltac:(unfold D.rows;do 15 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22754. clear N.
 have M22838:List.In 22838%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22838)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 25 right;left;reflexivity. }
 have Z22838:=off 22838%num Active M22838 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34719%num) (22838%num) (34722%num) (Some (34721%num)) 11 7 (237,110)) ltac:(unfold D.rows;do 16 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22838. clear N.
 have M22919:List.In 22919%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_22919)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 26 right;left;reflexivity. }
 have Z22919:=off 22919%num Active M22919 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34721%num) (22919%num) (34724%num) (Some (34723%num)) 11 7 (237,109)) ltac:(unfold D.rows;do 17 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z22919. clear N.
 have M23013:List.In 23013%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23013)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 27 right;left;reflexivity. }
 have Z23013:=off 23013%num Active M23013 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34723%num) (23013%num) (34726%num) (Some (34725%num)) 11 7 (237,108)) ltac:(unfold D.rows;do 18 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23013. clear N.
 have M23094:List.In 23094%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23094)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 28 right;left;reflexivity. }
 have Z23094:=off 23094%num Active M23094 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34725%num) (23094%num) (34728%num) (Some (34727%num)) 11 7 (237,107)) ltac:(unfold D.rows;do 19 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23094. clear N.
 have M23191:List.In 23191%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23191)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 29 right;left;reflexivity. }
 have Z23191:=off 23191%num Active M23191 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34727%num) (23191%num) (34730%num) (Some (34729%num)) 11 7 (237,106)) ltac:(unfold D.rows;do 20 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23191. clear N.
 have M23269:List.In 23269%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23269)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 30 right;left;reflexivity. }
 have Z23269:=off 23269%num Active M23269 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34729%num) (23269%num) (34732%num) (Some (34731%num)) 11 7 (237,105)) ltac:(unfold D.rows;do 21 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23269. clear N.
 have M23352:List.In 23352%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23352)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 31 right;left;reflexivity. }
 have Z23352:=off 23352%num Active M23352 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34731%num) (23352%num) (34734%num) (Some (34733%num)) 11 7 (237,104)) ltac:(unfold D.rows;do 22 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23352. clear N.
 have M23433:List.In 23433%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23433)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 32 right;left;reflexivity. }
 have Z23433:=off 23433%num Active M23433 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34733%num) (23433%num) (34736%num) (Some (34735%num)) 11 7 (237,103)) ltac:(unfold D.rows;do 23 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23433. clear N.
 have M23817:List.In 23817%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_23817)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 35 right;left;reflexivity. }
 have Z23817:=off 23817%num Active M23817 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34735%num) (23817%num) (21679%num) (Some (34737%num)) 11 7 (237,102)) ltac:(unfold D.rows;do 24 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z23817. clear N.
 have M24778:List.In 24778%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_24778)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 39 right;left;reflexivity. }
 have Z24778:=off 24778%num Active M24778 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34737%num) (24778%num) (21679%num) (Some (34738%num)) 11 7 (237,101)) ltac:(unfold D.rows;do 25 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z24778. clear N.
 have M25087:List.In 25087%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25087)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 40 right;left;reflexivity. }
 have Z25087:=off 25087%num Active M25087 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34738%num) (25087%num) (21679%num) (Some (34739%num)) 11 7 (237,100)) ltac:(unfold D.rows;do 26 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25087. clear N.
 have M25679:List.In 25679%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25679)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 42 right;left;reflexivity. }
 have Z25679:=off 25679%num Active M25679 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34739%num) (25679%num) (21679%num) (Some (34740%num)) 11 7 (237,99)) ltac:(unfold D.rows;do 27 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25679. clear N.
 have M25755:List.In 25755%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_25755)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 43 right;left;reflexivity. }
 have Z25755:=off 25755%num Active M25755 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34740%num) (25755%num) (21679%num) (Some (34741%num)) 11 7 (237,98)) ltac:(unfold D.rows;do 28 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z25755. clear N.
 have M26176:List.In 26176%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26176)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 47 right;left;reflexivity. }
 have Z26176:=off 26176%num Active M26176 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34741%num) (26176%num) (21679%num) (Some (34742%num)) 11 7 (237,97)) ltac:(unfold D.rows;do 29 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26176. clear N.
 have M26351:List.In 26351%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26351)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 49 right;left;reflexivity. }
 have Z26351:=off 26351%num Active M26351 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34742%num) (26351%num) (21679%num) (Some (34743%num)) 11 7 (237,96)) ltac:(unfold D.rows;do 30 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26351. clear N.
 have M26383:List.In 26383%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26383)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 50 right;left;reflexivity. }
 have Z26383:=off 26383%num Active M26383 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34743%num) (26383%num) (21679%num) (Some (34744%num)) 11 7 (237,95)) ltac:(unfold D.rows;do 31 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26383. clear N.
 have M26510:List.In 26510%num G.targets.
 { unfold G.targets. apply List.in_or_app. left. change(List.In(B.class_id B.row_26510)(map B.class_id B.all_rows)). apply List.in_map. unfold B.all_rows;do 51 right;left;reflexivity. }
 have Z26510:=off 26510%num Active M26510 Logic.eq_refl.
 have N:= D.row_value view (S.Branch (34744%num) (26510%num) (21679%num) (Some (34745%num)) 11 7 (237,94)) ltac:(unfold D.rows;do 32 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Z26510. clear N.
 have N:= D.row_value view (S.Branch (34745%num) (26604%num) (21679%num) (Some (34746%num)) 11 7 (237,93)) ltac:(unfold D.rows;do 33 right;left;reflexivity).
 unfold S.ready,S.tail_value,S.sink,S.control,S.leaf,S.next in N.
 rewrite N Active. clear N.
 rewrite Index. by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Theorem actual_destination:is_zero(Store.acc 26604%num(L.lane_store view))=false ->Store.acc 15936%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=CBasicImmediateReferenceSelection.CBasicImmediateReferenceSelection.active_instruction view CBasicImmediateSelection.CBasicImmediateSelection.CLI Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(238,0)15936%num 34687%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34687%num(or_intror(or_introl Logic.eq_refl))))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(237,127)34687%num 34688%num 5 Logic.eq_refl Logic.eq_refl(D.source_type view 34688%num(or_introl Logic.eq_refl))Valid)(destination_tree Active).
 by rewrite !(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
End Actual.
End ReferenceCLIDestination.
