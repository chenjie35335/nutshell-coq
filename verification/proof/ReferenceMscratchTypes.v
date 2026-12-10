From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ActualFlatEdgeView.
Module ReferenceMscratchTypes.
Import NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Local Opaque NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma frontier_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id frontier -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member.
 destruct NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check := canonical_frontier. unfold checked_frontier in Check. rewrite Run in Check.
 have Found := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP: Found => Found.
 exact (NutProof.NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id (Fuint 64) Found).
Qed.

Definition ids : seq VarOrder.T := [::(15806%num);(15805%num);(15803%num);(15804%num);(15802%num);(15800%num);(16735%num);(16734%num);(16732%num);(16733%num);(16731%num);(16729%num);(17635%num);(17634%num);(17632%num);(17633%num);(17631%num);(17629%num);(18594%num);(18593%num);(18591%num);(18592%num);(18590%num);(18588%num);(19520%num);(19519%num);(19517%num);(19518%num);(19516%num);(19514%num);(20423%num);(20422%num);(20419%num);(20421%num);(20420%num);(20418%num);(20416%num);(20093%num);(20035%num);(19940%num);(19035%num);(19216%num);(19190%num);(19132%num);(19036%num);(18109%num);(18290%num);(18264%num);(18206%num);(18110%num);(17176%num);(17331%num);(17273%num);(17177%num);(16250%num);(16431%num);(16405%num);(16347%num);(16251%num);(15319%num);(15501%num);(15475%num);(15417%num);(15320%num);(14661%num);(14573%num);(10198%num);(14660%num);(15509%num);(16439%num);(17339%num);(18298%num);(19224%num);(20102%num)].
Theorem types {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun id => TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64) ids.
Proof.
have T14660 := frontier_type view (14660%num) ltac:(unfold frontier; left; reflexivity).
have T15509 := frontier_type view (15509%num) ltac:(unfold frontier; do 1! right; left; reflexivity).
have T16439 := frontier_type view (16439%num) ltac:(unfold frontier; do 2! right; left; reflexivity).
have T17339 := frontier_type view (17339%num) ltac:(unfold frontier; do 3! right; left; reflexivity).
have T18298 := frontier_type view (18298%num) ltac:(unfold frontier; do 4! right; left; reflexivity).
have T19224 := frontier_type view (19224%num) ltac:(unfold frontier; do 5! right; left; reflexivity).
have T20102 := frontier_type view (20102%num) ltac:(unfold frontier; do 6! right; left; reflexivity).
have M15806 : List.In lo_module_0_stmt_50638 statements.
{ unfold statements. left. reflexivity. }
have T15806 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15806%num) _ (pending _ M15806)).
cbn [LoFirrtl.type_of_fexpr] in T15806.
cbn in T15806.
have M15805 : List.In lo_module_0_stmt_50639 statements.
{ unfold statements. do 1! right. left. reflexivity. }
have T15805 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15805%num) _ (pending _ M15805)).
cbn [LoFirrtl.type_of_fexpr] in T15805.
rewrite T15806 in T15805.
cbn in T15805.
have M15803 : List.In lo_module_0_stmt_50640 statements.
{ unfold statements. do 2! right. left. reflexivity. }
have T15803 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15803%num) _ (pending _ M15803)).
cbn [LoFirrtl.type_of_fexpr] in T15803.
rewrite T14660 T15805 in T15803.
cbn in T15803.
have M15804 : List.In lo_module_0_stmt_50641 statements.
{ unfold statements. do 3! right. left. reflexivity. }
have T15804 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15804%num) _ (pending _ M15804)).
cbn [LoFirrtl.type_of_fexpr] in T15804.
cbn in T15804.
have M15802 : List.In lo_module_0_stmt_50642 statements.
{ unfold statements. do 4! right. left. reflexivity. }
have T15802 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15802%num) _ (pending _ M15802)).
cbn [LoFirrtl.type_of_fexpr] in T15802.
rewrite T15509 T15804 in T15802.
cbn in T15802.
have M15800 : List.In lo_module_0_stmt_50643 statements.
{ unfold statements. do 5! right. left. reflexivity. }
have T15800 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15800%num) _ (pending _ M15800)).
cbn [LoFirrtl.type_of_fexpr] in T15800.
rewrite T15803 T15802 in T15800.
cbn in T15800.
have M16735 : List.In lo_module_0_stmt_49719 statements.
{ unfold statements. do 6! right. left. reflexivity. }
have T16735 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16735%num) _ (pending _ M16735)).
cbn [LoFirrtl.type_of_fexpr] in T16735.
cbn in T16735.
have M16734 : List.In lo_module_0_stmt_49720 statements.
{ unfold statements. do 7! right. left. reflexivity. }
have T16734 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16734%num) _ (pending _ M16734)).
cbn [LoFirrtl.type_of_fexpr] in T16734.
rewrite T16735 in T16734.
cbn in T16734.
have M16732 : List.In lo_module_0_stmt_49721 statements.
{ unfold statements. do 8! right. left. reflexivity. }
have T16732 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16732%num) _ (pending _ M16732)).
cbn [LoFirrtl.type_of_fexpr] in T16732.
rewrite T14660 T16734 in T16732.
cbn in T16732.
have M16733 : List.In lo_module_0_stmt_49722 statements.
{ unfold statements. do 9! right. left. reflexivity. }
have T16733 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16733%num) _ (pending _ M16733)).
cbn [LoFirrtl.type_of_fexpr] in T16733.
cbn in T16733.
have M16731 : List.In lo_module_0_stmt_49723 statements.
{ unfold statements. do 10! right. left. reflexivity. }
have T16731 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16731%num) _ (pending _ M16731)).
cbn [LoFirrtl.type_of_fexpr] in T16731.
rewrite T16439 T16733 in T16731.
cbn in T16731.
have M16729 : List.In lo_module_0_stmt_49724 statements.
{ unfold statements. do 11! right. left. reflexivity. }
have T16729 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16729%num) _ (pending _ M16729)).
cbn [LoFirrtl.type_of_fexpr] in T16729.
rewrite T16732 T16731 in T16729.
cbn in T16729.
have M17635 : List.In lo_module_0_stmt_48825 statements.
{ unfold statements. do 12! right. left. reflexivity. }
have T17635 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17635%num) _ (pending _ M17635)).
cbn [LoFirrtl.type_of_fexpr] in T17635.
cbn in T17635.
have M17634 : List.In lo_module_0_stmt_48826 statements.
{ unfold statements. do 13! right. left. reflexivity. }
have T17634 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17634%num) _ (pending _ M17634)).
cbn [LoFirrtl.type_of_fexpr] in T17634.
rewrite T17635 in T17634.
cbn in T17634.
have M17632 : List.In lo_module_0_stmt_48827 statements.
{ unfold statements. do 14! right. left. reflexivity. }
have T17632 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17632%num) _ (pending _ M17632)).
cbn [LoFirrtl.type_of_fexpr] in T17632.
rewrite T14660 T17634 in T17632.
cbn in T17632.
have M17633 : List.In lo_module_0_stmt_48828 statements.
{ unfold statements. do 15! right. left. reflexivity. }
have T17633 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17633%num) _ (pending _ M17633)).
cbn [LoFirrtl.type_of_fexpr] in T17633.
cbn in T17633.
have M17631 : List.In lo_module_0_stmt_48829 statements.
{ unfold statements. do 16! right. left. reflexivity. }
have T17631 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17631%num) _ (pending _ M17631)).
cbn [LoFirrtl.type_of_fexpr] in T17631.
rewrite T17339 T17633 in T17631.
cbn in T17631.
have M17629 : List.In lo_module_0_stmt_48830 statements.
{ unfold statements. do 17! right. left. reflexivity. }
have T17629 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17629%num) _ (pending _ M17629)).
cbn [LoFirrtl.type_of_fexpr] in T17629.
rewrite T17632 T17631 in T17629.
cbn in T17629.
have M18594 : List.In lo_module_0_stmt_47873 statements.
{ unfold statements. do 18! right. left. reflexivity. }
have T18594 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18594%num) _ (pending _ M18594)).
cbn [LoFirrtl.type_of_fexpr] in T18594.
cbn in T18594.
have M18593 : List.In lo_module_0_stmt_47874 statements.
{ unfold statements. do 19! right. left. reflexivity. }
have T18593 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18593%num) _ (pending _ M18593)).
cbn [LoFirrtl.type_of_fexpr] in T18593.
rewrite T18594 in T18593.
cbn in T18593.
have M18591 : List.In lo_module_0_stmt_47875 statements.
{ unfold statements. do 20! right. left. reflexivity. }
have T18591 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18591%num) _ (pending _ M18591)).
cbn [LoFirrtl.type_of_fexpr] in T18591.
rewrite T14660 T18593 in T18591.
cbn in T18591.
have M18592 : List.In lo_module_0_stmt_47876 statements.
{ unfold statements. do 21! right. left. reflexivity. }
have T18592 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18592%num) _ (pending _ M18592)).
cbn [LoFirrtl.type_of_fexpr] in T18592.
cbn in T18592.
have M18590 : List.In lo_module_0_stmt_47877 statements.
{ unfold statements. do 22! right. left. reflexivity. }
have T18590 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18590%num) _ (pending _ M18590)).
cbn [LoFirrtl.type_of_fexpr] in T18590.
rewrite T18298 T18592 in T18590.
cbn in T18590.
have M18588 : List.In lo_module_0_stmt_47878 statements.
{ unfold statements. do 23! right. left. reflexivity. }
have T18588 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18588%num) _ (pending _ M18588)).
cbn [LoFirrtl.type_of_fexpr] in T18588.
rewrite T18591 T18590 in T18588.
cbn in T18588.
have M19520 : List.In lo_module_0_stmt_46954 statements.
{ unfold statements. do 24! right. left. reflexivity. }
have T19520 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19520%num) _ (pending _ M19520)).
cbn [LoFirrtl.type_of_fexpr] in T19520.
cbn in T19520.
have M19519 : List.In lo_module_0_stmt_46955 statements.
{ unfold statements. do 25! right. left. reflexivity. }
have T19519 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19519%num) _ (pending _ M19519)).
cbn [LoFirrtl.type_of_fexpr] in T19519.
rewrite T19520 in T19519.
cbn in T19519.
have M19517 : List.In lo_module_0_stmt_46956 statements.
{ unfold statements. do 26! right. left. reflexivity. }
have T19517 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19517%num) _ (pending _ M19517)).
cbn [LoFirrtl.type_of_fexpr] in T19517.
rewrite T14660 T19519 in T19517.
cbn in T19517.
have M19518 : List.In lo_module_0_stmt_46957 statements.
{ unfold statements. do 27! right. left. reflexivity. }
have T19518 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19518%num) _ (pending _ M19518)).
cbn [LoFirrtl.type_of_fexpr] in T19518.
cbn in T19518.
have M19516 : List.In lo_module_0_stmt_46958 statements.
{ unfold statements. do 28! right. left. reflexivity. }
have T19516 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19516%num) _ (pending _ M19516)).
cbn [LoFirrtl.type_of_fexpr] in T19516.
rewrite T19224 T19518 in T19516.
cbn in T19516.
have M19514 : List.In lo_module_0_stmt_46959 statements.
{ unfold statements. do 29! right. left. reflexivity. }
have T19514 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19514%num) _ (pending _ M19514)).
cbn [LoFirrtl.type_of_fexpr] in T19514.
rewrite T19517 T19516 in T19514.
cbn in T19514.
have M20423 : List.In lo_module_0_stmt_46034 statements.
{ unfold statements. do 30! right. left. reflexivity. }
have T20423 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20423%num) _ (pending _ M20423)).
cbn [LoFirrtl.type_of_fexpr] in T20423.
cbn in T20423.
have M20422 : List.In lo_module_0_stmt_46035 statements.
{ unfold statements. do 31! right. left. reflexivity. }
have T20422 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20422%num) _ (pending _ M20422)).
cbn [LoFirrtl.type_of_fexpr] in T20422.
rewrite T20423 in T20422.
cbn in T20422.
have M20419 : List.In lo_module_0_stmt_46036 statements.
{ unfold statements. do 32! right. left. reflexivity. }
have T20419 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20419%num) _ (pending _ M20419)).
cbn [LoFirrtl.type_of_fexpr] in T20419.
rewrite T14660 T20422 in T20419.
cbn in T20419.
have M20421 : List.In lo_module_0_stmt_46038 statements.
{ unfold statements. do 33! right. left. reflexivity. }
have T20421 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20421%num) _ (pending _ M20421)).
cbn [LoFirrtl.type_of_fexpr] in T20421.
rewrite T20102 in T20421.
cbn in T20421.
have M20420 : List.In lo_module_0_stmt_46037 statements.
{ unfold statements. do 34! right. left. reflexivity. }
have T20420 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20420%num) _ (pending _ M20420)).
cbn [LoFirrtl.type_of_fexpr] in T20420.
cbn in T20420.
have M20418 : List.In lo_module_0_stmt_46039 statements.
{ unfold statements. do 35! right. left. reflexivity. }
have T20418 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20418%num) _ (pending _ M20418)).
cbn [LoFirrtl.type_of_fexpr] in T20418.
rewrite T20421 T20420 in T20418.
cbn in T20418.
have M20416 : List.In lo_module_0_stmt_46040 statements.
{ unfold statements. do 36! right. left. reflexivity. }
have T20416 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20416%num) _ (pending _ M20416)).
cbn [LoFirrtl.type_of_fexpr] in T20416.
rewrite T20419 T20418 in T20416.
cbn in T20416.
have M20093 : List.In lo_module_0_stmt_46041 statements.
{ unfold statements. do 37! right. left. reflexivity. }
have T20093 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20093%num) _ (pending _ M20093)).
cbn [LoFirrtl.type_of_fexpr] in T20093.
rewrite T20416 T14660 in T20093.
cbn in T20093.
have M20035 : List.In lo_module_0_stmt_46385 statements.
{ unfold statements. do 38! right. left. reflexivity. }
have T20035 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (20035%num) _ (pending _ M20035)).
cbn [LoFirrtl.type_of_fexpr] in T20035.
rewrite T20093 T14660 in T20035.
cbn in T20035.
have M19940 : List.In lo_module_0_stmt_46442 statements.
{ unfold statements. do 39! right. left. reflexivity. }
have T19940 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19940%num) _ (pending _ M19940)).
cbn [LoFirrtl.type_of_fexpr] in T19940.
rewrite T20035 T14660 in T19940.
cbn in T19940.
have M19035 : List.In lo_module_0_stmt_46501 statements.
{ unfold statements. do 40! right. left. reflexivity. }
have T19035 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19035%num) _ (pending _ M19035)).
cbn [LoFirrtl.type_of_fexpr] in T19035.
rewrite T19940 T14660 in T19035.
cbn in T19035.
have M19216 : List.In lo_module_0_stmt_46960 statements.
{ unfold statements. do 41! right. left. reflexivity. }
have T19216 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19216%num) _ (pending _ M19216)).
cbn [LoFirrtl.type_of_fexpr] in T19216.
rewrite T19514 T19035 in T19216.
cbn in T19216.
have M19190 : List.In lo_module_0_stmt_47279 statements.
{ unfold statements. do 42! right. left. reflexivity. }
have T19190 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19190%num) _ (pending _ M19190)).
cbn [LoFirrtl.type_of_fexpr] in T19190.
rewrite T19216 T19035 in T19190.
cbn in T19190.
have M19132 : List.In lo_module_0_stmt_47304 statements.
{ unfold statements. do 43! right. left. reflexivity. }
have T19132 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19132%num) _ (pending _ M19132)).
cbn [LoFirrtl.type_of_fexpr] in T19132.
rewrite T19190 T19035 in T19132.
cbn in T19132.
have M19036 : List.In lo_module_0_stmt_47361 statements.
{ unfold statements. do 44! right. left. reflexivity. }
have T19036 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (19036%num) _ (pending _ M19036)).
cbn [LoFirrtl.type_of_fexpr] in T19036.
rewrite T19132 T19035 in T19036.
cbn in T19036.
have M18109 : List.In lo_module_0_stmt_47420 statements.
{ unfold statements. do 45! right. left. reflexivity. }
have T18109 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18109%num) _ (pending _ M18109)).
cbn [LoFirrtl.type_of_fexpr] in T18109.
rewrite T19036 T19035 in T18109.
cbn in T18109.
have M18290 : List.In lo_module_0_stmt_47879 statements.
{ unfold statements. do 46! right. left. reflexivity. }
have T18290 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18290%num) _ (pending _ M18290)).
cbn [LoFirrtl.type_of_fexpr] in T18290.
rewrite T18588 T18109 in T18290.
cbn in T18290.
have M18264 : List.In lo_module_0_stmt_48198 statements.
{ unfold statements. do 47! right. left. reflexivity. }
have T18264 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18264%num) _ (pending _ M18264)).
cbn [LoFirrtl.type_of_fexpr] in T18264.
rewrite T18290 T18109 in T18264.
cbn in T18264.
have M18206 : List.In lo_module_0_stmt_48223 statements.
{ unfold statements. do 48! right. left. reflexivity. }
have T18206 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18206%num) _ (pending _ M18206)).
cbn [LoFirrtl.type_of_fexpr] in T18206.
rewrite T18264 T18109 in T18206.
cbn in T18206.
have M18110 : List.In lo_module_0_stmt_48280 statements.
{ unfold statements. do 49! right. left. reflexivity. }
have T18110 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (18110%num) _ (pending _ M18110)).
cbn [LoFirrtl.type_of_fexpr] in T18110.
rewrite T18206 T18109 in T18110.
cbn in T18110.
have M17176 : List.In lo_module_0_stmt_48339 statements.
{ unfold statements. do 50! right. left. reflexivity. }
have T17176 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17176%num) _ (pending _ M17176)).
cbn [LoFirrtl.type_of_fexpr] in T17176.
rewrite T18110 T18109 in T17176.
cbn in T17176.
have M17331 : List.In lo_module_0_stmt_48831 statements.
{ unfold statements. do 51! right. left. reflexivity. }
have T17331 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17331%num) _ (pending _ M17331)).
cbn [LoFirrtl.type_of_fexpr] in T17331.
rewrite T17629 T17176 in T17331.
cbn in T17331.
have M17273 : List.In lo_module_0_stmt_49150 statements.
{ unfold statements. do 52! right. left. reflexivity. }
have T17273 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17273%num) _ (pending _ M17273)).
cbn [LoFirrtl.type_of_fexpr] in T17273.
rewrite T17331 T17176 in T17273.
cbn in T17273.
have M17177 : List.In lo_module_0_stmt_49207 statements.
{ unfold statements. do 53! right. left. reflexivity. }
have T17177 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (17177%num) _ (pending _ M17177)).
cbn [LoFirrtl.type_of_fexpr] in T17177.
rewrite T17273 T17176 in T17177.
cbn in T17177.
have M16250 : List.In lo_module_0_stmt_49266 statements.
{ unfold statements. do 54! right. left. reflexivity. }
have T16250 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16250%num) _ (pending _ M16250)).
cbn [LoFirrtl.type_of_fexpr] in T16250.
rewrite T17177 T17176 in T16250.
cbn in T16250.
have M16431 : List.In lo_module_0_stmt_49725 statements.
{ unfold statements. do 55! right. left. reflexivity. }
have T16431 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16431%num) _ (pending _ M16431)).
cbn [LoFirrtl.type_of_fexpr] in T16431.
rewrite T16729 T16250 in T16431.
cbn in T16431.
have M16405 : List.In lo_module_0_stmt_50044 statements.
{ unfold statements. do 56! right. left. reflexivity. }
have T16405 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16405%num) _ (pending _ M16405)).
cbn [LoFirrtl.type_of_fexpr] in T16405.
rewrite T16431 T16250 in T16405.
cbn in T16405.
have M16347 : List.In lo_module_0_stmt_50069 statements.
{ unfold statements. do 57! right. left. reflexivity. }
have T16347 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16347%num) _ (pending _ M16347)).
cbn [LoFirrtl.type_of_fexpr] in T16347.
rewrite T16405 T16250 in T16347.
cbn in T16347.
have M16251 : List.In lo_module_0_stmt_50126 statements.
{ unfold statements. do 58! right. left. reflexivity. }
have T16251 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (16251%num) _ (pending _ M16251)).
cbn [LoFirrtl.type_of_fexpr] in T16251.
rewrite T16347 T16250 in T16251.
cbn in T16251.
have M15319 : List.In lo_module_0_stmt_50185 statements.
{ unfold statements. do 59! right. left. reflexivity. }
have T15319 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15319%num) _ (pending _ M15319)).
cbn [LoFirrtl.type_of_fexpr] in T15319.
rewrite T16251 T16250 in T15319.
cbn in T15319.
have M15501 : List.In lo_module_0_stmt_50644 statements.
{ unfold statements. do 60! right. left. reflexivity. }
have T15501 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15501%num) _ (pending _ M15501)).
cbn [LoFirrtl.type_of_fexpr] in T15501.
rewrite T15800 T15319 in T15501.
cbn in T15501.
have M15475 : List.In lo_module_0_stmt_50963 statements.
{ unfold statements. do 61! right. left. reflexivity. }
have T15475 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15475%num) _ (pending _ M15475)).
cbn [LoFirrtl.type_of_fexpr] in T15475.
rewrite T15501 T15319 in T15475.
cbn in T15475.
have M15417 : List.In lo_module_0_stmt_50988 statements.
{ unfold statements. do 62! right. left. reflexivity. }
have T15417 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15417%num) _ (pending _ M15417)).
cbn [LoFirrtl.type_of_fexpr] in T15417.
rewrite T15475 T15319 in T15417.
cbn in T15417.
have M15320 : List.In lo_module_0_stmt_51045 statements.
{ unfold statements. do 63! right. left. reflexivity. }
have T15320 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (15320%num) _ (pending _ M15320)).
cbn [LoFirrtl.type_of_fexpr] in T15320.
rewrite T15417 T15319 in T15320.
cbn in T15320.
have M14661 : List.In lo_module_0_stmt_51104 statements.
{ unfold statements. do 64! right. left. reflexivity. }
have T14661 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14661%num) _ (pending _ M14661)).
cbn [LoFirrtl.type_of_fexpr] in T14661.
rewrite T15320 T15319 in T14661.
cbn in T14661.
have M14573 : List.In lo_module_0_stmt_51690 statements.
{ unfold statements. do 65! right. left. reflexivity. }
have T14573 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (14573%num) _ (pending _ M14573)).
cbn [LoFirrtl.type_of_fexpr] in T14573.
rewrite T14661 T14660 in T14573.
cbn in T14573.
have M10198 : List.In lo_module_0_stmt_51757 statements.
{ unfold statements. do 66! right. left. reflexivity. }
have T10198 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (10198%num) _ (pending _ M10198)).
cbn [LoFirrtl.type_of_fexpr] in T10198.
rewrite T14573 in T10198.
cbn in T10198.
unfold ids. repeat constructor; assumption.
Qed.
Lemma selected_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id ids -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 move=> Member. have Facts := types view. exact ((proj1 (@List.Forall_forall VarOrder.T (fun key => TE.vtyp key (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64) ids)) Facts id Member).
Qed.
Print Assumptions selected_type.
End ReferenceMscratchTypes.
