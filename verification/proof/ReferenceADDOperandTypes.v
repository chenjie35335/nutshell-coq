From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Definition reference_add_type_statements : seq DAC.stmt := [::lo_module_0_stmt_24368;lo_module_0_stmt_24369;lo_module_0_stmt_24370;lo_module_0_stmt_24371;lo_module_0_stmt_24372;lo_module_0_stmt_24373;lo_module_0_stmt_24374;lo_module_0_stmt_24375;lo_module_0_stmt_24376;lo_module_0_stmt_24377;lo_module_0_stmt_24378;lo_module_0_stmt_24379;lo_module_0_stmt_24380;lo_module_0_stmt_24381;lo_module_0_stmt_24382;lo_module_0_stmt_24383;lo_module_0_stmt_24384;lo_module_0_stmt_24385;lo_module_0_stmt_24386;lo_module_0_stmt_24387;lo_module_0_stmt_24388;lo_module_0_stmt_24389;lo_module_0_stmt_24390;lo_module_0_stmt_24391;lo_module_0_stmt_24392;lo_module_0_stmt_24393;lo_module_0_stmt_24394;lo_module_0_stmt_24395;lo_module_0_stmt_24396;lo_module_0_stmt_24397;lo_module_0_stmt_24398;lo_module_0_stmt_24399;lo_module_0_stmt_24400;lo_module_0_stmt_24401;lo_module_0_stmt_24402;lo_module_0_stmt_24403;lo_module_0_stmt_24404;lo_module_0_stmt_24405;lo_module_0_stmt_24406;lo_module_0_stmt_24407;lo_module_0_stmt_24408;lo_module_0_stmt_24409;lo_module_0_stmt_24410;lo_module_0_stmt_24411;lo_module_0_stmt_24412;lo_module_0_stmt_24413;lo_module_0_stmt_24414;lo_module_0_stmt_24415;lo_module_0_stmt_24416;lo_module_0_stmt_24417;lo_module_0_stmt_24418;lo_module_0_stmt_24419;lo_module_0_stmt_24420;lo_module_0_stmt_24421;lo_module_0_stmt_24422;lo_module_0_stmt_24423;lo_module_0_stmt_24424;lo_module_0_stmt_24425;lo_module_0_stmt_24426;lo_module_0_stmt_24427;lo_module_0_stmt_24428;lo_module_0_stmt_24429;lo_module_0_stmt_24430;lo_module_0_stmt_24431;lo_module_0_stmt_31248;lo_module_0_stmt_28706;lo_module_0_stmt_28707;lo_module_0_stmt_28708;lo_module_0_stmt_28709;lo_module_0_stmt_28710;lo_module_0_stmt_28711;lo_module_0_stmt_28712;lo_module_0_stmt_28713;lo_module_0_stmt_28714;lo_module_0_stmt_28715;lo_module_0_stmt_28716;lo_module_0_stmt_28717;lo_module_0_stmt_28718;lo_module_0_stmt_28719;lo_module_0_stmt_28720;lo_module_0_stmt_28721;lo_module_0_stmt_28722;lo_module_0_stmt_28723;lo_module_0_stmt_28724;lo_module_0_stmt_28725;lo_module_0_stmt_28726;lo_module_0_stmt_28727;lo_module_0_stmt_28728;lo_module_0_stmt_28729;lo_module_0_stmt_28730;lo_module_0_stmt_28731;lo_module_0_stmt_28732;lo_module_0_stmt_28733;lo_module_0_stmt_28734;lo_module_0_stmt_28735;lo_module_0_stmt_28736;lo_module_0_stmt_28737;lo_module_0_stmt_31249].
Definition reference_add_type_frontier : seq VarOrder.T := [::(9702%num);(9704%num);(9706%num);(9708%num);(9710%num);(9712%num);(9714%num);(9716%num);(9718%num);(9720%num);(9722%num);(9724%num);(9726%num);(9728%num);(9730%num);(9732%num);(9734%num);(9736%num);(9738%num);(9740%num);(9742%num);(9744%num);(9746%num);(9748%num);(9750%num);(9752%num);(9754%num);(9756%num);(9758%num);(9760%num);(9762%num);(9764%num)].
Theorem reference_add_operand_types choices phase path te store :
 (forall identifier, List.In identifier reference_add_type_frontier -> TE.vtyp identifier te = Fuint 64) ->
 List.Forall (dut_add64_node_equation choices phase path te store) reference_add_type_statements ->
 TE.vtyp (33906%num) te = Fuint 64 /\ TE.vtyp (33905%num) te = Fuint 64.
Proof.
 move=> Frontier Equations.
 have T9702 : TE.vtyp (9702%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9704 : TE.vtyp (9704%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9706 : TE.vtyp (9706%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9708 : TE.vtyp (9708%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9710 : TE.vtyp (9710%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9712 : TE.vtyp (9712%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9714 : TE.vtyp (9714%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9716 : TE.vtyp (9716%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9718 : TE.vtyp (9718%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9720 : TE.vtyp (9720%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9722 : TE.vtyp (9722%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9724 : TE.vtyp (9724%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9726 : TE.vtyp (9726%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9728 : TE.vtyp (9728%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9730 : TE.vtyp (9730%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9732 : TE.vtyp (9732%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9734 : TE.vtyp (9734%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9736 : TE.vtyp (9736%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9738 : TE.vtyp (9738%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9740 : TE.vtyp (9740%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9742 : TE.vtyp (9742%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9744 : TE.vtyp (9744%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9746 : TE.vtyp (9746%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9748 : TE.vtyp (9748%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9750 : TE.vtyp (9750%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9752 : TE.vtyp (9752%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9754 : TE.vtyp (9754%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9756 : TE.vtyp (9756%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9758 : TE.vtyp (9758%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9760 : TE.vtyp (9760%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9762 : TE.vtyp (9762%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 have T9764 : TE.vtyp (9764%num) te = Fuint 64.
 { apply Frontier. unfold reference_add_type_frontier; repeat (first [left; reflexivity | right]). }
 inversion Equations as [|head0 rest0 E0 Tail0]; subst head0 rest0.
 have T14721 := proj1 E0. cbn [DAL.type_of_fexpr] in T14721. rewrite T9702 in T14721.
 inversion Tail0 as [|head1 rest1 E1 Tail1]; subst head1 rest1.
 have T14723 := proj1 E1. cbn [DAL.type_of_fexpr] in T14723. rewrite T9704 in T14723.
 inversion Tail1 as [|head2 rest2 E2 Tail2]; subst head2 rest2.
 have T14725 := proj1 E2. cbn [DAL.type_of_fexpr] in T14725. rewrite T9706 in T14725.
 inversion Tail2 as [|head3 rest3 E3 Tail3]; subst head3 rest3.
 have T14727 := proj1 E3. cbn [DAL.type_of_fexpr] in T14727. rewrite T9708 in T14727.
 inversion Tail3 as [|head4 rest4 E4 Tail4]; subst head4 rest4.
 have T14729 := proj1 E4. cbn [DAL.type_of_fexpr] in T14729. rewrite T9710 in T14729.
 inversion Tail4 as [|head5 rest5 E5 Tail5]; subst head5 rest5.
 have T14731 := proj1 E5. cbn [DAL.type_of_fexpr] in T14731. rewrite T9712 in T14731.
 inversion Tail5 as [|head6 rest6 E6 Tail6]; subst head6 rest6.
 have T14733 := proj1 E6. cbn [DAL.type_of_fexpr] in T14733. rewrite T9714 in T14733.
 inversion Tail6 as [|head7 rest7 E7 Tail7]; subst head7 rest7.
 have T14735 := proj1 E7. cbn [DAL.type_of_fexpr] in T14735. rewrite T9716 in T14735.
 inversion Tail7 as [|head8 rest8 E8 Tail8]; subst head8 rest8.
 have T14737 := proj1 E8. cbn [DAL.type_of_fexpr] in T14737. rewrite T9718 in T14737.
 inversion Tail8 as [|head9 rest9 E9 Tail9]; subst head9 rest9.
 have T14739 := proj1 E9. cbn [DAL.type_of_fexpr] in T14739. rewrite T9720 in T14739.
 inversion Tail9 as [|head10 rest10 E10 Tail10]; subst head10 rest10.
 have T14741 := proj1 E10. cbn [DAL.type_of_fexpr] in T14741. rewrite T9722 in T14741.
 inversion Tail10 as [|head11 rest11 E11 Tail11]; subst head11 rest11.
 have T14743 := proj1 E11. cbn [DAL.type_of_fexpr] in T14743. rewrite T9724 in T14743.
 inversion Tail11 as [|head12 rest12 E12 Tail12]; subst head12 rest12.
 have T14745 := proj1 E12. cbn [DAL.type_of_fexpr] in T14745. rewrite T9726 in T14745.
 inversion Tail12 as [|head13 rest13 E13 Tail13]; subst head13 rest13.
 have T14747 := proj1 E13. cbn [DAL.type_of_fexpr] in T14747. rewrite T9728 in T14747.
 inversion Tail13 as [|head14 rest14 E14 Tail14]; subst head14 rest14.
 have T14749 := proj1 E14. cbn [DAL.type_of_fexpr] in T14749. rewrite T9730 in T14749.
 inversion Tail14 as [|head15 rest15 E15 Tail15]; subst head15 rest15.
 have T14751 := proj1 E15. cbn [DAL.type_of_fexpr] in T14751. rewrite T9732 in T14751.
 inversion Tail15 as [|head16 rest16 E16 Tail16]; subst head16 rest16.
 have T14753 := proj1 E16. cbn [DAL.type_of_fexpr] in T14753. rewrite T9734 in T14753.
 inversion Tail16 as [|head17 rest17 E17 Tail17]; subst head17 rest17.
 have T14755 := proj1 E17. cbn [DAL.type_of_fexpr] in T14755. rewrite T9736 in T14755.
 inversion Tail17 as [|head18 rest18 E18 Tail18]; subst head18 rest18.
 have T14757 := proj1 E18. cbn [DAL.type_of_fexpr] in T14757. rewrite T9738 in T14757.
 inversion Tail18 as [|head19 rest19 E19 Tail19]; subst head19 rest19.
 have T14759 := proj1 E19. cbn [DAL.type_of_fexpr] in T14759. rewrite T9740 in T14759.
 inversion Tail19 as [|head20 rest20 E20 Tail20]; subst head20 rest20.
 have T14761 := proj1 E20. cbn [DAL.type_of_fexpr] in T14761. rewrite T9742 in T14761.
 inversion Tail20 as [|head21 rest21 E21 Tail21]; subst head21 rest21.
 have T14763 := proj1 E21. cbn [DAL.type_of_fexpr] in T14763. rewrite T9744 in T14763.
 inversion Tail21 as [|head22 rest22 E22 Tail22]; subst head22 rest22.
 have T14765 := proj1 E22. cbn [DAL.type_of_fexpr] in T14765. rewrite T9746 in T14765.
 inversion Tail22 as [|head23 rest23 E23 Tail23]; subst head23 rest23.
 have T14767 := proj1 E23. cbn [DAL.type_of_fexpr] in T14767. rewrite T9748 in T14767.
 inversion Tail23 as [|head24 rest24 E24 Tail24]; subst head24 rest24.
 have T14769 := proj1 E24. cbn [DAL.type_of_fexpr] in T14769. rewrite T9750 in T14769.
 inversion Tail24 as [|head25 rest25 E25 Tail25]; subst head25 rest25.
 have T14771 := proj1 E25. cbn [DAL.type_of_fexpr] in T14771. rewrite T9752 in T14771.
 inversion Tail25 as [|head26 rest26 E26 Tail26]; subst head26 rest26.
 have T14773 := proj1 E26. cbn [DAL.type_of_fexpr] in T14773. rewrite T9754 in T14773.
 inversion Tail26 as [|head27 rest27 E27 Tail27]; subst head27 rest27.
 have T14775 := proj1 E27. cbn [DAL.type_of_fexpr] in T14775. rewrite T9756 in T14775.
 inversion Tail27 as [|head28 rest28 E28 Tail28]; subst head28 rest28.
 have T14777 := proj1 E28. cbn [DAL.type_of_fexpr] in T14777. rewrite T9758 in T14777.
 inversion Tail28 as [|head29 rest29 E29 Tail29]; subst head29 rest29.
 have T14779 := proj1 E29. cbn [DAL.type_of_fexpr] in T14779. rewrite T9760 in T14779.
 inversion Tail29 as [|head30 rest30 E30 Tail30]; subst head30 rest30.
 have T14781 := proj1 E30. cbn [DAL.type_of_fexpr] in T14781. rewrite T9762 in T14781.
 inversion Tail30 as [|head31 rest31 E31 Tail31]; subst head31 rest31.
 have T14783 := proj1 E31. cbn [DAL.type_of_fexpr] in T14783. rewrite T9764 in T14783.
 inversion Tail31 as [|head32 rest32 E32 Tail32]; subst head32 rest32.
 have T40180 := proj1 E32. cbn [DAL.type_of_fexpr] in T40180. rewrite T14783 in T40180.
 inversion Tail32 as [|head33 rest33 E33 Tail33]; subst head33 rest33.
 have T40179 := proj1 E33. cbn [DAL.type_of_fexpr] in T40179. rewrite T14781 T40180 in T40179.
 inversion Tail33 as [|head34 rest34 E34 Tail34]; subst head34 rest34.
 have T40178 := proj1 E34. cbn [DAL.type_of_fexpr] in T40178. rewrite T14779 T40179 in T40178.
 inversion Tail34 as [|head35 rest35 E35 Tail35]; subst head35 rest35.
 have T40177 := proj1 E35. cbn [DAL.type_of_fexpr] in T40177. rewrite T14777 T40178 in T40177.
 inversion Tail35 as [|head36 rest36 E36 Tail36]; subst head36 rest36.
 have T40176 := proj1 E36. cbn [DAL.type_of_fexpr] in T40176. rewrite T14775 T40177 in T40176.
 inversion Tail36 as [|head37 rest37 E37 Tail37]; subst head37 rest37.
 have T40175 := proj1 E37. cbn [DAL.type_of_fexpr] in T40175. rewrite T14773 T40176 in T40175.
 inversion Tail37 as [|head38 rest38 E38 Tail38]; subst head38 rest38.
 have T40174 := proj1 E38. cbn [DAL.type_of_fexpr] in T40174. rewrite T14771 T40175 in T40174.
 inversion Tail38 as [|head39 rest39 E39 Tail39]; subst head39 rest39.
 have T40173 := proj1 E39. cbn [DAL.type_of_fexpr] in T40173. rewrite T14769 T40174 in T40173.
 inversion Tail39 as [|head40 rest40 E40 Tail40]; subst head40 rest40.
 have T40172 := proj1 E40. cbn [DAL.type_of_fexpr] in T40172. rewrite T14767 T40173 in T40172.
 inversion Tail40 as [|head41 rest41 E41 Tail41]; subst head41 rest41.
 have T40171 := proj1 E41. cbn [DAL.type_of_fexpr] in T40171. rewrite T14765 T40172 in T40171.
 inversion Tail41 as [|head42 rest42 E42 Tail42]; subst head42 rest42.
 have T40170 := proj1 E42. cbn [DAL.type_of_fexpr] in T40170. rewrite T14763 T40171 in T40170.
 inversion Tail42 as [|head43 rest43 E43 Tail43]; subst head43 rest43.
 have T40169 := proj1 E43. cbn [DAL.type_of_fexpr] in T40169. rewrite T14761 T40170 in T40169.
 inversion Tail43 as [|head44 rest44 E44 Tail44]; subst head44 rest44.
 have T40168 := proj1 E44. cbn [DAL.type_of_fexpr] in T40168. rewrite T14759 T40169 in T40168.
 inversion Tail44 as [|head45 rest45 E45 Tail45]; subst head45 rest45.
 have T40167 := proj1 E45. cbn [DAL.type_of_fexpr] in T40167. rewrite T14757 T40168 in T40167.
 inversion Tail45 as [|head46 rest46 E46 Tail46]; subst head46 rest46.
 have T40166 := proj1 E46. cbn [DAL.type_of_fexpr] in T40166. rewrite T14755 T40167 in T40166.
 inversion Tail46 as [|head47 rest47 E47 Tail47]; subst head47 rest47.
 have T40165 := proj1 E47. cbn [DAL.type_of_fexpr] in T40165. rewrite T14753 T40166 in T40165.
 inversion Tail47 as [|head48 rest48 E48 Tail48]; subst head48 rest48.
 have T40164 := proj1 E48. cbn [DAL.type_of_fexpr] in T40164. rewrite T14751 T40165 in T40164.
 inversion Tail48 as [|head49 rest49 E49 Tail49]; subst head49 rest49.
 have T40163 := proj1 E49. cbn [DAL.type_of_fexpr] in T40163. rewrite T14749 T40164 in T40163.
 inversion Tail49 as [|head50 rest50 E50 Tail50]; subst head50 rest50.
 have T40162 := proj1 E50. cbn [DAL.type_of_fexpr] in T40162. rewrite T14747 T40163 in T40162.
 inversion Tail50 as [|head51 rest51 E51 Tail51]; subst head51 rest51.
 have T40161 := proj1 E51. cbn [DAL.type_of_fexpr] in T40161. rewrite T14745 T40162 in T40161.
 inversion Tail51 as [|head52 rest52 E52 Tail52]; subst head52 rest52.
 have T40160 := proj1 E52. cbn [DAL.type_of_fexpr] in T40160. rewrite T14743 T40161 in T40160.
 inversion Tail52 as [|head53 rest53 E53 Tail53]; subst head53 rest53.
 have T40159 := proj1 E53. cbn [DAL.type_of_fexpr] in T40159. rewrite T14741 T40160 in T40159.
 inversion Tail53 as [|head54 rest54 E54 Tail54]; subst head54 rest54.
 have T40158 := proj1 E54. cbn [DAL.type_of_fexpr] in T40158. rewrite T14739 T40159 in T40158.
 inversion Tail54 as [|head55 rest55 E55 Tail55]; subst head55 rest55.
 have T40157 := proj1 E55. cbn [DAL.type_of_fexpr] in T40157. rewrite T14737 T40158 in T40157.
 inversion Tail55 as [|head56 rest56 E56 Tail56]; subst head56 rest56.
 have T40156 := proj1 E56. cbn [DAL.type_of_fexpr] in T40156. rewrite T14735 T40157 in T40156.
 inversion Tail56 as [|head57 rest57 E57 Tail57]; subst head57 rest57.
 have T40155 := proj1 E57. cbn [DAL.type_of_fexpr] in T40155. rewrite T14733 T40156 in T40155.
 inversion Tail57 as [|head58 rest58 E58 Tail58]; subst head58 rest58.
 have T40154 := proj1 E58. cbn [DAL.type_of_fexpr] in T40154. rewrite T14731 T40155 in T40154.
 inversion Tail58 as [|head59 rest59 E59 Tail59]; subst head59 rest59.
 have T40153 := proj1 E59. cbn [DAL.type_of_fexpr] in T40153. rewrite T14729 T40154 in T40153.
 inversion Tail59 as [|head60 rest60 E60 Tail60]; subst head60 rest60.
 have T40152 := proj1 E60. cbn [DAL.type_of_fexpr] in T40152. rewrite T14727 T40153 in T40152.
 inversion Tail60 as [|head61 rest61 E61 Tail61]; subst head61 rest61.
 have T40151 := proj1 E61. cbn [DAL.type_of_fexpr] in T40151. rewrite T14725 T40152 in T40151.
 inversion Tail61 as [|head62 rest62 E62 Tail62]; subst head62 rest62.
 have T40150 := proj1 E62. cbn [DAL.type_of_fexpr] in T40150. rewrite T14723 T40151 in T40150.
 inversion Tail62 as [|head63 rest63 E63 Tail63]; subst head63 rest63.
 have T20102 := proj1 E63. cbn [DAL.type_of_fexpr] in T20102. rewrite T14721 T40150 in T20102.
 inversion Tail63 as [|head64 rest64 E64 Tail64]; subst head64 rest64.
 have T33906 := proj1 E64. cbn [DAL.type_of_fexpr] in T33906. rewrite T20102 in T33906.
 inversion Tail64 as [|head65 rest65 E65 Tail65]; subst head65 rest65.
 have T36277 := proj1 E65. cbn [DAL.type_of_fexpr] in T36277. rewrite T14783 in T36277.
 inversion Tail65 as [|head66 rest66 E66 Tail66]; subst head66 rest66.
 have T36276 := proj1 E66. cbn [DAL.type_of_fexpr] in T36276. rewrite T14781 T36277 in T36276.
 inversion Tail66 as [|head67 rest67 E67 Tail67]; subst head67 rest67.
 have T36275 := proj1 E67. cbn [DAL.type_of_fexpr] in T36275. rewrite T14779 T36276 in T36275.
 inversion Tail67 as [|head68 rest68 E68 Tail68]; subst head68 rest68.
 have T36274 := proj1 E68. cbn [DAL.type_of_fexpr] in T36274. rewrite T14777 T36275 in T36274.
 inversion Tail68 as [|head69 rest69 E69 Tail69]; subst head69 rest69.
 have T36273 := proj1 E69. cbn [DAL.type_of_fexpr] in T36273. rewrite T14775 T36274 in T36273.
 inversion Tail69 as [|head70 rest70 E70 Tail70]; subst head70 rest70.
 have T36272 := proj1 E70. cbn [DAL.type_of_fexpr] in T36272. rewrite T14773 T36273 in T36272.
 inversion Tail70 as [|head71 rest71 E71 Tail71]; subst head71 rest71.
 have T36271 := proj1 E71. cbn [DAL.type_of_fexpr] in T36271. rewrite T14771 T36272 in T36271.
 inversion Tail71 as [|head72 rest72 E72 Tail72]; subst head72 rest72.
 have T36270 := proj1 E72. cbn [DAL.type_of_fexpr] in T36270. rewrite T14769 T36271 in T36270.
 inversion Tail72 as [|head73 rest73 E73 Tail73]; subst head73 rest73.
 have T36269 := proj1 E73. cbn [DAL.type_of_fexpr] in T36269. rewrite T14767 T36270 in T36269.
 inversion Tail73 as [|head74 rest74 E74 Tail74]; subst head74 rest74.
 have T36268 := proj1 E74. cbn [DAL.type_of_fexpr] in T36268. rewrite T14765 T36269 in T36268.
 inversion Tail74 as [|head75 rest75 E75 Tail75]; subst head75 rest75.
 have T36267 := proj1 E75. cbn [DAL.type_of_fexpr] in T36267. rewrite T14763 T36268 in T36267.
 inversion Tail75 as [|head76 rest76 E76 Tail76]; subst head76 rest76.
 have T36266 := proj1 E76. cbn [DAL.type_of_fexpr] in T36266. rewrite T14761 T36267 in T36266.
 inversion Tail76 as [|head77 rest77 E77 Tail77]; subst head77 rest77.
 have T36265 := proj1 E77. cbn [DAL.type_of_fexpr] in T36265. rewrite T14759 T36266 in T36265.
 inversion Tail77 as [|head78 rest78 E78 Tail78]; subst head78 rest78.
 have T36264 := proj1 E78. cbn [DAL.type_of_fexpr] in T36264. rewrite T14757 T36265 in T36264.
 inversion Tail78 as [|head79 rest79 E79 Tail79]; subst head79 rest79.
 have T36263 := proj1 E79. cbn [DAL.type_of_fexpr] in T36263. rewrite T14755 T36264 in T36263.
 inversion Tail79 as [|head80 rest80 E80 Tail80]; subst head80 rest80.
 have T36262 := proj1 E80. cbn [DAL.type_of_fexpr] in T36262. rewrite T14753 T36263 in T36262.
 inversion Tail80 as [|head81 rest81 E81 Tail81]; subst head81 rest81.
 have T36261 := proj1 E81. cbn [DAL.type_of_fexpr] in T36261. rewrite T14751 T36262 in T36261.
 inversion Tail81 as [|head82 rest82 E82 Tail82]; subst head82 rest82.
 have T36260 := proj1 E82. cbn [DAL.type_of_fexpr] in T36260. rewrite T14749 T36261 in T36260.
 inversion Tail82 as [|head83 rest83 E83 Tail83]; subst head83 rest83.
 have T36259 := proj1 E83. cbn [DAL.type_of_fexpr] in T36259. rewrite T14747 T36260 in T36259.
 inversion Tail83 as [|head84 rest84 E84 Tail84]; subst head84 rest84.
 have T36258 := proj1 E84. cbn [DAL.type_of_fexpr] in T36258. rewrite T14745 T36259 in T36258.
 inversion Tail84 as [|head85 rest85 E85 Tail85]; subst head85 rest85.
 have T36257 := proj1 E85. cbn [DAL.type_of_fexpr] in T36257. rewrite T14743 T36258 in T36257.
 inversion Tail85 as [|head86 rest86 E86 Tail86]; subst head86 rest86.
 have T36256 := proj1 E86. cbn [DAL.type_of_fexpr] in T36256. rewrite T14741 T36257 in T36256.
 inversion Tail86 as [|head87 rest87 E87 Tail87]; subst head87 rest87.
 have T36255 := proj1 E87. cbn [DAL.type_of_fexpr] in T36255. rewrite T14739 T36256 in T36255.
 inversion Tail87 as [|head88 rest88 E88 Tail88]; subst head88 rest88.
 have T36254 := proj1 E88. cbn [DAL.type_of_fexpr] in T36254. rewrite T14737 T36255 in T36254.
 inversion Tail88 as [|head89 rest89 E89 Tail89]; subst head89 rest89.
 have T36253 := proj1 E89. cbn [DAL.type_of_fexpr] in T36253. rewrite T14735 T36254 in T36253.
 inversion Tail89 as [|head90 rest90 E90 Tail90]; subst head90 rest90.
 have T36252 := proj1 E90. cbn [DAL.type_of_fexpr] in T36252. rewrite T14733 T36253 in T36252.
 inversion Tail90 as [|head91 rest91 E91 Tail91]; subst head91 rest91.
 have T36251 := proj1 E91. cbn [DAL.type_of_fexpr] in T36251. rewrite T14731 T36252 in T36251.
 inversion Tail91 as [|head92 rest92 E92 Tail92]; subst head92 rest92.
 have T36250 := proj1 E92. cbn [DAL.type_of_fexpr] in T36250. rewrite T14729 T36251 in T36250.
 inversion Tail92 as [|head93 rest93 E93 Tail93]; subst head93 rest93.
 have T36249 := proj1 E93. cbn [DAL.type_of_fexpr] in T36249. rewrite T14727 T36250 in T36249.
 inversion Tail93 as [|head94 rest94 E94 Tail94]; subst head94 rest94.
 have T36248 := proj1 E94. cbn [DAL.type_of_fexpr] in T36248. rewrite T14725 T36249 in T36248.
 inversion Tail94 as [|head95 rest95 E95 Tail95]; subst head95 rest95.
 have T36246 := proj1 E95. cbn [DAL.type_of_fexpr] in T36246. rewrite T14723 T36248 in T36246.
 inversion Tail95 as [|head96 rest96 E96 Tail96]; subst head96 rest96.
 have T22466 := proj1 E96. cbn [DAL.type_of_fexpr] in T22466. rewrite T14721 T36246 in T22466.
 inversion Tail96 as [|head97 rest97 E97 Tail97]; subst head97 rest97.
 have T33905 := proj1 E97. cbn [DAL.type_of_fexpr] in T33905. rewrite T22466 in T33905.
 split; [exact T33906|exact T33905].
Qed.
Print Assumptions reference_add_operand_types.
