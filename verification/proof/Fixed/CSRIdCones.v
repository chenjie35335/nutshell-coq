From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import CSRZero.

Module CSRIdCones.

(* A cone carries only the local settlement equations and widths.
   Its conclusions include both the predicate bit and the sync/reset
   candidates that feed the reference register on the next edge. *)
Fixpoint equations choices phase te s (ss:seq LoCircuit.LoCircuit.stmt) : Prop :=
 match ss with
 | [::] => True
 | h :: t => CSRZero.CSRZero.equation choices phase [::] te s h /\ equations choices phase te s t
 end.
Fixpoint widths (te:TE.env) (ws:seq (VarOrder.T * nat)) : Prop :=
 match ws with
 | [::] => True
 | (v,w) :: t => TE.vtyp v te = Fuint w /\ widths te t
 end.

Definition mhartid_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22055;
 lo_module_0_stmt_22584;
 lo_module_0_stmt_23230;
 lo_module_0_stmt_93619;
 lo_module_0_stmt_94246;
 lo_module_0_stmt_92768;
 lo_module_0_stmt_93089;
 lo_module_0_stmt_92432;
 lo_module_0_stmt_91064;
 lo_module_0_stmt_55127;
 lo_module_0_stmt_61286;
 lo_module_0_stmt_61287;
 lo_module_0_stmt_61288;
 lo_module_0_stmt_61289;
 lo_module_0_stmt_61291;
 lo_module_0_stmt_61292;
 lo_module_0_stmt_61293;
 lo_module_0_stmt_61294;
 lo_module_0_stmt_61296;
 lo_module_0_stmt_61297;
 lo_module_0_stmt_61298;
 lo_module_0_stmt_61299;
 lo_module_0_stmt_61301;
 lo_module_0_stmt_61302;
 lo_module_0_stmt_61303;
 lo_module_0_stmt_61304;
 lo_module_0_stmt_61306;
 lo_module_0_stmt_61307;
 lo_module_0_stmt_61308;
 lo_module_0_stmt_61309;
 lo_module_0_stmt_61277;
 lo_module_0_stmt_61278;
 lo_module_0_stmt_61280;
 lo_module_0_stmt_61281;
 lo_module_0_stmt_61282;
 lo_module_0_stmt_61310;
 lo_module_0_stmt_61311;
 lo_module_0_stmt_61312;
 lo_module_0_stmt_61313;
 lo_module_0_stmt_61314;
 lo_module_0_stmt_61315;
 lo_module_0_stmt_61316;
 lo_module_0_stmt_61317;
 lo_module_0_stmt_61318;
 lo_module_0_stmt_61319;
 lo_module_0_stmt_61320;
 lo_module_0_stmt_61321;
 lo_module_0_stmt_61322;
 lo_module_0_stmt_61323;
 lo_module_0_stmt_61324;
 lo_module_0_stmt_61325;
 lo_module_0_stmt_61326;
 lo_module_0_stmt_61327;
 lo_module_0_stmt_61328;
 lo_module_0_stmt_61329;
 lo_module_0_stmt_61330;
 lo_module_0_stmt_61331;
 lo_module_0_stmt_61332;
 lo_module_0_stmt_61333;
 lo_module_0_stmt_61334;
 lo_module_0_stmt_61335;
 lo_module_0_stmt_61336;
 lo_module_0_stmt_61337;
 lo_module_0_stmt_61338;
 lo_module_0_stmt_88564;
 lo_module_0_stmt_90515;
 lo_module_0_stmt_91931;
 lo_module_0_stmt_89438;
 lo_module_0_stmt_89439;
 lo_module_0_stmt_89440;
 lo_module_0_stmt_92121;
 lo_module_0_stmt_89162].
Definition mhartid_widths : seq (VarOrder.T * nat) := [::
 ((76355%num), 64);
 ((8849%num), 64);
 ((8164%num), 64);
 ((9530%num), 64);
 ((9901%num), 64);
 ((11528%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((43655%num), 64);
 ((12587%num), 64);
 ((10547%num), 64);
 ((10391%num), 64)].
Lemma mhartid_predicate_and_feedback choices phase te s :
 equations choices phase te s mhartid_slice -> widths te mhartid_widths ->
 CSRZero.CSRZero.z te s (76602%num) 64 -> CSRZero.CSRZero.z te s (11527%num) 64 ->
 Store.acc (10016%num) s = [::true] /\ CSRZero.CSRZero.z te s (12077%num) 64 /\ CSRZero.CSRZero.z te s (12076%num) 64.
Proof.
 move=> E T H76602 H11527.
 destruct T as [T76355 T].
 destruct T as [T8849 T].
 destruct T as [T8164 T].
 destruct T as [T9530 T].
 destruct T as [T9901 T].
 destruct T as [T11528 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T43655 T].
 destruct T as [T12587 T].
 destruct T as [T10547 T].
 destruct T as [T10391 T].
 destruct E as [E76926 E].
 destruct E as [E76355 E].
 destruct E as [E8849 E].
 destruct E as [E8163 E].
 destruct E as [E8164 E].
 destruct E as [E9529 E].
 destruct E as [E9530 E].
 destruct E as [E9901 E].
 destruct E as [E11528 E].
 destruct E as [E21524 E].
 destruct E as [E43649 E].
 destruct E as [E43648 E].
 destruct E as [E43647 E].
 destruct E as [E43608 E].
 destruct E as [E43646 E].
 destruct E as [E43645 E].
 destruct E as [E43644 E].
 destruct E as [E43614 E].
 destruct E as [E43643 E].
 destruct E as [E43642 E].
 destruct E as [E43641 E].
 destruct E as [E43619 E].
 destruct E as [E43640 E].
 destruct E as [E43639 E].
 destruct E as [E43638 E].
 destruct E as [E43625 E].
 destruct E as [E43637 E].
 destruct E as [E43636 E].
 destruct E as [E43635 E].
 destruct E as [E43631 E].
 destruct E as [E43656 E].
 destruct E as [E43654 E].
 destruct E as [E43653 E].
 destruct E as [E43652 E].
 destruct E as [E43634 E].
 destruct E as [E43633 E].
 destruct E as [E43632 E].
 destruct E as [E43626 E].
 destruct E as [E43630 E].
 destruct E as [E43629 E].
 destruct E as [E43628 E].
 destruct E as [E43627 E].
 destruct E as [E43620 E].
 destruct E as [E43624 E].
 destruct E as [E43623 E].
 destruct E as [E43622 E].
 destruct E as [E43621 E].
 destruct E as [E43615 E].
 destruct E as [E43618 E].
 destruct E as [E43617 E].
 destruct E as [E43616 E].
 destruct E as [E43609 E].
 destruct E as [E43613 E].
 destruct E as [E43612 E].
 destruct E as [E43611 E].
 destruct E as [E43610 E].
 destruct E as [E43603 E].
 destruct E as [E43607 E].
 destruct E as [E43606 E].
 destruct E as [E43605 E].
 destruct E as [E43604 E].
 destruct E as [E43602 E].
 destruct E as [E43601 E].
 destruct E as [E13767 E].
 destruct E as [E12587 E].
 destruct E as [E10547 E].
 destruct E as [E10016 E].
 destruct E as [E13493 E].
 destruct E as [E13492 E].
 destruct E as [E12077 E].
 destruct E as [E10391 E].
 destruct E as [E12076 E].
 have H76926 : CSRZero.CSRZero.z te s (76926%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76926%num) (76602%num) 64 E76926 H76602.
 have H76355 : CSRZero.CSRZero.z te s (76355%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76355%num) (76926%num) 64 64 E76355 T76355 H76926.
 have H8849 : CSRZero.CSRZero.z te s (8849%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8849%num) (76355%num) 64 64 E8849 T8849 H76355.
 have H8163 : CSRZero.CSRZero.z te s (8163%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8163%num) (8849%num) 64 E8163 H8849.
 have H8164 : CSRZero.CSRZero.z te s (8164%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8164%num) (8163%num) 64 64 E8164 T8164 H8163.
 have H9529 : CSRZero.CSRZero.z te s (9529%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9529%num) (8164%num) 64 E9529 H8164.
 have H9530 : CSRZero.CSRZero.z te s (9530%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9530%num) (9529%num) 64 64 E9530 T9530 H9529.
 have H9901 : CSRZero.CSRZero.z te s (9901%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9901%num) (9530%num) 64 64 E9901 T9901 H9530.
 have H11528 : CSRZero.CSRZero.z te s (11528%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11528%num) (11527%num) 64 64 E11528 T11528 H11527.
 have H21524 : CSRZero.CSRZero.z te s (21524%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21524%num) (11528%num) 64 E21524 H11528.
 have H43649 := CSRZero.CSRZero.complement choices phase [::] te s (43649%num) E43649.
 have H43648 : CSRZero.CSRZero.z te s (43648%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43648%num) (21524%num) (43649%num) 64 E43648 H21524 (proj1 H43649) (proj2 H43649) (or_intror Logic.eq_refl).
 have H43647 : CSRZero.CSRZero.z te s (43647%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43647%num) (30765%num) E43647 T30765.
 have H43608 : CSRZero.CSRZero.z te s (43608%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43608%num) (43648%num) (43647%num) E43608 H43648 H43647.
 have H43646 := CSRZero.CSRZero.complement choices phase [::] te s (43646%num) E43646.
 have H43645 : CSRZero.CSRZero.z te s (43645%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43645%num) (21524%num) (43646%num) 64 E43645 H21524 (proj1 H43646) (proj2 H43646) (or_intror Logic.eq_refl).
 have H43644 : CSRZero.CSRZero.z te s (43644%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43644%num) (30761%num) E43644 T30761.
 have H43614 : CSRZero.CSRZero.z te s (43614%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43614%num) (43645%num) (43644%num) E43614 H43645 H43644.
 have H43643 := CSRZero.CSRZero.complement choices phase [::] te s (43643%num) E43643.
 have H43642 : CSRZero.CSRZero.z te s (43642%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43642%num) (21524%num) (43643%num) 64 E43642 H21524 (proj1 H43643) (proj2 H43643) (or_intror Logic.eq_refl).
 have H43641 : CSRZero.CSRZero.z te s (43641%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43641%num) (30757%num) E43641 T30757.
 have H43619 : CSRZero.CSRZero.z te s (43619%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43619%num) (43642%num) (43641%num) E43619 H43642 H43641.
 have H43640 := CSRZero.CSRZero.complement choices phase [::] te s (43640%num) E43640.
 have H43639 : CSRZero.CSRZero.z te s (43639%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43639%num) (21524%num) (43640%num) 64 E43639 H21524 (proj1 H43640) (proj2 H43640) (or_intror Logic.eq_refl).
 have H43638 : CSRZero.CSRZero.z te s (43638%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43638%num) (30753%num) E43638 T30753.
 have H43625 : CSRZero.CSRZero.z te s (43625%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43625%num) (43639%num) (43638%num) E43625 H43639 H43638.
 have H43637 := CSRZero.CSRZero.complement choices phase [::] te s (43637%num) E43637.
 have H43636 : CSRZero.CSRZero.z te s (43636%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43636%num) (21524%num) (43637%num) 64 E43636 H21524 (proj1 H43637) (proj2 H43637) (or_intror Logic.eq_refl).
 have H43635 : CSRZero.CSRZero.z te s (43635%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43635%num) (30749%num) E43635 T30749.
 have H43631 : CSRZero.CSRZero.z te s (43631%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43631%num) (43636%num) (43635%num) E43631 H43636 H43635.
 have H43656 := CSRZero.CSRZero.complement choices phase [::] te s (43656%num) E43656.
 have H43654 : CSRZero.CSRZero.z te s (43654%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43654%num) (21524%num) (43656%num) 64 E43654 H21524 (proj1 H43656) (proj2 H43656) (or_intror Logic.eq_refl).
 have H43653 : CSRZero.CSRZero.z te s (43653%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43653%num) (43655%num) E43653 T43655.
 have H43652 : CSRZero.CSRZero.z te s (43652%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43652%num) (43654%num) (43653%num) E43652 H43654 H43653.
 have H43634 : CSRZero.CSRZero.z te s (43634%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43634%num) (43600%num) (43652%num) (21524%num) 64 64 E43634 H43652 H21524.
 have H43633 : CSRZero.CSRZero.z te s (43633%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43633%num) (30706%num) (43634%num) (21524%num) 64 64 E43633 H43634 H21524.
 have H43632 : CSRZero.CSRZero.z te s (43632%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43632%num) (30666%num) (43633%num) (21524%num) 64 64 E43632 H43633 H21524.
 have H43626 : CSRZero.CSRZero.z te s (43626%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43626%num) (30588%num) (43632%num) (21524%num) 64 64 E43626 H43632 H21524.
 have H43630 : CSRZero.CSRZero.z te s (43630%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43630%num) (29337%num) (43631%num) (43626%num) 64 64 E43630 H43631 H43626.
 have H43629 : CSRZero.CSRZero.z te s (43629%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43629%num) (28545%num) (43630%num) (43626%num) 64 64 E43629 H43630 H43626.
 have H43628 : CSRZero.CSRZero.z te s (43628%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43628%num) (28538%num) (43629%num) (43626%num) 64 64 E43628 H43629 H43626.
 have H43627 : CSRZero.CSRZero.z te s (43627%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43627%num) (28500%num) (43628%num) (43626%num) 64 64 E43627 H43628 H43626.
 have H43620 : CSRZero.CSRZero.z te s (43620%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43620%num) (28418%num) (43627%num) (43626%num) 64 64 E43620 H43627 H43626.
 have H43624 : CSRZero.CSRZero.z te s (43624%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43624%num) (27167%num) (43625%num) (43620%num) 64 64 E43624 H43625 H43620.
 have H43623 : CSRZero.CSRZero.z te s (43623%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43623%num) (26375%num) (43624%num) (43620%num) 64 64 E43623 H43624 H43620.
 have H43622 : CSRZero.CSRZero.z te s (43622%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43622%num) (26368%num) (43623%num) (43620%num) 64 64 E43622 H43623 H43620.
 have H43621 : CSRZero.CSRZero.z te s (43621%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43621%num) (26329%num) (43622%num) (43620%num) 64 64 E43621 H43622 H43620.
 have H43615 : CSRZero.CSRZero.z te s (43615%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43615%num) (26247%num) (43621%num) (43620%num) 64 64 E43615 H43621 H43620.
 have H43618 : CSRZero.CSRZero.z te s (43618%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43618%num) (24962%num) (43619%num) (43615%num) 64 64 E43618 H43619 H43615.
 have H43617 : CSRZero.CSRZero.z te s (43617%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43617%num) (24168%num) (43618%num) (43615%num) 64 64 E43617 H43618 H43615.
 have H43616 : CSRZero.CSRZero.z te s (43616%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43616%num) (24129%num) (43617%num) (43615%num) 64 64 E43616 H43617 H43615.
 have H43609 : CSRZero.CSRZero.z te s (43609%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43609%num) (24051%num) (43616%num) (43615%num) 64 64 E43609 H43616 H43615.
 have H43613 : CSRZero.CSRZero.z te s (43613%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43613%num) (22800%num) (43614%num) (43609%num) 64 64 E43613 H43614 H43609.
 have H43612 : CSRZero.CSRZero.z te s (43612%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43612%num) (22008%num) (43613%num) (43609%num) 64 64 E43612 H43613 H43609.
 have H43611 : CSRZero.CSRZero.z te s (43611%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43611%num) (22003%num) (43612%num) (43609%num) 64 64 E43611 H43612 H43609.
 have H43610 : CSRZero.CSRZero.z te s (43610%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43610%num) (21965%num) (43611%num) (43609%num) 64 64 E43610 H43611 H43609.
 have H43603 : CSRZero.CSRZero.z te s (43603%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43603%num) (21887%num) (43610%num) (43609%num) 64 64 E43603 H43610 H43609.
 have H43607 : CSRZero.CSRZero.z te s (43607%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43607%num) (20468%num) (43608%num) (43603%num) 64 64 E43607 H43608 H43603.
 have H43606 : CSRZero.CSRZero.z te s (43606%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43606%num) (19676%num) (43607%num) (43603%num) 64 64 E43606 H43607 H43603.
 have H43605 : CSRZero.CSRZero.z te s (43605%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43605%num) (19670%num) (43606%num) (43603%num) 64 64 E43605 H43606 H43603.
 have H43604 : CSRZero.CSRZero.z te s (43604%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43604%num) (19631%num) (43605%num) (43603%num) 64 64 E43604 H43605 H43603.
 have H43602 : CSRZero.CSRZero.z te s (43602%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43602%num) (19553%num) (43604%num) (43603%num) 64 64 E43602 H43604 H43603.
 have H43601 : CSRZero.CSRZero.z te s (43601%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43601%num) (11610%num) (43602%num) (21524%num) 64 64 E43601 H43602 H21524.
 have H13767 : CSRZero.CSRZero.z te s (13767%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13767%num) (43601%num) 64 E13767 H43601.
 have H12587 : CSRZero.CSRZero.z te s (12587%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12587%num) (13767%num) 64 64 E12587 T12587 H13767.
 have H10547 : CSRZero.CSRZero.z te s (10547%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10547%num) (12587%num) 64 64 E10547 T10547 H12587.
 have H10016 := CSRZero.CSRZero.compare choices phase [::] te s (10016%num) (9901%num) (10547%num) 64 E10016 H9901 H10547 (or_intror Logic.eq_refl).
 have H13493 : CSRZero.CSRZero.z te s (13493%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13493%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13493 Logic.eq_refl). }
 have H13492 : CSRZero.CSRZero.z te s (13492%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13492%num) (13493%num) 64 E13492 H13493.
 have H12077 : CSRZero.CSRZero.z te s (12077%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12077%num) (13492%num) 64 E12077 H13492.
 have H10391 : CSRZero.CSRZero.z te s (10391%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10391%num) (9901%num) 64 64 E10391 T10391 H9901.
 have H12076 : CSRZero.CSRZero.z te s (12076%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12076%num) (10430%num) (10391%num) (12587%num) 64 64 E12076 H10391 H12587.
 exact (conj H10016 (conj H12077 H12076)).
Qed.
Print Assumptions mhartid_predicate_and_feedback.

Definition mimpid_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22054;
 lo_module_0_stmt_22583;
 lo_module_0_stmt_23229;
 lo_module_0_stmt_93618;
 lo_module_0_stmt_94245;
 lo_module_0_stmt_92767;
 lo_module_0_stmt_93088;
 lo_module_0_stmt_92431;
 lo_module_0_stmt_91063;
 lo_module_0_stmt_55129;
 lo_module_0_stmt_61222;
 lo_module_0_stmt_61223;
 lo_module_0_stmt_61224;
 lo_module_0_stmt_61225;
 lo_module_0_stmt_61227;
 lo_module_0_stmt_61228;
 lo_module_0_stmt_61229;
 lo_module_0_stmt_61230;
 lo_module_0_stmt_61232;
 lo_module_0_stmt_61233;
 lo_module_0_stmt_61234;
 lo_module_0_stmt_61235;
 lo_module_0_stmt_61237;
 lo_module_0_stmt_61238;
 lo_module_0_stmt_61239;
 lo_module_0_stmt_61240;
 lo_module_0_stmt_61242;
 lo_module_0_stmt_61243;
 lo_module_0_stmt_61244;
 lo_module_0_stmt_61245;
 lo_module_0_stmt_61213;
 lo_module_0_stmt_61214;
 lo_module_0_stmt_61216;
 lo_module_0_stmt_61217;
 lo_module_0_stmt_61218;
 lo_module_0_stmt_61246;
 lo_module_0_stmt_61247;
 lo_module_0_stmt_61248;
 lo_module_0_stmt_61249;
 lo_module_0_stmt_61250;
 lo_module_0_stmt_61251;
 lo_module_0_stmt_61252;
 lo_module_0_stmt_61253;
 lo_module_0_stmt_61254;
 lo_module_0_stmt_61255;
 lo_module_0_stmt_61256;
 lo_module_0_stmt_61257;
 lo_module_0_stmt_61258;
 lo_module_0_stmt_61259;
 lo_module_0_stmt_61260;
 lo_module_0_stmt_61261;
 lo_module_0_stmt_61262;
 lo_module_0_stmt_61263;
 lo_module_0_stmt_61264;
 lo_module_0_stmt_61265;
 lo_module_0_stmt_61266;
 lo_module_0_stmt_61267;
 lo_module_0_stmt_61268;
 lo_module_0_stmt_61269;
 lo_module_0_stmt_61270;
 lo_module_0_stmt_61271;
 lo_module_0_stmt_61272;
 lo_module_0_stmt_61273;
 lo_module_0_stmt_61274;
 lo_module_0_stmt_88563;
 lo_module_0_stmt_90514;
 lo_module_0_stmt_91927;
 lo_module_0_stmt_89435;
 lo_module_0_stmt_89436;
 lo_module_0_stmt_89437;
 lo_module_0_stmt_92120;
 lo_module_0_stmt_89161].
Definition mimpid_widths : seq (VarOrder.T * nat) := [::
 ((76356%num), 64);
 ((8850%num), 64);
 ((8166%num), 64);
 ((9532%num), 64);
 ((9902%num), 64);
 ((11530%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((43713%num), 64);
 ((12588%num), 64);
 ((10550%num), 64);
 ((10392%num), 64)].
Lemma mimpid_predicate_and_feedback choices phase te s :
 equations choices phase te s mimpid_slice -> widths te mimpid_widths ->
 CSRZero.CSRZero.z te s (76604%num) 64 -> CSRZero.CSRZero.z te s (11529%num) 64 ->
 Store.acc (10018%num) s = [::true] /\ CSRZero.CSRZero.z te s (12079%num) 64 /\ CSRZero.CSRZero.z te s (12078%num) 64.
Proof.
 move=> E T H76604 H11529.
 destruct T as [T76356 T].
 destruct T as [T8850 T].
 destruct T as [T8166 T].
 destruct T as [T9532 T].
 destruct T as [T9902 T].
 destruct T as [T11530 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T43713 T].
 destruct T as [T12588 T].
 destruct T as [T10550 T].
 destruct T as [T10392 T].
 destruct E as [E76927 E].
 destruct E as [E76356 E].
 destruct E as [E8850 E].
 destruct E as [E8165 E].
 destruct E as [E8166 E].
 destruct E as [E9531 E].
 destruct E as [E9532 E].
 destruct E as [E9902 E].
 destruct E as [E11530 E].
 destruct E as [E21527 E].
 destruct E as [E43707 E].
 destruct E as [E43706 E].
 destruct E as [E43705 E].
 destruct E as [E43666 E].
 destruct E as [E43704 E].
 destruct E as [E43703 E].
 destruct E as [E43702 E].
 destruct E as [E43672 E].
 destruct E as [E43701 E].
 destruct E as [E43700 E].
 destruct E as [E43699 E].
 destruct E as [E43677 E].
 destruct E as [E43698 E].
 destruct E as [E43697 E].
 destruct E as [E43696 E].
 destruct E as [E43683 E].
 destruct E as [E43695 E].
 destruct E as [E43694 E].
 destruct E as [E43693 E].
 destruct E as [E43689 E].
 destruct E as [E43714 E].
 destruct E as [E43712 E].
 destruct E as [E43711 E].
 destruct E as [E43710 E].
 destruct E as [E43692 E].
 destruct E as [E43691 E].
 destruct E as [E43690 E].
 destruct E as [E43684 E].
 destruct E as [E43688 E].
 destruct E as [E43687 E].
 destruct E as [E43686 E].
 destruct E as [E43685 E].
 destruct E as [E43678 E].
 destruct E as [E43682 E].
 destruct E as [E43681 E].
 destruct E as [E43680 E].
 destruct E as [E43679 E].
 destruct E as [E43673 E].
 destruct E as [E43676 E].
 destruct E as [E43675 E].
 destruct E as [E43674 E].
 destruct E as [E43667 E].
 destruct E as [E43671 E].
 destruct E as [E43670 E].
 destruct E as [E43669 E].
 destruct E as [E43668 E].
 destruct E as [E43661 E].
 destruct E as [E43665 E].
 destruct E as [E43664 E].
 destruct E as [E43663 E].
 destruct E as [E43662 E].
 destruct E as [E43660 E].
 destruct E as [E43659 E].
 destruct E as [E13768 E].
 destruct E as [E12588 E].
 destruct E as [E10550 E].
 destruct E as [E10018 E].
 destruct E as [E13495 E].
 destruct E as [E13494 E].
 destruct E as [E12079 E].
 destruct E as [E10392 E].
 destruct E as [E12078 E].
 have H76927 : CSRZero.CSRZero.z te s (76927%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76927%num) (76604%num) 64 E76927 H76604.
 have H76356 : CSRZero.CSRZero.z te s (76356%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76356%num) (76927%num) 64 64 E76356 T76356 H76927.
 have H8850 : CSRZero.CSRZero.z te s (8850%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8850%num) (76356%num) 64 64 E8850 T8850 H76356.
 have H8165 : CSRZero.CSRZero.z te s (8165%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8165%num) (8850%num) 64 E8165 H8850.
 have H8166 : CSRZero.CSRZero.z te s (8166%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8166%num) (8165%num) 64 64 E8166 T8166 H8165.
 have H9531 : CSRZero.CSRZero.z te s (9531%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9531%num) (8166%num) 64 E9531 H8166.
 have H9532 : CSRZero.CSRZero.z te s (9532%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9532%num) (9531%num) 64 64 E9532 T9532 H9531.
 have H9902 : CSRZero.CSRZero.z te s (9902%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9902%num) (9532%num) 64 64 E9902 T9902 H9532.
 have H11530 : CSRZero.CSRZero.z te s (11530%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11530%num) (11529%num) 64 64 E11530 T11530 H11529.
 have H21527 : CSRZero.CSRZero.z te s (21527%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21527%num) (11530%num) 64 E21527 H11530.
 have H43707 := CSRZero.CSRZero.complement choices phase [::] te s (43707%num) E43707.
 have H43706 : CSRZero.CSRZero.z te s (43706%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43706%num) (21527%num) (43707%num) 64 E43706 H21527 (proj1 H43707) (proj2 H43707) (or_intror Logic.eq_refl).
 have H43705 : CSRZero.CSRZero.z te s (43705%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43705%num) (30765%num) E43705 T30765.
 have H43666 : CSRZero.CSRZero.z te s (43666%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43666%num) (43706%num) (43705%num) E43666 H43706 H43705.
 have H43704 := CSRZero.CSRZero.complement choices phase [::] te s (43704%num) E43704.
 have H43703 : CSRZero.CSRZero.z te s (43703%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43703%num) (21527%num) (43704%num) 64 E43703 H21527 (proj1 H43704) (proj2 H43704) (or_intror Logic.eq_refl).
 have H43702 : CSRZero.CSRZero.z te s (43702%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43702%num) (30761%num) E43702 T30761.
 have H43672 : CSRZero.CSRZero.z te s (43672%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43672%num) (43703%num) (43702%num) E43672 H43703 H43702.
 have H43701 := CSRZero.CSRZero.complement choices phase [::] te s (43701%num) E43701.
 have H43700 : CSRZero.CSRZero.z te s (43700%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43700%num) (21527%num) (43701%num) 64 E43700 H21527 (proj1 H43701) (proj2 H43701) (or_intror Logic.eq_refl).
 have H43699 : CSRZero.CSRZero.z te s (43699%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43699%num) (30757%num) E43699 T30757.
 have H43677 : CSRZero.CSRZero.z te s (43677%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43677%num) (43700%num) (43699%num) E43677 H43700 H43699.
 have H43698 := CSRZero.CSRZero.complement choices phase [::] te s (43698%num) E43698.
 have H43697 : CSRZero.CSRZero.z te s (43697%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43697%num) (21527%num) (43698%num) 64 E43697 H21527 (proj1 H43698) (proj2 H43698) (or_intror Logic.eq_refl).
 have H43696 : CSRZero.CSRZero.z te s (43696%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43696%num) (30753%num) E43696 T30753.
 have H43683 : CSRZero.CSRZero.z te s (43683%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43683%num) (43697%num) (43696%num) E43683 H43697 H43696.
 have H43695 := CSRZero.CSRZero.complement choices phase [::] te s (43695%num) E43695.
 have H43694 : CSRZero.CSRZero.z te s (43694%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43694%num) (21527%num) (43695%num) 64 E43694 H21527 (proj1 H43695) (proj2 H43695) (or_intror Logic.eq_refl).
 have H43693 : CSRZero.CSRZero.z te s (43693%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43693%num) (30749%num) E43693 T30749.
 have H43689 : CSRZero.CSRZero.z te s (43689%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43689%num) (43694%num) (43693%num) E43689 H43694 H43693.
 have H43714 := CSRZero.CSRZero.complement choices phase [::] te s (43714%num) E43714.
 have H43712 : CSRZero.CSRZero.z te s (43712%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43712%num) (21527%num) (43714%num) 64 E43712 H21527 (proj1 H43714) (proj2 H43714) (or_intror Logic.eq_refl).
 have H43711 : CSRZero.CSRZero.z te s (43711%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43711%num) (43713%num) E43711 T43713.
 have H43710 : CSRZero.CSRZero.z te s (43710%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43710%num) (43712%num) (43711%num) E43710 H43712 H43711.
 have H43692 : CSRZero.CSRZero.z te s (43692%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43692%num) (43658%num) (43710%num) (21527%num) 64 64 E43692 H43710 H21527.
 have H43691 : CSRZero.CSRZero.z te s (43691%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43691%num) (30706%num) (43692%num) (21527%num) 64 64 E43691 H43692 H21527.
 have H43690 : CSRZero.CSRZero.z te s (43690%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43690%num) (30666%num) (43691%num) (21527%num) 64 64 E43690 H43691 H21527.
 have H43684 : CSRZero.CSRZero.z te s (43684%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43684%num) (30588%num) (43690%num) (21527%num) 64 64 E43684 H43690 H21527.
 have H43688 : CSRZero.CSRZero.z te s (43688%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43688%num) (29341%num) (43689%num) (43684%num) 64 64 E43688 H43689 H43684.
 have H43687 : CSRZero.CSRZero.z te s (43687%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43687%num) (28545%num) (43688%num) (43684%num) 64 64 E43687 H43688 H43684.
 have H43686 : CSRZero.CSRZero.z te s (43686%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43686%num) (28538%num) (43687%num) (43684%num) 64 64 E43686 H43687 H43684.
 have H43685 : CSRZero.CSRZero.z te s (43685%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43685%num) (28500%num) (43686%num) (43684%num) 64 64 E43685 H43686 H43684.
 have H43678 : CSRZero.CSRZero.z te s (43678%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43678%num) (28418%num) (43685%num) (43684%num) 64 64 E43678 H43685 H43684.
 have H43682 : CSRZero.CSRZero.z te s (43682%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43682%num) (27171%num) (43683%num) (43678%num) 64 64 E43682 H43683 H43678.
 have H43681 : CSRZero.CSRZero.z te s (43681%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43681%num) (26375%num) (43682%num) (43678%num) 64 64 E43681 H43682 H43678.
 have H43680 : CSRZero.CSRZero.z te s (43680%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43680%num) (26368%num) (43681%num) (43678%num) 64 64 E43680 H43681 H43678.
 have H43679 : CSRZero.CSRZero.z te s (43679%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43679%num) (26329%num) (43680%num) (43678%num) 64 64 E43679 H43680 H43678.
 have H43673 : CSRZero.CSRZero.z te s (43673%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43673%num) (26247%num) (43679%num) (43678%num) 64 64 E43673 H43679 H43678.
 have H43676 : CSRZero.CSRZero.z te s (43676%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43676%num) (24966%num) (43677%num) (43673%num) 64 64 E43676 H43677 H43673.
 have H43675 : CSRZero.CSRZero.z te s (43675%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43675%num) (24168%num) (43676%num) (43673%num) 64 64 E43675 H43676 H43673.
 have H43674 : CSRZero.CSRZero.z te s (43674%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43674%num) (24129%num) (43675%num) (43673%num) 64 64 E43674 H43675 H43673.
 have H43667 : CSRZero.CSRZero.z te s (43667%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43667%num) (24051%num) (43674%num) (43673%num) 64 64 E43667 H43674 H43673.
 have H43671 : CSRZero.CSRZero.z te s (43671%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43671%num) (22804%num) (43672%num) (43667%num) 64 64 E43671 H43672 H43667.
 have H43670 : CSRZero.CSRZero.z te s (43670%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43670%num) (22008%num) (43671%num) (43667%num) 64 64 E43670 H43671 H43667.
 have H43669 : CSRZero.CSRZero.z te s (43669%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43669%num) (22003%num) (43670%num) (43667%num) 64 64 E43669 H43670 H43667.
 have H43668 : CSRZero.CSRZero.z te s (43668%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43668%num) (21965%num) (43669%num) (43667%num) 64 64 E43668 H43669 H43667.
 have H43661 : CSRZero.CSRZero.z te s (43661%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43661%num) (21887%num) (43668%num) (43667%num) 64 64 E43661 H43668 H43667.
 have H43665 : CSRZero.CSRZero.z te s (43665%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43665%num) (20472%num) (43666%num) (43661%num) 64 64 E43665 H43666 H43661.
 have H43664 : CSRZero.CSRZero.z te s (43664%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43664%num) (19676%num) (43665%num) (43661%num) 64 64 E43664 H43665 H43661.
 have H43663 : CSRZero.CSRZero.z te s (43663%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43663%num) (19670%num) (43664%num) (43661%num) 64 64 E43663 H43664 H43661.
 have H43662 : CSRZero.CSRZero.z te s (43662%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43662%num) (19631%num) (43663%num) (43661%num) 64 64 E43662 H43663 H43661.
 have H43660 : CSRZero.CSRZero.z te s (43660%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43660%num) (19553%num) (43662%num) (43661%num) 64 64 E43660 H43662 H43661.
 have H43659 : CSRZero.CSRZero.z te s (43659%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43659%num) (11610%num) (43660%num) (21527%num) 64 64 E43659 H43660 H21527.
 have H13768 : CSRZero.CSRZero.z te s (13768%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13768%num) (43659%num) 64 E13768 H43659.
 have H12588 : CSRZero.CSRZero.z te s (12588%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12588%num) (13768%num) 64 64 E12588 T12588 H13768.
 have H10550 : CSRZero.CSRZero.z te s (10550%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10550%num) (12588%num) 64 64 E10550 T10550 H12588.
 have H10018 := CSRZero.CSRZero.compare choices phase [::] te s (10018%num) (9902%num) (10550%num) 64 E10018 H9902 H10550 (or_intror Logic.eq_refl).
 have H13495 : CSRZero.CSRZero.z te s (13495%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13495%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13495 Logic.eq_refl). }
 have H13494 : CSRZero.CSRZero.z te s (13494%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13494%num) (13495%num) 64 E13494 H13495.
 have H12079 : CSRZero.CSRZero.z te s (12079%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12079%num) (13494%num) 64 E12079 H13494.
 have H10392 : CSRZero.CSRZero.z te s (10392%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10392%num) (9902%num) 64 64 E10392 T10392 H9902.
 have H12078 : CSRZero.CSRZero.z te s (12078%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12078%num) (10430%num) (10392%num) (12588%num) 64 64 E12078 H10392 H12588.
 exact (conj H10018 (conj H12079 H12078)).
Qed.
Print Assumptions mimpid_predicate_and_feedback.

Definition marchid_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22053;
 lo_module_0_stmt_22582;
 lo_module_0_stmt_23228;
 lo_module_0_stmt_93617;
 lo_module_0_stmt_94244;
 lo_module_0_stmt_92766;
 lo_module_0_stmt_93087;
 lo_module_0_stmt_92430;
 lo_module_0_stmt_91062;
 lo_module_0_stmt_55131;
 lo_module_0_stmt_61158;
 lo_module_0_stmt_61159;
 lo_module_0_stmt_61160;
 lo_module_0_stmt_61161;
 lo_module_0_stmt_61163;
 lo_module_0_stmt_61164;
 lo_module_0_stmt_61165;
 lo_module_0_stmt_61166;
 lo_module_0_stmt_61168;
 lo_module_0_stmt_61169;
 lo_module_0_stmt_61170;
 lo_module_0_stmt_61171;
 lo_module_0_stmt_61173;
 lo_module_0_stmt_61174;
 lo_module_0_stmt_61175;
 lo_module_0_stmt_61176;
 lo_module_0_stmt_61178;
 lo_module_0_stmt_61179;
 lo_module_0_stmt_61180;
 lo_module_0_stmt_61181;
 lo_module_0_stmt_61149;
 lo_module_0_stmt_61150;
 lo_module_0_stmt_61152;
 lo_module_0_stmt_61153;
 lo_module_0_stmt_61154;
 lo_module_0_stmt_61182;
 lo_module_0_stmt_61183;
 lo_module_0_stmt_61184;
 lo_module_0_stmt_61185;
 lo_module_0_stmt_61186;
 lo_module_0_stmt_61187;
 lo_module_0_stmt_61188;
 lo_module_0_stmt_61189;
 lo_module_0_stmt_61190;
 lo_module_0_stmt_61191;
 lo_module_0_stmt_61192;
 lo_module_0_stmt_61193;
 lo_module_0_stmt_61194;
 lo_module_0_stmt_61195;
 lo_module_0_stmt_61196;
 lo_module_0_stmt_61197;
 lo_module_0_stmt_61198;
 lo_module_0_stmt_61199;
 lo_module_0_stmt_61200;
 lo_module_0_stmt_61201;
 lo_module_0_stmt_61202;
 lo_module_0_stmt_61203;
 lo_module_0_stmt_61204;
 lo_module_0_stmt_61205;
 lo_module_0_stmt_61206;
 lo_module_0_stmt_61207;
 lo_module_0_stmt_61208;
 lo_module_0_stmt_61209;
 lo_module_0_stmt_61210;
 lo_module_0_stmt_88562;
 lo_module_0_stmt_90513;
 lo_module_0_stmt_91923;
 lo_module_0_stmt_89432;
 lo_module_0_stmt_89433;
 lo_module_0_stmt_89434;
 lo_module_0_stmt_92119;
 lo_module_0_stmt_89160].
Definition marchid_widths : seq (VarOrder.T * nat) := [::
 ((76357%num), 64);
 ((8851%num), 64);
 ((8168%num), 64);
 ((9534%num), 64);
 ((9903%num), 64);
 ((11532%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((43771%num), 64);
 ((12589%num), 64);
 ((10553%num), 64);
 ((10393%num), 64)].
Lemma marchid_predicate_and_feedback choices phase te s :
 equations choices phase te s marchid_slice -> widths te marchid_widths ->
 CSRZero.CSRZero.z te s (76606%num) 64 -> CSRZero.CSRZero.z te s (11531%num) 64 ->
 Store.acc (10020%num) s = [::true] /\ CSRZero.CSRZero.z te s (12081%num) 64 /\ CSRZero.CSRZero.z te s (12080%num) 64.
Proof.
 move=> E T H76606 H11531.
 destruct T as [T76357 T].
 destruct T as [T8851 T].
 destruct T as [T8168 T].
 destruct T as [T9534 T].
 destruct T as [T9903 T].
 destruct T as [T11532 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T43771 T].
 destruct T as [T12589 T].
 destruct T as [T10553 T].
 destruct T as [T10393 T].
 destruct E as [E76928 E].
 destruct E as [E76357 E].
 destruct E as [E8851 E].
 destruct E as [E8167 E].
 destruct E as [E8168 E].
 destruct E as [E9533 E].
 destruct E as [E9534 E].
 destruct E as [E9903 E].
 destruct E as [E11532 E].
 destruct E as [E21530 E].
 destruct E as [E43765 E].
 destruct E as [E43764 E].
 destruct E as [E43763 E].
 destruct E as [E43724 E].
 destruct E as [E43762 E].
 destruct E as [E43761 E].
 destruct E as [E43760 E].
 destruct E as [E43730 E].
 destruct E as [E43759 E].
 destruct E as [E43758 E].
 destruct E as [E43757 E].
 destruct E as [E43735 E].
 destruct E as [E43756 E].
 destruct E as [E43755 E].
 destruct E as [E43754 E].
 destruct E as [E43741 E].
 destruct E as [E43753 E].
 destruct E as [E43752 E].
 destruct E as [E43751 E].
 destruct E as [E43747 E].
 destruct E as [E43772 E].
 destruct E as [E43770 E].
 destruct E as [E43769 E].
 destruct E as [E43768 E].
 destruct E as [E43750 E].
 destruct E as [E43749 E].
 destruct E as [E43748 E].
 destruct E as [E43742 E].
 destruct E as [E43746 E].
 destruct E as [E43745 E].
 destruct E as [E43744 E].
 destruct E as [E43743 E].
 destruct E as [E43736 E].
 destruct E as [E43740 E].
 destruct E as [E43739 E].
 destruct E as [E43738 E].
 destruct E as [E43737 E].
 destruct E as [E43731 E].
 destruct E as [E43734 E].
 destruct E as [E43733 E].
 destruct E as [E43732 E].
 destruct E as [E43725 E].
 destruct E as [E43729 E].
 destruct E as [E43728 E].
 destruct E as [E43727 E].
 destruct E as [E43726 E].
 destruct E as [E43719 E].
 destruct E as [E43723 E].
 destruct E as [E43722 E].
 destruct E as [E43721 E].
 destruct E as [E43720 E].
 destruct E as [E43718 E].
 destruct E as [E43717 E].
 destruct E as [E13769 E].
 destruct E as [E12589 E].
 destruct E as [E10553 E].
 destruct E as [E10020 E].
 destruct E as [E13497 E].
 destruct E as [E13496 E].
 destruct E as [E12081 E].
 destruct E as [E10393 E].
 destruct E as [E12080 E].
 have H76928 : CSRZero.CSRZero.z te s (76928%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76928%num) (76606%num) 64 E76928 H76606.
 have H76357 : CSRZero.CSRZero.z te s (76357%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76357%num) (76928%num) 64 64 E76357 T76357 H76928.
 have H8851 : CSRZero.CSRZero.z te s (8851%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8851%num) (76357%num) 64 64 E8851 T8851 H76357.
 have H8167 : CSRZero.CSRZero.z te s (8167%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8167%num) (8851%num) 64 E8167 H8851.
 have H8168 : CSRZero.CSRZero.z te s (8168%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8168%num) (8167%num) 64 64 E8168 T8168 H8167.
 have H9533 : CSRZero.CSRZero.z te s (9533%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9533%num) (8168%num) 64 E9533 H8168.
 have H9534 : CSRZero.CSRZero.z te s (9534%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9534%num) (9533%num) 64 64 E9534 T9534 H9533.
 have H9903 : CSRZero.CSRZero.z te s (9903%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9903%num) (9534%num) 64 64 E9903 T9903 H9534.
 have H11532 : CSRZero.CSRZero.z te s (11532%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11532%num) (11531%num) 64 64 E11532 T11532 H11531.
 have H21530 : CSRZero.CSRZero.z te s (21530%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21530%num) (11532%num) 64 E21530 H11532.
 have H43765 := CSRZero.CSRZero.complement choices phase [::] te s (43765%num) E43765.
 have H43764 : CSRZero.CSRZero.z te s (43764%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43764%num) (21530%num) (43765%num) 64 E43764 H21530 (proj1 H43765) (proj2 H43765) (or_intror Logic.eq_refl).
 have H43763 : CSRZero.CSRZero.z te s (43763%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43763%num) (30765%num) E43763 T30765.
 have H43724 : CSRZero.CSRZero.z te s (43724%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43724%num) (43764%num) (43763%num) E43724 H43764 H43763.
 have H43762 := CSRZero.CSRZero.complement choices phase [::] te s (43762%num) E43762.
 have H43761 : CSRZero.CSRZero.z te s (43761%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43761%num) (21530%num) (43762%num) 64 E43761 H21530 (proj1 H43762) (proj2 H43762) (or_intror Logic.eq_refl).
 have H43760 : CSRZero.CSRZero.z te s (43760%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43760%num) (30761%num) E43760 T30761.
 have H43730 : CSRZero.CSRZero.z te s (43730%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43730%num) (43761%num) (43760%num) E43730 H43761 H43760.
 have H43759 := CSRZero.CSRZero.complement choices phase [::] te s (43759%num) E43759.
 have H43758 : CSRZero.CSRZero.z te s (43758%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43758%num) (21530%num) (43759%num) 64 E43758 H21530 (proj1 H43759) (proj2 H43759) (or_intror Logic.eq_refl).
 have H43757 : CSRZero.CSRZero.z te s (43757%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43757%num) (30757%num) E43757 T30757.
 have H43735 : CSRZero.CSRZero.z te s (43735%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43735%num) (43758%num) (43757%num) E43735 H43758 H43757.
 have H43756 := CSRZero.CSRZero.complement choices phase [::] te s (43756%num) E43756.
 have H43755 : CSRZero.CSRZero.z te s (43755%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43755%num) (21530%num) (43756%num) 64 E43755 H21530 (proj1 H43756) (proj2 H43756) (or_intror Logic.eq_refl).
 have H43754 : CSRZero.CSRZero.z te s (43754%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43754%num) (30753%num) E43754 T30753.
 have H43741 : CSRZero.CSRZero.z te s (43741%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43741%num) (43755%num) (43754%num) E43741 H43755 H43754.
 have H43753 := CSRZero.CSRZero.complement choices phase [::] te s (43753%num) E43753.
 have H43752 : CSRZero.CSRZero.z te s (43752%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43752%num) (21530%num) (43753%num) 64 E43752 H21530 (proj1 H43753) (proj2 H43753) (or_intror Logic.eq_refl).
 have H43751 : CSRZero.CSRZero.z te s (43751%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43751%num) (30749%num) E43751 T30749.
 have H43747 : CSRZero.CSRZero.z te s (43747%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43747%num) (43752%num) (43751%num) E43747 H43752 H43751.
 have H43772 := CSRZero.CSRZero.complement choices phase [::] te s (43772%num) E43772.
 have H43770 : CSRZero.CSRZero.z te s (43770%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43770%num) (21530%num) (43772%num) 64 E43770 H21530 (proj1 H43772) (proj2 H43772) (or_intror Logic.eq_refl).
 have H43769 : CSRZero.CSRZero.z te s (43769%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43769%num) (43771%num) E43769 T43771.
 have H43768 : CSRZero.CSRZero.z te s (43768%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43768%num) (43770%num) (43769%num) E43768 H43770 H43769.
 have H43750 : CSRZero.CSRZero.z te s (43750%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43750%num) (43716%num) (43768%num) (21530%num) 64 64 E43750 H43768 H21530.
 have H43749 : CSRZero.CSRZero.z te s (43749%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43749%num) (30706%num) (43750%num) (21530%num) 64 64 E43749 H43750 H21530.
 have H43748 : CSRZero.CSRZero.z te s (43748%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43748%num) (30666%num) (43749%num) (21530%num) 64 64 E43748 H43749 H21530.
 have H43742 : CSRZero.CSRZero.z te s (43742%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43742%num) (30588%num) (43748%num) (21530%num) 64 64 E43742 H43748 H21530.
 have H43746 : CSRZero.CSRZero.z te s (43746%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43746%num) (29345%num) (43747%num) (43742%num) 64 64 E43746 H43747 H43742.
 have H43745 : CSRZero.CSRZero.z te s (43745%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43745%num) (28545%num) (43746%num) (43742%num) 64 64 E43745 H43746 H43742.
 have H43744 : CSRZero.CSRZero.z te s (43744%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43744%num) (28538%num) (43745%num) (43742%num) 64 64 E43744 H43745 H43742.
 have H43743 : CSRZero.CSRZero.z te s (43743%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43743%num) (28500%num) (43744%num) (43742%num) 64 64 E43743 H43744 H43742.
 have H43736 : CSRZero.CSRZero.z te s (43736%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43736%num) (28418%num) (43743%num) (43742%num) 64 64 E43736 H43743 H43742.
 have H43740 : CSRZero.CSRZero.z te s (43740%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43740%num) (27175%num) (43741%num) (43736%num) 64 64 E43740 H43741 H43736.
 have H43739 : CSRZero.CSRZero.z te s (43739%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43739%num) (26375%num) (43740%num) (43736%num) 64 64 E43739 H43740 H43736.
 have H43738 : CSRZero.CSRZero.z te s (43738%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43738%num) (26368%num) (43739%num) (43736%num) 64 64 E43738 H43739 H43736.
 have H43737 : CSRZero.CSRZero.z te s (43737%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43737%num) (26329%num) (43738%num) (43736%num) 64 64 E43737 H43738 H43736.
 have H43731 : CSRZero.CSRZero.z te s (43731%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43731%num) (26247%num) (43737%num) (43736%num) 64 64 E43731 H43737 H43736.
 have H43734 : CSRZero.CSRZero.z te s (43734%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43734%num) (24970%num) (43735%num) (43731%num) 64 64 E43734 H43735 H43731.
 have H43733 : CSRZero.CSRZero.z te s (43733%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43733%num) (24168%num) (43734%num) (43731%num) 64 64 E43733 H43734 H43731.
 have H43732 : CSRZero.CSRZero.z te s (43732%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43732%num) (24129%num) (43733%num) (43731%num) 64 64 E43732 H43733 H43731.
 have H43725 : CSRZero.CSRZero.z te s (43725%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43725%num) (24051%num) (43732%num) (43731%num) 64 64 E43725 H43732 H43731.
 have H43729 : CSRZero.CSRZero.z te s (43729%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43729%num) (22808%num) (43730%num) (43725%num) 64 64 E43729 H43730 H43725.
 have H43728 : CSRZero.CSRZero.z te s (43728%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43728%num) (22008%num) (43729%num) (43725%num) 64 64 E43728 H43729 H43725.
 have H43727 : CSRZero.CSRZero.z te s (43727%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43727%num) (22003%num) (43728%num) (43725%num) 64 64 E43727 H43728 H43725.
 have H43726 : CSRZero.CSRZero.z te s (43726%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43726%num) (21965%num) (43727%num) (43725%num) 64 64 E43726 H43727 H43725.
 have H43719 : CSRZero.CSRZero.z te s (43719%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43719%num) (21887%num) (43726%num) (43725%num) 64 64 E43719 H43726 H43725.
 have H43723 : CSRZero.CSRZero.z te s (43723%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43723%num) (20476%num) (43724%num) (43719%num) 64 64 E43723 H43724 H43719.
 have H43722 : CSRZero.CSRZero.z te s (43722%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43722%num) (19676%num) (43723%num) (43719%num) 64 64 E43722 H43723 H43719.
 have H43721 : CSRZero.CSRZero.z te s (43721%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43721%num) (19670%num) (43722%num) (43719%num) 64 64 E43721 H43722 H43719.
 have H43720 : CSRZero.CSRZero.z te s (43720%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43720%num) (19631%num) (43721%num) (43719%num) 64 64 E43720 H43721 H43719.
 have H43718 : CSRZero.CSRZero.z te s (43718%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43718%num) (19553%num) (43720%num) (43719%num) 64 64 E43718 H43720 H43719.
 have H43717 : CSRZero.CSRZero.z te s (43717%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43717%num) (11610%num) (43718%num) (21530%num) 64 64 E43717 H43718 H21530.
 have H13769 : CSRZero.CSRZero.z te s (13769%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13769%num) (43717%num) 64 E13769 H43717.
 have H12589 : CSRZero.CSRZero.z te s (12589%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12589%num) (13769%num) 64 64 E12589 T12589 H13769.
 have H10553 : CSRZero.CSRZero.z te s (10553%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10553%num) (12589%num) 64 64 E10553 T10553 H12589.
 have H10020 := CSRZero.CSRZero.compare choices phase [::] te s (10020%num) (9903%num) (10553%num) 64 E10020 H9903 H10553 (or_intror Logic.eq_refl).
 have H13497 : CSRZero.CSRZero.z te s (13497%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13497%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13497 Logic.eq_refl). }
 have H13496 : CSRZero.CSRZero.z te s (13496%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13496%num) (13497%num) 64 E13496 H13497.
 have H12081 : CSRZero.CSRZero.z te s (12081%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12081%num) (13496%num) 64 E12081 H13496.
 have H10393 : CSRZero.CSRZero.z te s (10393%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10393%num) (9903%num) 64 64 E10393 T10393 H9903.
 have H12080 : CSRZero.CSRZero.z te s (12080%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12080%num) (10430%num) (10393%num) (12589%num) 64 64 E12080 H10393 H12589.
 exact (conj H10020 (conj H12081 H12080)).
Qed.
Print Assumptions marchid_predicate_and_feedback.

Definition mvendorid_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22052;
 lo_module_0_stmt_22581;
 lo_module_0_stmt_23227;
 lo_module_0_stmt_93616;
 lo_module_0_stmt_94243;
 lo_module_0_stmt_92765;
 lo_module_0_stmt_93086;
 lo_module_0_stmt_92429;
 lo_module_0_stmt_91061;
 lo_module_0_stmt_55133;
 lo_module_0_stmt_61094;
 lo_module_0_stmt_61095;
 lo_module_0_stmt_61096;
 lo_module_0_stmt_61097;
 lo_module_0_stmt_61099;
 lo_module_0_stmt_61100;
 lo_module_0_stmt_61101;
 lo_module_0_stmt_61102;
 lo_module_0_stmt_61104;
 lo_module_0_stmt_61105;
 lo_module_0_stmt_61106;
 lo_module_0_stmt_61107;
 lo_module_0_stmt_61109;
 lo_module_0_stmt_61110;
 lo_module_0_stmt_61111;
 lo_module_0_stmt_61112;
 lo_module_0_stmt_61114;
 lo_module_0_stmt_61115;
 lo_module_0_stmt_61116;
 lo_module_0_stmt_61117;
 lo_module_0_stmt_61085;
 lo_module_0_stmt_61086;
 lo_module_0_stmt_61088;
 lo_module_0_stmt_61089;
 lo_module_0_stmt_61090;
 lo_module_0_stmt_61118;
 lo_module_0_stmt_61119;
 lo_module_0_stmt_61120;
 lo_module_0_stmt_61121;
 lo_module_0_stmt_61122;
 lo_module_0_stmt_61123;
 lo_module_0_stmt_61124;
 lo_module_0_stmt_61125;
 lo_module_0_stmt_61126;
 lo_module_0_stmt_61127;
 lo_module_0_stmt_61128;
 lo_module_0_stmt_61129;
 lo_module_0_stmt_61130;
 lo_module_0_stmt_61131;
 lo_module_0_stmt_61132;
 lo_module_0_stmt_61133;
 lo_module_0_stmt_61134;
 lo_module_0_stmt_61135;
 lo_module_0_stmt_61136;
 lo_module_0_stmt_61137;
 lo_module_0_stmt_61138;
 lo_module_0_stmt_61139;
 lo_module_0_stmt_61140;
 lo_module_0_stmt_61141;
 lo_module_0_stmt_61142;
 lo_module_0_stmt_61143;
 lo_module_0_stmt_61144;
 lo_module_0_stmt_61145;
 lo_module_0_stmt_61146;
 lo_module_0_stmt_88561;
 lo_module_0_stmt_90512;
 lo_module_0_stmt_91919;
 lo_module_0_stmt_89429;
 lo_module_0_stmt_89430;
 lo_module_0_stmt_89431;
 lo_module_0_stmt_92118;
 lo_module_0_stmt_89159].
Definition mvendorid_widths : seq (VarOrder.T * nat) := [::
 ((76358%num), 32);
 ((8852%num), 32);
 ((8170%num), 32);
 ((9536%num), 32);
 ((9904%num), 32);
 ((11534%num), 32);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((43826%num), 64);
 ((12590%num), 32);
 ((10556%num), 32);
 ((10394%num), 32)].
Lemma mvendorid_predicate_and_feedback choices phase te s :
 equations choices phase te s mvendorid_slice -> widths te mvendorid_widths ->
 CSRZero.CSRZero.z te s (76608%num) 64 -> CSRZero.CSRZero.z te s (11533%num) 32 ->
 Store.acc (10022%num) s = [::true] /\ CSRZero.CSRZero.z te s (12083%num) 32 /\ CSRZero.CSRZero.z te s (12082%num) 32.
Proof.
 move=> E T H76608 H11533.
 destruct T as [T76358 T].
 destruct T as [T8852 T].
 destruct T as [T8170 T].
 destruct T as [T9536 T].
 destruct T as [T9904 T].
 destruct T as [T11534 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T43826 T].
 destruct T as [T12590 T].
 destruct T as [T10556 T].
 destruct T as [T10394 T].
 destruct E as [E76929 E].
 destruct E as [E76358 E].
 destruct E as [E8852 E].
 destruct E as [E8169 E].
 destruct E as [E8170 E].
 destruct E as [E9535 E].
 destruct E as [E9536 E].
 destruct E as [E9904 E].
 destruct E as [E11534 E].
 destruct E as [E21532 E].
 destruct E as [E43822 E].
 destruct E as [E43821 E].
 destruct E as [E43820 E].
 destruct E as [E43781 E].
 destruct E as [E43819 E].
 destruct E as [E43818 E].
 destruct E as [E43817 E].
 destruct E as [E43787 E].
 destruct E as [E43816 E].
 destruct E as [E43815 E].
 destruct E as [E43814 E].
 destruct E as [E43792 E].
 destruct E as [E43813 E].
 destruct E as [E43812 E].
 destruct E as [E43811 E].
 destruct E as [E43798 E].
 destruct E as [E43810 E].
 destruct E as [E43809 E].
 destruct E as [E43808 E].
 destruct E as [E43804 E].
 destruct E as [E43827 E].
 destruct E as [E43825 E].
 destruct E as [E43824 E].
 destruct E as [E43823 E].
 destruct E as [E43807 E].
 destruct E as [E43806 E].
 destruct E as [E43805 E].
 destruct E as [E43799 E].
 destruct E as [E43803 E].
 destruct E as [E43802 E].
 destruct E as [E43801 E].
 destruct E as [E43800 E].
 destruct E as [E43793 E].
 destruct E as [E43797 E].
 destruct E as [E43796 E].
 destruct E as [E43795 E].
 destruct E as [E43794 E].
 destruct E as [E43788 E].
 destruct E as [E43791 E].
 destruct E as [E43790 E].
 destruct E as [E43789 E].
 destruct E as [E43782 E].
 destruct E as [E43786 E].
 destruct E as [E43785 E].
 destruct E as [E43784 E].
 destruct E as [E43783 E].
 destruct E as [E43776 E].
 destruct E as [E43780 E].
 destruct E as [E43779 E].
 destruct E as [E43778 E].
 destruct E as [E43777 E].
 destruct E as [E43775 E].
 destruct E as [E43774 E].
 destruct E as [E13770 E].
 destruct E as [E12590 E].
 destruct E as [E10556 E].
 destruct E as [E10022 E].
 destruct E as [E13499 E].
 destruct E as [E13498 E].
 destruct E as [E12083 E].
 destruct E as [E10394 E].
 destruct E as [E12082 E].
 have H76929 : CSRZero.CSRZero.z te s (76929%num) 32 := CSRZero.CSRZero.extract32 choices phase [::] te s (76929%num) (76608%num) E76929 H76608.
 have H76358 : CSRZero.CSRZero.z te s (76358%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (76358%num) (76929%num) 32 32 E76358 T76358 H76929.
 have H8852 : CSRZero.CSRZero.z te s (8852%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (8852%num) (76358%num) 32 32 E8852 T8852 H76358.
 have H8169 : CSRZero.CSRZero.z te s (8169%num) 32 := CSRZero.CSRZero.alias choices phase [::] te s (8169%num) (8852%num) 32 E8169 H8852.
 have H8170 : CSRZero.CSRZero.z te s (8170%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (8170%num) (8169%num) 32 32 E8170 T8170 H8169.
 have H9535 : CSRZero.CSRZero.z te s (9535%num) 32 := CSRZero.CSRZero.alias choices phase [::] te s (9535%num) (8170%num) 32 E9535 H8170.
 have H9536 : CSRZero.CSRZero.z te s (9536%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (9536%num) (9535%num) 32 32 E9536 T9536 H9535.
 have H9904 : CSRZero.CSRZero.z te s (9904%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (9904%num) (9536%num) 32 32 E9904 T9904 H9536.
 have H11534 : CSRZero.CSRZero.z te s (11534%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (11534%num) (11533%num) 32 32 E11534 T11534 H11533.
 have H21532 : CSRZero.CSRZero.z te s (21532%num) 32 := CSRZero.CSRZero.alias choices phase [::] te s (21532%num) (11534%num) 32 E21532 H11534.
 have H43822 := CSRZero.CSRZero.complement choices phase [::] te s (43822%num) E43822.
 have H43821 : CSRZero.CSRZero.z te s (43821%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43821%num) (21532%num) (43822%num) 32 E43821 H21532 (proj1 H43822) (proj2 H43822) (or_introl Logic.eq_refl).
 have H43820 : CSRZero.CSRZero.z te s (43820%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43820%num) (30765%num) E43820 T30765.
 have H43781 : CSRZero.CSRZero.z te s (43781%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43781%num) (43821%num) (43820%num) E43781 H43821 H43820.
 have H43819 := CSRZero.CSRZero.complement choices phase [::] te s (43819%num) E43819.
 have H43818 : CSRZero.CSRZero.z te s (43818%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43818%num) (21532%num) (43819%num) 32 E43818 H21532 (proj1 H43819) (proj2 H43819) (or_introl Logic.eq_refl).
 have H43817 : CSRZero.CSRZero.z te s (43817%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43817%num) (30761%num) E43817 T30761.
 have H43787 : CSRZero.CSRZero.z te s (43787%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43787%num) (43818%num) (43817%num) E43787 H43818 H43817.
 have H43816 := CSRZero.CSRZero.complement choices phase [::] te s (43816%num) E43816.
 have H43815 : CSRZero.CSRZero.z te s (43815%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43815%num) (21532%num) (43816%num) 32 E43815 H21532 (proj1 H43816) (proj2 H43816) (or_introl Logic.eq_refl).
 have H43814 : CSRZero.CSRZero.z te s (43814%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43814%num) (30757%num) E43814 T30757.
 have H43792 : CSRZero.CSRZero.z te s (43792%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43792%num) (43815%num) (43814%num) E43792 H43815 H43814.
 have H43813 := CSRZero.CSRZero.complement choices phase [::] te s (43813%num) E43813.
 have H43812 : CSRZero.CSRZero.z te s (43812%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43812%num) (21532%num) (43813%num) 32 E43812 H21532 (proj1 H43813) (proj2 H43813) (or_introl Logic.eq_refl).
 have H43811 : CSRZero.CSRZero.z te s (43811%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43811%num) (30753%num) E43811 T30753.
 have H43798 : CSRZero.CSRZero.z te s (43798%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43798%num) (43812%num) (43811%num) E43798 H43812 H43811.
 have H43810 := CSRZero.CSRZero.complement choices phase [::] te s (43810%num) E43810.
 have H43809 : CSRZero.CSRZero.z te s (43809%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43809%num) (21532%num) (43810%num) 32 E43809 H21532 (proj1 H43810) (proj2 H43810) (or_introl Logic.eq_refl).
 have H43808 : CSRZero.CSRZero.z te s (43808%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43808%num) (30749%num) E43808 T30749.
 have H43804 : CSRZero.CSRZero.z te s (43804%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43804%num) (43809%num) (43808%num) E43804 H43809 H43808.
 have H43827 := CSRZero.CSRZero.complement choices phase [::] te s (43827%num) E43827.
 have H43825 : CSRZero.CSRZero.z te s (43825%num) 64 := CSRZero.CSRZero.keep choices phase [::] te s (43825%num) (21532%num) (43827%num) 32 E43825 H21532 (proj1 H43827) (proj2 H43827) (or_introl Logic.eq_refl).
 have H43824 : CSRZero.CSRZero.z te s (43824%num) 64 := CSRZero.CSRZero.mask choices phase [::] te s (43824%num) (43826%num) E43824 T43826.
 have H43823 : CSRZero.CSRZero.z te s (43823%num) 64 := CSRZero.CSRZero.merge choices phase [::] te s (43823%num) (43825%num) (43824%num) E43823 H43825 H43824.
 have H43807 : CSRZero.CSRZero.z te s (43807%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43807%num) (43773%num) (43823%num) (21532%num) 64 32 E43807 H43823 H21532.
 have H43806 : CSRZero.CSRZero.z te s (43806%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43806%num) (30706%num) (43807%num) (21532%num) 64 32 E43806 H43807 H21532.
 have H43805 : CSRZero.CSRZero.z te s (43805%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43805%num) (30666%num) (43806%num) (21532%num) 64 32 E43805 H43806 H21532.
 have H43799 : CSRZero.CSRZero.z te s (43799%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43799%num) (30588%num) (43805%num) (21532%num) 64 32 E43799 H43805 H21532.
 have H43803 : CSRZero.CSRZero.z te s (43803%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43803%num) (29348%num) (43804%num) (43799%num) 64 64 E43803 H43804 H43799.
 have H43802 : CSRZero.CSRZero.z te s (43802%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43802%num) (28545%num) (43803%num) (43799%num) 64 64 E43802 H43803 H43799.
 have H43801 : CSRZero.CSRZero.z te s (43801%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43801%num) (28538%num) (43802%num) (43799%num) 64 64 E43801 H43802 H43799.
 have H43800 : CSRZero.CSRZero.z te s (43800%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43800%num) (28500%num) (43801%num) (43799%num) 64 64 E43800 H43801 H43799.
 have H43793 : CSRZero.CSRZero.z te s (43793%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43793%num) (28418%num) (43800%num) (43799%num) 64 64 E43793 H43800 H43799.
 have H43797 : CSRZero.CSRZero.z te s (43797%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43797%num) (27178%num) (43798%num) (43793%num) 64 64 E43797 H43798 H43793.
 have H43796 : CSRZero.CSRZero.z te s (43796%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43796%num) (26375%num) (43797%num) (43793%num) 64 64 E43796 H43797 H43793.
 have H43795 : CSRZero.CSRZero.z te s (43795%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43795%num) (26368%num) (43796%num) (43793%num) 64 64 E43795 H43796 H43793.
 have H43794 : CSRZero.CSRZero.z te s (43794%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43794%num) (26329%num) (43795%num) (43793%num) 64 64 E43794 H43795 H43793.
 have H43788 : CSRZero.CSRZero.z te s (43788%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43788%num) (26247%num) (43794%num) (43793%num) 64 64 E43788 H43794 H43793.
 have H43791 : CSRZero.CSRZero.z te s (43791%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43791%num) (24973%num) (43792%num) (43788%num) 64 64 E43791 H43792 H43788.
 have H43790 : CSRZero.CSRZero.z te s (43790%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43790%num) (24168%num) (43791%num) (43788%num) 64 64 E43790 H43791 H43788.
 have H43789 : CSRZero.CSRZero.z te s (43789%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43789%num) (24129%num) (43790%num) (43788%num) 64 64 E43789 H43790 H43788.
 have H43782 : CSRZero.CSRZero.z te s (43782%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43782%num) (24051%num) (43789%num) (43788%num) 64 64 E43782 H43789 H43788.
 have H43786 : CSRZero.CSRZero.z te s (43786%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43786%num) (22811%num) (43787%num) (43782%num) 64 64 E43786 H43787 H43782.
 have H43785 : CSRZero.CSRZero.z te s (43785%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43785%num) (22008%num) (43786%num) (43782%num) 64 64 E43785 H43786 H43782.
 have H43784 : CSRZero.CSRZero.z te s (43784%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43784%num) (22003%num) (43785%num) (43782%num) 64 64 E43784 H43785 H43782.
 have H43783 : CSRZero.CSRZero.z te s (43783%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43783%num) (21965%num) (43784%num) (43782%num) 64 64 E43783 H43784 H43782.
 have H43776 : CSRZero.CSRZero.z te s (43776%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43776%num) (21887%num) (43783%num) (43782%num) 64 64 E43776 H43783 H43782.
 have H43780 : CSRZero.CSRZero.z te s (43780%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43780%num) (20479%num) (43781%num) (43776%num) 64 64 E43780 H43781 H43776.
 have H43779 : CSRZero.CSRZero.z te s (43779%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43779%num) (19676%num) (43780%num) (43776%num) 64 64 E43779 H43780 H43776.
 have H43778 : CSRZero.CSRZero.z te s (43778%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43778%num) (19670%num) (43779%num) (43776%num) 64 64 E43778 H43779 H43776.
 have H43777 : CSRZero.CSRZero.z te s (43777%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43777%num) (19631%num) (43778%num) (43776%num) 64 64 E43777 H43778 H43776.
 have H43775 : CSRZero.CSRZero.z te s (43775%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43775%num) (19553%num) (43777%num) (43776%num) 64 64 E43775 H43777 H43776.
 have H43774 : CSRZero.CSRZero.z te s (43774%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (43774%num) (11610%num) (43775%num) (21532%num) 64 32 E43774 H43775 H21532.
 have H13770 : CSRZero.CSRZero.z te s (13770%num) 32 := CSRZero.CSRZero.extract32 choices phase [::] te s (13770%num) (43774%num) E13770 H43774.
 have H12590 : CSRZero.CSRZero.z te s (12590%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (12590%num) (13770%num) 32 32 E12590 T12590 H13770.
 have H10556 : CSRZero.CSRZero.z te s (10556%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (10556%num) (12590%num) 32 32 E10556 T10556 H12590.
 have H10022 := CSRZero.CSRZero.compare choices phase [::] te s (10022%num) (9904%num) (10556%num) 32 E10022 H9904 H10556 (or_introl Logic.eq_refl).
 have H13499 : CSRZero.CSRZero.z te s (13499%num) 32.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13499%num) (@Econst VarOrder.T (Fuint 32) (zeros 32)) E13499 Logic.eq_refl). }
 have H13498 : CSRZero.CSRZero.z te s (13498%num) 32 := CSRZero.CSRZero.alias choices phase [::] te s (13498%num) (13499%num) 32 E13498 H13499.
 have H12083 : CSRZero.CSRZero.z te s (12083%num) 32 := CSRZero.CSRZero.alias choices phase [::] te s (12083%num) (13498%num) 32 E12083 H13498.
 have H10394 : CSRZero.CSRZero.z te s (10394%num) 32 := CSRZero.CSRZero.connect choices phase [::] te s (10394%num) (9904%num) 32 32 E10394 T10394 H9904.
 have H12082 : CSRZero.CSRZero.z te s (12082%num) 32 := CSRZero.CSRZero.mux choices phase [::] te s (12082%num) (10430%num) (10394%num) (12590%num) 32 32 E12082 H10394 H12590.
 exact (conj H10022 (conj H12083 H12082)).
Qed.
Print Assumptions mvendorid_predicate_and_feedback.

End CSRIdCones.
