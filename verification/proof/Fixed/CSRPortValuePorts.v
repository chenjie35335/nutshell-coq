From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortValueCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
Module CSRPortValuePorts.
Import CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortValueWriteCones.
Lemma value_ref identifier store te : LoCircuit.LoCircuit.value (@Eref VarOrder.T identifier) store te = Store.acc identifier store.
Proof. reflexivity. Qed.
Definition misa_reset := [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true].
Definition status_reset := [::false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition stval_port (s:Store.t) : option bits := (choose s (77895%num) (choose s (77999%num) (choose s (78022%num) (Some (zeros 64)) (choose s (78833%num) (choose s (78850%num) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None) (Some (Store.acc (78849%num) s))) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None))) (choose s (78833%num) (choose s (78850%num) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None) (Some (Store.acc (78849%num) s))) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None))) (choose s (78833%num) (choose s (78850%num) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None) (Some (Store.acc (78849%num) s))) (choose s (79125%num) (Some (Store.acc (79124%num) s)) None))).
Definition pick_31083 (s:Store.t) : option bits := choose s (31085%num) (Some (Store.acc (13840%num) s)) (Some (zeros 64)).
Definition pick_31081 (s:Store.t) : option bits := choose s (31084%num) (Some (Store.acc (13837%num) s)) (pick_31083 s).
Definition pick_31078 (s:Store.t) : option bits := choose s (31082%num) (Some (zeros 64)) (pick_31081 s).
Definition pick_31075 (s:Store.t) : option bits := choose s (31080%num) (Some (zext 32 (Store.acc (31079%num) s))) (pick_31078 s).
Definition pick_31072 (s:Store.t) : option bits := choose s (31077%num) (Some (zext 32 (Store.acc (31076%num) s))) (pick_31075 s).
Definition pick_30987 (s:Store.t) : option bits := choose s (31074%num) (Some (zext 32 (Store.acc (31073%num) s))) (pick_31072 s).
Definition pick_31057 (s:Store.t) : option bits := choose s (31059%num) (Some (Store.acc (13840%num) s)) (Some (zeros 64)).
Definition pick_31055 (s:Store.t) : option bits := choose s (31058%num) (Some (Store.acc (13837%num) s)) (pick_31057 s).
Definition pick_31052 (s:Store.t) : option bits := choose s (31056%num) (Some (zeros 64)) (pick_31055 s).
Definition pick_31049 (s:Store.t) : option bits := choose s (31054%num) (Some (zext 32 (Store.acc (31053%num) s))) (pick_31052 s).
Definition pick_31046 (s:Store.t) : option bits := choose s (31051%num) (Some (zext 32 (Store.acc (31050%num) s))) (pick_31049 s).
Definition pick_30988 (s:Store.t) : option bits := choose s (31048%num) (Some (zext 32 (Store.acc (31047%num) s))) (pick_31046 s).
Definition pick_31020 (s:Store.t) : option bits := choose s (30980%num) (Some (Store.acc (31100%num) s)) None.
Definition pick_31019 (s:Store.t) : option bits := choose s (30706%num) (pick_31020 s) None.
Definition pick_31018 (s:Store.t) : option bits := choose s (30666%num) (pick_31019 s) None.
Definition pick_31012 (s:Store.t) : option bits := choose s (30588%num) (pick_31018 s) None.
Definition pick_31016 (s:Store.t) : option bits := choose s (28571%num) (Some (Store.acc (31017%num) s)) (pick_31012 s).
Definition pick_31015 (s:Store.t) : option bits := choose s (28545%num) (pick_31016 s) (pick_31012 s).
Definition pick_31014 (s:Store.t) : option bits := choose s (28538%num) (pick_31015 s) (pick_31012 s).
Definition pick_31013 (s:Store.t) : option bits := choose s (28500%num) (pick_31014 s) (pick_31012 s).
Definition pick_31006 (s:Store.t) : option bits := choose s (28418%num) (pick_31013 s) (pick_31012 s).
Definition pick_31010 (s:Store.t) : option bits := choose s (26401%num) (Some (Store.acc (31011%num) s)) (pick_31006 s).
Definition pick_31009 (s:Store.t) : option bits := choose s (26375%num) (pick_31010 s) (pick_31006 s).
Definition pick_31008 (s:Store.t) : option bits := choose s (26368%num) (pick_31009 s) (pick_31006 s).
Definition pick_31007 (s:Store.t) : option bits := choose s (26329%num) (pick_31008 s) (pick_31006 s).
Definition pick_31001 (s:Store.t) : option bits := choose s (26247%num) (pick_31007 s) (pick_31006 s).
Definition pick_31004 (s:Store.t) : option bits := choose s (24196%num) (Some (Store.acc (31005%num) s)) (pick_31001 s).
Definition pick_31003 (s:Store.t) : option bits := choose s (24168%num) (pick_31004 s) (pick_31001 s).
Definition pick_31002 (s:Store.t) : option bits := choose s (24129%num) (pick_31003 s) (pick_31001 s).
Definition pick_30995 (s:Store.t) : option bits := choose s (24051%num) (pick_31002 s) (pick_31001 s).
Definition pick_30999 (s:Store.t) : option bits := choose s (22034%num) (Some (Store.acc (31000%num) s)) (pick_30995 s).
Definition pick_30998 (s:Store.t) : option bits := choose s (22008%num) (pick_30999 s) (pick_30995 s).
Definition pick_30997 (s:Store.t) : option bits := choose s (22003%num) (pick_30998 s) (pick_30995 s).
Definition pick_30996 (s:Store.t) : option bits := choose s (21965%num) (pick_30997 s) (pick_30995 s).
Definition pick_30989 (s:Store.t) : option bits := choose s (21887%num) (pick_30996 s) (pick_30995 s).
Definition pick_30993 (s:Store.t) : option bits := choose s (19702%num) (Some (Store.acc (30994%num) s)) (pick_30989 s).
Definition pick_30992 (s:Store.t) : option bits := choose s (19676%num) (pick_30993 s) (pick_30989 s).
Definition pick_30991 (s:Store.t) : option bits := choose s (19670%num) (pick_30992 s) (pick_30989 s).
Definition pick_30990 (s:Store.t) : option bits := choose s (19631%num) (pick_30991 s) (pick_30989 s).
Definition pick_30983 (s:Store.t) : option bits := choose s (19553%num) (pick_30990 s) (pick_30989 s).
Definition pick_30986 (s:Store.t) : option bits := choose s (19455%num) (pick_30988 s) (pick_30983 s).
Definition pick_30985 (s:Store.t) : option bits := choose s (19449%num) (pick_30987 s) (pick_30986 s).
Definition pick_30984 (s:Store.t) : option bits := choose s (19320%num) (pick_30985 s) (pick_30983 s).
Definition pick_30982 (s:Store.t) : option bits := choose s (19315%num) (pick_30984 s) (pick_30983 s).
Definition pick_30981 (s:Store.t) : option bits := choose s (11610%num) (pick_30982 s) None.
Definition stval_write (s : Store.t) : option bits := (pick_30981 s).
Lemma stval_paths choices phase te s prior recent :
 equations choices phase te s stval_slice -> widths te stval_widths ->
 TE.vtyp (76569%num) te = Fuint 64 -> TE.vtyp (76570%num) te = Fuint 64 ->
 TE.vtyp (11071%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76569%num) (76570%num) (11071%num) stval_port ->
 compatible prior (76569%num) stval_port (stval_write s) ->
 (cold recent = false -> (Store.acc (9984%num) s) = [::true]) /\
 wire te s (11621%num) (zeros 64) /\
 wire te s (11620%num) (resolve (stval_write s) (Store.acc (11071%num) s)) /\
 wire te s (76666%num) (resolve (stval_port s) (Store.acc (76569%num) s)).
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76557 : wire te s (76569%num) (Store.acc (76569%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76558 : wire te s (76570%num) (Store.acc (76570%num) s) := conj Td D.
 have H11071 : wire te s (11071%num) (Store.acc (11071%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76570%num) s) = norm (resolve (stval_write s) (Store.acc (11071%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9673 T].
 destruct T as [T9074 T].
 destruct T as [T7708 T].
 destruct T as [T8621 T].
 destruct T as [T76115 T].
 destruct T as [T10502 T].
 destruct T as [T12157 T].
 destruct T as [T31073 T].
 destruct T as [T31076 T].
 destruct T as [T31079 T].
 destruct T as [T13837 T].
 destruct T as [T13840 T].
 destruct T as [T31047 T].
 destruct T as [T31050 T].
 destruct T as [T31053 T].
 destruct T as [T30994 T].
 destruct T as [T31000 T].
 destruct T as [T31005 T].
 destruct T as [T31011 T].
 destruct T as [T31017 T].
 destruct T as [T31100 T].
 destruct T as [T11072 T].
 destruct T as [T10163 T].
 destruct T as [T79112 T].
 destruct T as [T78837 T].
 destruct E as [E76686 E].
 destruct E as [E76115 E].
 destruct E as [E8621 E].
 destruct E as [E7707 E].
 destruct E as [E7708 E].
 destruct E as [E9073 E].
 destruct E as [E9074 E].
 destruct E as [E9673 E].
 destruct E as [E31073 E].
 destruct E as [E31076 E].
 destruct E as [E31079 E].
 destruct E as [E13837 E].
 destruct E as [E13840 E].
 destruct E as [E31083 E].
 destruct E as [E31081 E].
 destruct E as [E31078 E].
 destruct E as [E31075 E].
 destruct E as [E31072 E].
 destruct E as [E30987 E].
 destruct E as [E31047 E].
 destruct E as [E31050 E].
 destruct E as [E31053 E].
 destruct E as [E31057 E].
 destruct E as [E31055 E].
 destruct E as [E31052 E].
 destruct E as [E31049 E].
 destruct E as [E31046 E].
 destruct E as [E30988 E].
 destruct E as [E30994 E].
 destruct E as [E31000 E].
 destruct E as [E31005 E].
 destruct E as [E31011 E].
 destruct E as [E31017 E].
 destruct E as [E31100 E].
 destruct E as [E11072 E].
 destruct E as [E21035 E].
 destruct E as [E31020 E].
 destruct E as [E31019 E].
 destruct E as [E31018 E].
 destruct E as [E31012 E].
 destruct E as [E31016 E].
 destruct E as [E31015 E].
 destruct E as [E31014 E].
 destruct E as [E31013 E].
 destruct E as [E31006 E].
 destruct E as [E31010 E].
 destruct E as [E31009 E].
 destruct E as [E31008 E].
 destruct E as [E31007 E].
 destruct E as [E31001 E].
 destruct E as [E31004 E].
 destruct E as [E31003 E].
 destruct E as [E31002 E].
 destruct E as [E30995 E].
 destruct E as [E30999 E].
 destruct E as [E30998 E].
 destruct E as [E30997 E].
 destruct E as [E30996 E].
 destruct E as [E30989 E].
 destruct E as [E30993 E].
 destruct E as [E30992 E].
 destruct E as [E30991 E].
 destruct E as [E30990 E].
 destruct E as [E30983 E].
 destruct E as [E30986 E].
 destruct E as [E30985 E].
 destruct E as [E30984 E].
 destruct E as [E30982 E].
 destruct E as [E30981 E].
 destruct E as [E13539 E].
 destruct E as [E12157 E].
 destruct E as [E10502 E].
 destruct E as [E9984 E].
 destruct E as [E13036 E].
 destruct E as [E13035 E].
 destruct E as [E11621 E].
 destruct E as [E10163 E].
 destruct E as [E11620 E].
 destruct E as [E79112 E].
 destruct E as [E78819 E].
 destruct E as [E78837 E].
 destruct E as [E78820 E].
 destruct E as [E77890 E].
 destruct E as [E77999 E].
 destruct E as [E77891 E].
 destruct E as [E76654 E].
 have H76686 := alias choices phase te s (76698%num) (76570%num) _ E76686 H76558.
 have H76115 := connect choices phase te s (76127%num) (76698%num) _ E76115 T76115 H76686.
 have H8621 := connect choices phase te s (8621%num) (76127%num) _ E8621 T8621 H76115.
 have H7707 := alias choices phase te s (7707%num) (8621%num) _ E7707 H8621.
 have H7708 := connect choices phase te s (7708%num) (7707%num) _ E7708 T7708 H7707.
 have H9073 := alias choices phase te s (9073%num) (7708%num) _ E9073 H7708.
 have H9074 := connect choices phase te s (9074%num) (9073%num) _ E9074 T9074 H9073.
 have H9673 := connect choices phase te s (9673%num) (9074%num) _ E9673 T9673 H9074.
 have H13837 := leaf choices phase te s (13837%num) (@Eref VarOrder.T (41158%num)) E13837 T13837.
 have H13840 := leaf choices phase te s (13840%num) (@Eref VarOrder.T (41155%num)) E13840 T13840.
 have H31083 : wire te s (31083%num) (resolve (pick_31083 s) (Store.acc (11071%num) s)).
 { unfold pick_31083. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_right choices phase te s (31083%num) (31085%num) (13840%num) _ E31083 H13840). }
 change (wire te s (31083%num) (resolve (pick_31083 s) (Store.acc (11071%num) s))) in H31083.
 have H31081 := branch choices phase te s (31081%num) (31084%num) (13837%num) (31083%num) (Some (Store.acc (13837%num) s)) (pick_31083 s) (Store.acc (11071%num) s) E31081 H13837 H31083.
 change (wire te s (31081%num) (resolve (pick_31081 s) (Store.acc (11071%num) s))) in H31081.
 have H31078 : wire te s (31078%num) (resolve (pick_31078 s) (Store.acc (11071%num) s)).
 { unfold pick_31078. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (31078%num) (31082%num) (31081%num) _ E31078 H31081). }
 change (wire te s (31078%num) (resolve (pick_31078 s) (Store.acc (11071%num) s))) in H31078.
 have H31075 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (31075%num) (31080%num) (31079%num) (31078%num) (pick_31078 s) (Store.acc (11071%num) s) E31075 T31079 H31078.
 change (wire te s (31075%num) (resolve (pick_31075 s) (Store.acc (11071%num) s))) in H31075.
 have H31072 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (31072%num) (31077%num) (31076%num) (31075%num) (pick_31075 s) (Store.acc (11071%num) s) E31072 T31076 H31075.
 change (wire te s (31072%num) (resolve (pick_31072 s) (Store.acc (11071%num) s))) in H31072.
 have H30987 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (30987%num) (31074%num) (31073%num) (31072%num) (pick_31072 s) (Store.acc (11071%num) s) E30987 T31073 H31072.
 change (wire te s (30987%num) (resolve (pick_30987 s) (Store.acc (11071%num) s))) in H30987.
 have H31057 : wire te s (31057%num) (resolve (pick_31057 s) (Store.acc (11071%num) s)).
 { unfold pick_31057. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_right choices phase te s (31057%num) (31059%num) (13840%num) _ E31057 H13840). }
 change (wire te s (31057%num) (resolve (pick_31057 s) (Store.acc (11071%num) s))) in H31057.
 have H31055 := branch choices phase te s (31055%num) (31058%num) (13837%num) (31057%num) (Some (Store.acc (13837%num) s)) (pick_31057 s) (Store.acc (11071%num) s) E31055 H13837 H31057.
 change (wire te s (31055%num) (resolve (pick_31055 s) (Store.acc (11071%num) s))) in H31055.
 have H31052 : wire te s (31052%num) (resolve (pick_31052 s) (Store.acc (11071%num) s)).
 { unfold pick_31052. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (31052%num) (31056%num) (31055%num) _ E31052 H31055). }
 change (wire te s (31052%num) (resolve (pick_31052 s) (Store.acc (11071%num) s))) in H31052.
 have H31049 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (31049%num) (31054%num) (31053%num) (31052%num) (pick_31052 s) (Store.acc (11071%num) s) E31049 T31053 H31052.
 change (wire te s (31049%num) (resolve (pick_31049 s) (Store.acc (11071%num) s))) in H31049.
 have H31046 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (31046%num) (31051%num) (31050%num) (31049%num) (pick_31049 s) (Store.acc (11071%num) s) E31046 T31050 H31049.
 change (wire te s (31046%num) (resolve (pick_31046 s) (Store.acc (11071%num) s))) in H31046.
 have H30988 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (30988%num) (31048%num) (31047%num) (31046%num) (pick_31046 s) (Store.acc (11071%num) s) E30988 T31047 H31046.
 change (wire te s (30988%num) (resolve (pick_30988 s) (Store.acc (11071%num) s))) in H30988.
 have H30994 := leaf choices phase te s (30994%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31042%num)) (@Eref VarOrder.T (31041%num))) E30994 T30994.
 have H31000 := leaf choices phase te s (31000%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31037%num)) (@Eref VarOrder.T (31036%num))) E31000 T31000.
 have H31005 := leaf choices phase te s (31005%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31032%num)) (@Eref VarOrder.T (31031%num))) E31005 T31005.
 have H31011 := leaf choices phase te s (31011%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31027%num)) (@Eref VarOrder.T (31026%num))) E31011 T31011.
 have H31017 := leaf choices phase te s (31017%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31022%num)) (@Eref VarOrder.T (31021%num))) E31017 T31017.
 have H31100 := leaf choices phase te s (31100%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31102%num)) (@Eref VarOrder.T (31101%num))) E31100 T31100.
 have H11072 := connect choices phase te s (11072%num) (11071%num) _ E11072 T11072 H11071.
 have H21035 := alias choices phase te s (21035%num) (11072%num) _ E21035 H11072.
 have H31020 := branch choices phase te s (31020%num) (30980%num) (31100%num) (21035%num) (Some (Store.acc (31100%num) s)) None (Store.acc (11071%num) s) E31020 H31100 H21035.
 change (wire te s (31020%num) (resolve (pick_31020 s) (Store.acc (11071%num) s))) in H31020.
 have H31019 := branch choices phase te s (31019%num) (30706%num) (31020%num) (21035%num) (pick_31020 s) None (Store.acc (11071%num) s) E31019 H31020 H21035.
 change (wire te s (31019%num) (resolve (pick_31019 s) (Store.acc (11071%num) s))) in H31019.
 have H31018 := branch choices phase te s (31018%num) (30666%num) (31019%num) (21035%num) (pick_31019 s) None (Store.acc (11071%num) s) E31018 H31019 H21035.
 change (wire te s (31018%num) (resolve (pick_31018 s) (Store.acc (11071%num) s))) in H31018.
 have H31012 := branch choices phase te s (31012%num) (30588%num) (31018%num) (21035%num) (pick_31018 s) None (Store.acc (11071%num) s) E31012 H31018 H21035.
 change (wire te s (31012%num) (resolve (pick_31012 s) (Store.acc (11071%num) s))) in H31012.
 have H31016 := branch choices phase te s (31016%num) (28571%num) (31017%num) (31012%num) (Some (Store.acc (31017%num) s)) (pick_31012 s) (Store.acc (11071%num) s) E31016 H31017 H31012.
 change (wire te s (31016%num) (resolve (pick_31016 s) (Store.acc (11071%num) s))) in H31016.
 have H31015 := branch choices phase te s (31015%num) (28545%num) (31016%num) (31012%num) (pick_31016 s) (pick_31012 s) (Store.acc (11071%num) s) E31015 H31016 H31012.
 change (wire te s (31015%num) (resolve (pick_31015 s) (Store.acc (11071%num) s))) in H31015.
 have H31014 := branch choices phase te s (31014%num) (28538%num) (31015%num) (31012%num) (pick_31015 s) (pick_31012 s) (Store.acc (11071%num) s) E31014 H31015 H31012.
 change (wire te s (31014%num) (resolve (pick_31014 s) (Store.acc (11071%num) s))) in H31014.
 have H31013 := branch choices phase te s (31013%num) (28500%num) (31014%num) (31012%num) (pick_31014 s) (pick_31012 s) (Store.acc (11071%num) s) E31013 H31014 H31012.
 change (wire te s (31013%num) (resolve (pick_31013 s) (Store.acc (11071%num) s))) in H31013.
 have H31006 := branch choices phase te s (31006%num) (28418%num) (31013%num) (31012%num) (pick_31013 s) (pick_31012 s) (Store.acc (11071%num) s) E31006 H31013 H31012.
 change (wire te s (31006%num) (resolve (pick_31006 s) (Store.acc (11071%num) s))) in H31006.
 have H31010 := branch choices phase te s (31010%num) (26401%num) (31011%num) (31006%num) (Some (Store.acc (31011%num) s)) (pick_31006 s) (Store.acc (11071%num) s) E31010 H31011 H31006.
 change (wire te s (31010%num) (resolve (pick_31010 s) (Store.acc (11071%num) s))) in H31010.
 have H31009 := branch choices phase te s (31009%num) (26375%num) (31010%num) (31006%num) (pick_31010 s) (pick_31006 s) (Store.acc (11071%num) s) E31009 H31010 H31006.
 change (wire te s (31009%num) (resolve (pick_31009 s) (Store.acc (11071%num) s))) in H31009.
 have H31008 := branch choices phase te s (31008%num) (26368%num) (31009%num) (31006%num) (pick_31009 s) (pick_31006 s) (Store.acc (11071%num) s) E31008 H31009 H31006.
 change (wire te s (31008%num) (resolve (pick_31008 s) (Store.acc (11071%num) s))) in H31008.
 have H31007 := branch choices phase te s (31007%num) (26329%num) (31008%num) (31006%num) (pick_31008 s) (pick_31006 s) (Store.acc (11071%num) s) E31007 H31008 H31006.
 change (wire te s (31007%num) (resolve (pick_31007 s) (Store.acc (11071%num) s))) in H31007.
 have H31001 := branch choices phase te s (31001%num) (26247%num) (31007%num) (31006%num) (pick_31007 s) (pick_31006 s) (Store.acc (11071%num) s) E31001 H31007 H31006.
 change (wire te s (31001%num) (resolve (pick_31001 s) (Store.acc (11071%num) s))) in H31001.
 have H31004 := branch choices phase te s (31004%num) (24196%num) (31005%num) (31001%num) (Some (Store.acc (31005%num) s)) (pick_31001 s) (Store.acc (11071%num) s) E31004 H31005 H31001.
 change (wire te s (31004%num) (resolve (pick_31004 s) (Store.acc (11071%num) s))) in H31004.
 have H31003 := branch choices phase te s (31003%num) (24168%num) (31004%num) (31001%num) (pick_31004 s) (pick_31001 s) (Store.acc (11071%num) s) E31003 H31004 H31001.
 change (wire te s (31003%num) (resolve (pick_31003 s) (Store.acc (11071%num) s))) in H31003.
 have H31002 := branch choices phase te s (31002%num) (24129%num) (31003%num) (31001%num) (pick_31003 s) (pick_31001 s) (Store.acc (11071%num) s) E31002 H31003 H31001.
 change (wire te s (31002%num) (resolve (pick_31002 s) (Store.acc (11071%num) s))) in H31002.
 have H30995 := branch choices phase te s (30995%num) (24051%num) (31002%num) (31001%num) (pick_31002 s) (pick_31001 s) (Store.acc (11071%num) s) E30995 H31002 H31001.
 change (wire te s (30995%num) (resolve (pick_30995 s) (Store.acc (11071%num) s))) in H30995.
 have H30999 := branch choices phase te s (30999%num) (22034%num) (31000%num) (30995%num) (Some (Store.acc (31000%num) s)) (pick_30995 s) (Store.acc (11071%num) s) E30999 H31000 H30995.
 change (wire te s (30999%num) (resolve (pick_30999 s) (Store.acc (11071%num) s))) in H30999.
 have H30998 := branch choices phase te s (30998%num) (22008%num) (30999%num) (30995%num) (pick_30999 s) (pick_30995 s) (Store.acc (11071%num) s) E30998 H30999 H30995.
 change (wire te s (30998%num) (resolve (pick_30998 s) (Store.acc (11071%num) s))) in H30998.
 have H30997 := branch choices phase te s (30997%num) (22003%num) (30998%num) (30995%num) (pick_30998 s) (pick_30995 s) (Store.acc (11071%num) s) E30997 H30998 H30995.
 change (wire te s (30997%num) (resolve (pick_30997 s) (Store.acc (11071%num) s))) in H30997.
 have H30996 := branch choices phase te s (30996%num) (21965%num) (30997%num) (30995%num) (pick_30997 s) (pick_30995 s) (Store.acc (11071%num) s) E30996 H30997 H30995.
 change (wire te s (30996%num) (resolve (pick_30996 s) (Store.acc (11071%num) s))) in H30996.
 have H30989 := branch choices phase te s (30989%num) (21887%num) (30996%num) (30995%num) (pick_30996 s) (pick_30995 s) (Store.acc (11071%num) s) E30989 H30996 H30995.
 change (wire te s (30989%num) (resolve (pick_30989 s) (Store.acc (11071%num) s))) in H30989.
 have H30993 := branch choices phase te s (30993%num) (19702%num) (30994%num) (30989%num) (Some (Store.acc (30994%num) s)) (pick_30989 s) (Store.acc (11071%num) s) E30993 H30994 H30989.
 change (wire te s (30993%num) (resolve (pick_30993 s) (Store.acc (11071%num) s))) in H30993.
 have H30992 := branch choices phase te s (30992%num) (19676%num) (30993%num) (30989%num) (pick_30993 s) (pick_30989 s) (Store.acc (11071%num) s) E30992 H30993 H30989.
 change (wire te s (30992%num) (resolve (pick_30992 s) (Store.acc (11071%num) s))) in H30992.
 have H30991 := branch choices phase te s (30991%num) (19670%num) (30992%num) (30989%num) (pick_30992 s) (pick_30989 s) (Store.acc (11071%num) s) E30991 H30992 H30989.
 change (wire te s (30991%num) (resolve (pick_30991 s) (Store.acc (11071%num) s))) in H30991.
 have H30990 := branch choices phase te s (30990%num) (19631%num) (30991%num) (30989%num) (pick_30991 s) (pick_30989 s) (Store.acc (11071%num) s) E30990 H30991 H30989.
 change (wire te s (30990%num) (resolve (pick_30990 s) (Store.acc (11071%num) s))) in H30990.
 have H30983 := branch choices phase te s (30983%num) (19553%num) (30990%num) (30989%num) (pick_30990 s) (pick_30989 s) (Store.acc (11071%num) s) E30983 H30990 H30989.
 change (wire te s (30983%num) (resolve (pick_30983 s) (Store.acc (11071%num) s))) in H30983.
 have H30986 := branch choices phase te s (30986%num) (19455%num) (30988%num) (30983%num) (pick_30988 s) (pick_30983 s) (Store.acc (11071%num) s) E30986 H30988 H30983.
 change (wire te s (30986%num) (resolve (pick_30986 s) (Store.acc (11071%num) s))) in H30986.
 have H30985 := branch choices phase te s (30985%num) (19449%num) (30987%num) (30986%num) (pick_30987 s) (pick_30986 s) (Store.acc (11071%num) s) E30985 H30987 H30986.
 change (wire te s (30985%num) (resolve (pick_30985 s) (Store.acc (11071%num) s))) in H30985.
 have H30984 := branch choices phase te s (30984%num) (19320%num) (30985%num) (30983%num) (pick_30985 s) (pick_30983 s) (Store.acc (11071%num) s) E30984 H30985 H30983.
 change (wire te s (30984%num) (resolve (pick_30984 s) (Store.acc (11071%num) s))) in H30984.
 have H30982 := branch choices phase te s (30982%num) (19315%num) (30984%num) (30983%num) (pick_30984 s) (pick_30983 s) (Store.acc (11071%num) s) E30982 H30984 H30983.
 change (wire te s (30982%num) (resolve (pick_30982 s) (Store.acc (11071%num) s))) in H30982.
 have H30981 := branch choices phase te s (30981%num) (11610%num) (30982%num) (21035%num) (pick_30982 s) None (Store.acc (11071%num) s) E30981 H30982 H21035.
 change (wire te s (30981%num) (resolve (pick_30981 s) (Store.acc (11071%num) s))) in H30981.
 change (wire te s (30981%num) (resolve (stval_write s) (Store.acc (11071%num) s))) in H30981.
 have H13539 := alias choices phase te s (13539%num) (30981%num) _ E13539 H30981.
 have H12157 := connect choices phase te s (12157%num) (13539%num) _ E12157 T12157 H13539.
 have H10502 := connect choices phase te s (10502%num) (12157%num) _ E10502 T10502 H12157.
 have H13036 : wire te s (13036%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13036%num) _ E13036 Logic.eq_refl.
 have H13035 := alias choices phase te s (13035%num) (13036%num) _ E13035 H13036.
 have H11621 := alias choices phase te s (11621%num) (13035%num) _ E11621 H13035.
 have H10163 := connect choices phase te s (10163%num) (9673%num) _ E10163 T10163 H9673.
 have H11620 := select choices phase te s (11620%num) (10430%num) (10163%num) (12157%num) _ _ E11620 H10163 H12157.
 have H79112 := leaf choices phase te s (79124%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79127%num)) (@Eref VarOrder.T (79126%num))) E79112 T79112.
 have H78819 := select choices phase te s (78831%num) (79125%num) (79124%num) (76569%num) _ _ E78819 H79112 H76557.
 have H78837 := leaf choices phase te s (78849%num) (@Emux VarOrder.T (@Eref VarOrder.T (78345%num)) (@Eref VarOrder.T (78852%num)) (@Eref VarOrder.T (78851%num))) E78837 T78837.
 have H78820 := select choices phase te s (78832%num) (78850%num) (78831%num) (78849%num) _ _ E78820 H78819 H78837.
 have H77890 := select choices phase te s (77902%num) (78833%num) (78832%num) (78831%num) _ _ E77890 H78820 H78819.
 have H77999 := CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (78011%num) (78022%num) (77902%num) _ E77999 H77890.
 have H77891 := select choices phase te s (77903%num) (77999%num) (78011%num) (77902%num) _ _ E77891 H77999 H77890.
 have H76654 := select choices phase te s (76666%num) (77895%num) (77903%num) (77902%num) _ _ E76654 H77891 H77890.
 split.
 - move=> C. have Hd : wire te s (10502%num) (Store.acc (76570%num) s).
   { destruct H10502 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   exact (compare choices phase te s (9984%num) (9673%num) (10502%num) _ _ E9984 H9673 Hd Logic.eq_refl).
 split; first exact H11621. split.
 - destruct H11620 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 - unfold stval_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76654.
Qed.
Definition mtval_port (s:Store.t) : option bits := (choose s (77895%num) (choose s (77999%num) (choose s (78813%num) (Some (Store.acc (78812%num) s)) (choose s (78833%num) (choose s (78850%num) (Some (Store.acc (78849%num) s)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None))) (choose s (78022%num) (Some (zeros 64)) (choose s (78813%num) (Some (Store.acc (78812%num) s)) (choose s (78833%num) (choose s (78850%num) (Some (Store.acc (78849%num) s)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None))))) (choose s (78813%num) (Some (Store.acc (78812%num) s)) (choose s (78833%num) (choose s (78850%num) (Some (Store.acc (78849%num) s)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None)) (choose s (79035%num) (Some (Store.acc (79034%num) s)) None)))).
Definition pick_65192 (s:Store.t) : option bits := choose s (65265%num) None (Some (Store.acc (65266%num) s)).
Definition pick_65039 (s:Store.t) : option bits := choose s (65191%num) (pick_65192 s) None.
Definition pick_65040 (s:Store.t) : option bits := choose s (65116%num) (pick_65039 s) (Some (Store.acc (65117%num) s)).
Definition pick_65015 (s:Store.t) : option bits := choose s (65038%num) (pick_65040 s) (pick_65039 s).
Definition pick_65029 (s:Store.t) : option bits := choose s (65032%num) (pick_65015 s) (Some (Store.acc (65033%num) s)).
Definition pick_65016 (s:Store.t) : option bits := choose s (65028%num) (pick_65029 s) (pick_65015 s).
Definition pick_64989 (s:Store.t) : option bits := choose s (65014%num) (pick_65016 s) (pick_65015 s).
Definition pick_65005 (s:Store.t) : option bits := choose s (65008%num) (pick_64989 s) (Some (Store.acc (65009%num) s)).
Definition pick_64990 (s:Store.t) : option bits := choose s (65004%num) (pick_65005 s) (pick_64989 s).
Definition pick_64963 (s:Store.t) : option bits := choose s (64988%num) (pick_64990 s) (pick_64989 s).
Definition pick_64979 (s:Store.t) : option bits := choose s (64982%num) (pick_64963 s) (Some (Store.acc (64983%num) s)).
Definition pick_64964 (s:Store.t) : option bits := choose s (64978%num) (pick_64979 s) (pick_64963 s).
Definition pick_64937 (s:Store.t) : option bits := choose s (64962%num) (pick_64964 s) (pick_64963 s).
Definition pick_64953 (s:Store.t) : option bits := choose s (64956%num) (pick_64937 s) (Some (Store.acc (64957%num) s)).
Definition pick_64938 (s:Store.t) : option bits := choose s (64952%num) (pick_64953 s) (pick_64937 s).
Definition pick_64911 (s:Store.t) : option bits := choose s (64936%num) (pick_64938 s) (pick_64937 s).
Definition pick_64927 (s:Store.t) : option bits := choose s (64930%num) (pick_64911 s) (Some (Store.acc (64931%num) s)).
Definition pick_64912 (s:Store.t) : option bits := choose s (64926%num) (pick_64927 s) (pick_64911 s).
Definition pick_64885 (s:Store.t) : option bits := choose s (64910%num) (pick_64912 s) (pick_64911 s).
Definition pick_64901 (s:Store.t) : option bits := choose s (64904%num) (pick_64885 s) (Some (Store.acc (64905%num) s)).
Definition pick_64886 (s:Store.t) : option bits := choose s (64900%num) (pick_64901 s) (pick_64885 s).
Definition pick_41194 (s:Store.t) : option bits := choose s (64884%num) (pick_64886 s) (pick_64885 s).
Definition pick_41197 (s:Store.t) : option bits := choose s (41122%num) (Some (Store.acc (41225%num) s)) (pick_41194 s).
Definition pick_41196 (s:Store.t) : option bits := choose s (30706%num) (pick_41197 s) (pick_41194 s).
Definition pick_41195 (s:Store.t) : option bits := choose s (30666%num) (pick_41196 s) (pick_41194 s).
Definition pick_41188 (s:Store.t) : option bits := choose s (30588%num) (pick_41195 s) (pick_41194 s).
Definition pick_41192 (s:Store.t) : option bits := choose s (29291%num) (Some (Store.acc (41193%num) s)) (pick_41188 s).
Definition pick_41191 (s:Store.t) : option bits := choose s (28545%num) (pick_41192 s) (pick_41188 s).
Definition pick_41190 (s:Store.t) : option bits := choose s (28538%num) (pick_41191 s) (pick_41188 s).
Definition pick_41189 (s:Store.t) : option bits := choose s (28500%num) (pick_41190 s) (pick_41188 s).
Definition pick_41182 (s:Store.t) : option bits := choose s (28418%num) (pick_41189 s) (pick_41188 s).
Definition pick_41186 (s:Store.t) : option bits := choose s (27121%num) (Some (Store.acc (41187%num) s)) (pick_41182 s).
Definition pick_41185 (s:Store.t) : option bits := choose s (26375%num) (pick_41186 s) (pick_41182 s).
Definition pick_41184 (s:Store.t) : option bits := choose s (26368%num) (pick_41185 s) (pick_41182 s).
Definition pick_41183 (s:Store.t) : option bits := choose s (26329%num) (pick_41184 s) (pick_41182 s).
Definition pick_41177 (s:Store.t) : option bits := choose s (26247%num) (pick_41183 s) (pick_41182 s).
Definition pick_41180 (s:Store.t) : option bits := choose s (24916%num) (Some (Store.acc (41181%num) s)) (pick_41177 s).
Definition pick_41179 (s:Store.t) : option bits := choose s (24168%num) (pick_41180 s) (pick_41177 s).
Definition pick_41178 (s:Store.t) : option bits := choose s (24129%num) (pick_41179 s) (pick_41177 s).
Definition pick_41171 (s:Store.t) : option bits := choose s (24051%num) (pick_41178 s) (pick_41177 s).
Definition pick_41175 (s:Store.t) : option bits := choose s (22754%num) (Some (Store.acc (41176%num) s)) (pick_41171 s).
Definition pick_41174 (s:Store.t) : option bits := choose s (22008%num) (pick_41175 s) (pick_41171 s).
Definition pick_41173 (s:Store.t) : option bits := choose s (22003%num) (pick_41174 s) (pick_41171 s).
Definition pick_41172 (s:Store.t) : option bits := choose s (21965%num) (pick_41173 s) (pick_41171 s).
Definition pick_41165 (s:Store.t) : option bits := choose s (21887%num) (pick_41172 s) (pick_41171 s).
Definition pick_41169 (s:Store.t) : option bits := choose s (20422%num) (Some (Store.acc (41170%num) s)) (pick_41165 s).
Definition pick_41168 (s:Store.t) : option bits := choose s (19676%num) (pick_41169 s) (pick_41165 s).
Definition pick_41167 (s:Store.t) : option bits := choose s (19670%num) (pick_41168 s) (pick_41165 s).
Definition pick_41166 (s:Store.t) : option bits := choose s (19631%num) (pick_41167 s) (pick_41165 s).
Definition pick_41125 (s:Store.t) : option bits := choose s (19553%num) (pick_41166 s) (pick_41165 s).
Definition pick_41152 (s:Store.t) : option bits := choose s (41154%num) (Some (Store.acc (13840%num) s)) (Some (zeros 64)).
Definition pick_41150 (s:Store.t) : option bits := choose s (41153%num) (Some (Store.acc (13837%num) s)) (pick_41152 s).
Definition pick_41147 (s:Store.t) : option bits := choose s (41151%num) (Some (zeros 64)) (pick_41150 s).
Definition pick_41145 (s:Store.t) : option bits := choose s (41149%num) (Some (zext 32 (Store.acc (41148%num) s))) (pick_41147 s).
Definition pick_41129 (s:Store.t) : option bits := choose s (41146%num) (Some (zeros 64)) (pick_41145 s).
Definition pick_41138 (s:Store.t) : option bits := choose s (41140%num) (Some (Store.acc (13840%num) s)) (Some (zeros 64)).
Definition pick_41136 (s:Store.t) : option bits := choose s (41139%num) (Some (Store.acc (13837%num) s)) (pick_41138 s).
Definition pick_41133 (s:Store.t) : option bits := choose s (41137%num) (Some (zeros 64)) (pick_41136 s).
Definition pick_41131 (s:Store.t) : option bits := choose s (41135%num) (Some (zext 32 (Store.acc (41134%num) s))) (pick_41133 s).
Definition pick_41130 (s:Store.t) : option bits := choose s (41132%num) (Some (zeros 64)) (pick_41131 s).
Definition pick_41128 (s:Store.t) : option bits := choose s (19334%num) (pick_41130 s) (pick_41125 s).
Definition pick_41127 (s:Store.t) : option bits := choose s (19328%num) (pick_41129 s) (pick_41128 s).
Definition pick_41126 (s:Store.t) : option bits := choose s (19320%num) (pick_41125 s) (pick_41127 s).
Definition pick_41124 (s:Store.t) : option bits := choose s (19315%num) (pick_41126 s) (pick_41125 s).
Definition pick_41123 (s:Store.t) : option bits := choose s (11610%num) (pick_41124 s) None.
Definition mtval_write (s : Store.t) : option bits := (pick_41123 s).
Lemma mtval_paths choices phase te s prior recent :
 equations choices phase te s mtval_slice -> widths te mtval_widths ->
 TE.vtyp (76579%num) te = Fuint 64 -> TE.vtyp (76580%num) te = Fuint 64 ->
 TE.vtyp (11497%num) te = Fuint 64 -> control prior recent s ->
 linked prior recent s (76579%num) (76580%num) (11497%num) mtval_port ->
 compatible prior (76579%num) mtval_port (mtval_write s) ->
 (cold recent = false -> (Store.acc (9998%num) s) = [::true]) /\
 wire te s (12047%num) (zeros 64) /\
 wire te s (12046%num) (resolve (mtval_write s) (Store.acc (11497%num) s)) /\
 wire te s (76689%num) (resolve (mtval_port s) (Store.acc (76579%num) s)).
Proof.
 move=> E T Tv Td Tr [_ [_ [_ [Sync Same]]]] L A.
 have Eff := effective _ _ _ _ _ _ _ _ L A.
 destruct L as [V [D [R [Warm _]]]].
 have H76567 : wire te s (76579%num) (Store.acc (76579%num) s).
 { split; first exact Tv. by rewrite V /apply_update twice. }
 have H76568 : wire te s (76580%num) (Store.acc (76580%num) s) := conj Td D.
 have H11497 : wire te s (11497%num) (Store.acc (11497%num) s) := conj Tr R.
 have Diff : cold recent = false -> (Store.acc (76580%num) s) = norm (resolve (mtval_write s) (Store.acc (11497%num) s)).
 { move=> C. by rewrite (Warm C) -Eff. }
 destruct T as [T9886 T].
 destruct T as [T9500 T].
 destruct T as [T8134 T].
 destruct T as [T8834 T].
 destruct T as [T76328 T].
 destruct T as [T10523 T].
 destruct T as [T12569 T].
 destruct T as [T41170 T].
 destruct T as [T41176 T].
 destruct T as [T41181 T].
 destruct T as [T41187 T].
 destruct T as [T41193 T].
 destruct T as [T41225 T].
 destruct T as [T11498 T].
 destruct T as [T65266 T].
 destruct T as [T65117 T].
 destruct T as [T65033 T].
 destruct T as [T65009 T].
 destruct T as [T64983 T].
 destruct T as [T64957 T].
 destruct T as [T64931 T].
 destruct T as [T64905 T].
 destruct T as [T41148 T].
 destruct T as [T13837 T].
 destruct T as [T13840 T].
 destruct T as [T41134 T].
 destruct T as [T10376 T].
 destruct T as [T78800 T].
 destruct T as [T78837 T].
 destruct T as [T79022 T].
 destruct E as [E76899 E].
 destruct E as [E76328 E].
 destruct E as [E8834 E].
 destruct E as [E8133 E].
 destruct E as [E8134 E].
 destruct E as [E9499 E].
 destruct E as [E9500 E].
 destruct E as [E9886 E].
 destruct E as [E41170 E].
 destruct E as [E41176 E].
 destruct E as [E41181 E].
 destruct E as [E41187 E].
 destruct E as [E41193 E].
 destruct E as [E41225 E].
 destruct E as [E11498 E].
 destruct E as [E21500 E].
 destruct E as [E65266 E].
 destruct E as [E65192 E].
 destruct E as [E65039 E].
 destruct E as [E65117 E].
 destruct E as [E65040 E].
 destruct E as [E65015 E].
 destruct E as [E65033 E].
 destruct E as [E65029 E].
 destruct E as [E65016 E].
 destruct E as [E64989 E].
 destruct E as [E65009 E].
 destruct E as [E65005 E].
 destruct E as [E64990 E].
 destruct E as [E64963 E].
 destruct E as [E64983 E].
 destruct E as [E64979 E].
 destruct E as [E64964 E].
 destruct E as [E64937 E].
 destruct E as [E64957 E].
 destruct E as [E64953 E].
 destruct E as [E64938 E].
 destruct E as [E64911 E].
 destruct E as [E64931 E].
 destruct E as [E64927 E].
 destruct E as [E64912 E].
 destruct E as [E64885 E].
 destruct E as [E64905 E].
 destruct E as [E64901 E].
 destruct E as [E64886 E].
 destruct E as [E41194 E].
 destruct E as [E41197 E].
 destruct E as [E41196 E].
 destruct E as [E41195 E].
 destruct E as [E41188 E].
 destruct E as [E41192 E].
 destruct E as [E41191 E].
 destruct E as [E41190 E].
 destruct E as [E41189 E].
 destruct E as [E41182 E].
 destruct E as [E41186 E].
 destruct E as [E41185 E].
 destruct E as [E41184 E].
 destruct E as [E41183 E].
 destruct E as [E41177 E].
 destruct E as [E41180 E].
 destruct E as [E41179 E].
 destruct E as [E41178 E].
 destruct E as [E41171 E].
 destruct E as [E41175 E].
 destruct E as [E41174 E].
 destruct E as [E41173 E].
 destruct E as [E41172 E].
 destruct E as [E41165 E].
 destruct E as [E41169 E].
 destruct E as [E41168 E].
 destruct E as [E41167 E].
 destruct E as [E41166 E].
 destruct E as [E41125 E].
 destruct E as [E41148 E].
 destruct E as [E13837 E].
 destruct E as [E13840 E].
 destruct E as [E41152 E].
 destruct E as [E41150 E].
 destruct E as [E41147 E].
 destruct E as [E41145 E].
 destruct E as [E41129 E].
 destruct E as [E41134 E].
 destruct E as [E41138 E].
 destruct E as [E41136 E].
 destruct E as [E41133 E].
 destruct E as [E41131 E].
 destruct E as [E41130 E].
 destruct E as [E41128 E].
 destruct E as [E41127 E].
 destruct E as [E41126 E].
 destruct E as [E41124 E].
 destruct E as [E41123 E].
 destruct E as [E13752 E].
 destruct E as [E12569 E].
 destruct E as [E10523 E].
 destruct E as [E9998 E].
 destruct E as [E13462 E].
 destruct E as [E13461 E].
 destruct E as [E12047 E].
 destruct E as [E10376 E].
 destruct E as [E12046 E].
 destruct E as [E78800 E].
 destruct E as [E78837 E].
 destruct E as [E79022 E].
 destruct E as [E78822 E].
 destruct E as [E78823 E].
 destruct E as [E78799 E].
 destruct E as [E77884 E].
 destruct E as [E77986 E].
 destruct E as [E77885 E].
 destruct E as [E76677 E].
 have H76899 := alias choices phase te s (76911%num) (76580%num) _ E76899 H76568.
 have H76328 := connect choices phase te s (76340%num) (76911%num) _ E76328 T76328 H76899.
 have H8834 := connect choices phase te s (8834%num) (76340%num) _ E8834 T8834 H76328.
 have H8133 := alias choices phase te s (8133%num) (8834%num) _ E8133 H8834.
 have H8134 := connect choices phase te s (8134%num) (8133%num) _ E8134 T8134 H8133.
 have H9499 := alias choices phase te s (9499%num) (8134%num) _ E9499 H8134.
 have H9500 := connect choices phase te s (9500%num) (9499%num) _ E9500 T9500 H9499.
 have H9886 := connect choices phase te s (9886%num) (9500%num) _ E9886 T9886 H9500.
 have H41170 := leaf choices phase te s (41170%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41219%num)) (@Eref VarOrder.T (41218%num))) E41170 T41170.
 have H41176 := leaf choices phase te s (41176%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41214%num)) (@Eref VarOrder.T (41213%num))) E41176 T41176.
 have H41181 := leaf choices phase te s (41181%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41209%num)) (@Eref VarOrder.T (41208%num))) E41181 T41181.
 have H41187 := leaf choices phase te s (41187%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41204%num)) (@Eref VarOrder.T (41203%num))) E41187 T41187.
 have H41193 := leaf choices phase te s (41193%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41199%num)) (@Eref VarOrder.T (41198%num))) E41193 T41193.
 have H41225 := leaf choices phase te s (41225%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41227%num)) (@Eref VarOrder.T (41226%num))) E41225 T41225.
 have H11498 := connect choices phase te s (11498%num) (11497%num) _ E11498 T11498 H11497.
 have H21500 := alias choices phase te s (21500%num) (11498%num) _ E21500 H11498.
 have H65266 := leaf choices phase te s (65266%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70309%num))) E65266 T65266.
 have H65192 := branch choices phase te s (65192%num) (65265%num) (21500%num) (65266%num) None (Some (Store.acc (65266%num) s)) (Store.acc (11497%num) s) E65192 H21500 H65266.
 change (wire te s (65192%num) (resolve (pick_65192 s) (Store.acc (11497%num) s))) in H65192.
 have H65039 := branch choices phase te s (65039%num) (65191%num) (65192%num) (21500%num) (pick_65192 s) None (Store.acc (11497%num) s) E65039 H65192 H21500.
 change (wire te s (65039%num) (resolve (pick_65039 s) (Store.acc (11497%num) s))) in H65039.
 have H65117 := leaf choices phase te s (65117%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (70325%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) E65117 T65117.
 have H65040 := branch choices phase te s (65040%num) (65116%num) (65039%num) (65117%num) (pick_65039 s) (Some (Store.acc (65117%num) s)) (Store.acc (11497%num) s) E65040 H65039 H65117.
 change (wire te s (65040%num) (resolve (pick_65040 s) (Store.acc (11497%num) s))) in H65040.
 have H65015 := branch choices phase te s (65015%num) (65038%num) (65040%num) (65039%num) (pick_65040 s) (pick_65039 s) (Store.acc (11497%num) s) E65015 H65040 H65039.
 change (wire te s (65015%num) (resolve (pick_65015 s) (Store.acc (11497%num) s))) in H65015.
 have H65033 := leaf choices phase te s (65033%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70344%num))) E65033 T65033.
 have H65029 := branch choices phase te s (65029%num) (65032%num) (65015%num) (65033%num) (pick_65015 s) (Some (Store.acc (65033%num) s)) (Store.acc (11497%num) s) E65029 H65015 H65033.
 change (wire te s (65029%num) (resolve (pick_65029 s) (Store.acc (11497%num) s))) in H65029.
 have H65016 := branch choices phase te s (65016%num) (65028%num) (65029%num) (65015%num) (pick_65029 s) (pick_65015 s) (Store.acc (11497%num) s) E65016 H65029 H65015.
 change (wire te s (65016%num) (resolve (pick_65016 s) (Store.acc (11497%num) s))) in H65016.
 have H64989 := branch choices phase te s (64989%num) (65014%num) (65016%num) (65015%num) (pick_65016 s) (pick_65015 s) (Store.acc (11497%num) s) E64989 H65016 H65015.
 change (wire te s (64989%num) (resolve (pick_64989 s) (Store.acc (11497%num) s))) in H64989.
 have H65009 := leaf choices phase te s (65009%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70362%num))) E65009 T65009.
 have H65005 := branch choices phase te s (65005%num) (65008%num) (64989%num) (65009%num) (pick_64989 s) (Some (Store.acc (65009%num) s)) (Store.acc (11497%num) s) E65005 H64989 H65009.
 change (wire te s (65005%num) (resolve (pick_65005 s) (Store.acc (11497%num) s))) in H65005.
 have H64990 := branch choices phase te s (64990%num) (65004%num) (65005%num) (64989%num) (pick_65005 s) (pick_64989 s) (Store.acc (11497%num) s) E64990 H65005 H64989.
 change (wire te s (64990%num) (resolve (pick_64990 s) (Store.acc (11497%num) s))) in H64990.
 have H64963 := branch choices phase te s (64963%num) (64988%num) (64990%num) (64989%num) (pick_64990 s) (pick_64989 s) (Store.acc (11497%num) s) E64963 H64990 H64989.
 change (wire te s (64963%num) (resolve (pick_64963 s) (Store.acc (11497%num) s))) in H64963.
 have H64983 := leaf choices phase te s (64983%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70380%num))) E64983 T64983.
 have H64979 := branch choices phase te s (64979%num) (64982%num) (64963%num) (64983%num) (pick_64963 s) (Some (Store.acc (64983%num) s)) (Store.acc (11497%num) s) E64979 H64963 H64983.
 change (wire te s (64979%num) (resolve (pick_64979 s) (Store.acc (11497%num) s))) in H64979.
 have H64964 := branch choices phase te s (64964%num) (64978%num) (64979%num) (64963%num) (pick_64979 s) (pick_64963 s) (Store.acc (11497%num) s) E64964 H64979 H64963.
 change (wire te s (64964%num) (resolve (pick_64964 s) (Store.acc (11497%num) s))) in H64964.
 have H64937 := branch choices phase te s (64937%num) (64962%num) (64964%num) (64963%num) (pick_64964 s) (pick_64963 s) (Store.acc (11497%num) s) E64937 H64964 H64963.
 change (wire te s (64937%num) (resolve (pick_64937 s) (Store.acc (11497%num) s))) in H64937.
 have H64957 := leaf choices phase te s (64957%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70400%num))) E64957 T64957.
 have H64953 := branch choices phase te s (64953%num) (64956%num) (64937%num) (64957%num) (pick_64937 s) (Some (Store.acc (64957%num) s)) (Store.acc (11497%num) s) E64953 H64937 H64957.
 change (wire te s (64953%num) (resolve (pick_64953 s) (Store.acc (11497%num) s))) in H64953.
 have H64938 := branch choices phase te s (64938%num) (64952%num) (64953%num) (64937%num) (pick_64953 s) (pick_64937 s) (Store.acc (11497%num) s) E64938 H64953 H64937.
 change (wire te s (64938%num) (resolve (pick_64938 s) (Store.acc (11497%num) s))) in H64938.
 have H64911 := branch choices phase te s (64911%num) (64936%num) (64938%num) (64937%num) (pick_64938 s) (pick_64937 s) (Store.acc (11497%num) s) E64911 H64938 H64937.
 change (wire te s (64911%num) (resolve (pick_64911 s) (Store.acc (11497%num) s))) in H64911.
 have H64931 := leaf choices phase te s (64931%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70420%num))) E64931 T64931.
 have H64927 := branch choices phase te s (64927%num) (64930%num) (64911%num) (64931%num) (pick_64911 s) (Some (Store.acc (64931%num) s)) (Store.acc (11497%num) s) E64927 H64911 H64931.
 change (wire te s (64927%num) (resolve (pick_64927 s) (Store.acc (11497%num) s))) in H64927.
 have H64912 := branch choices phase te s (64912%num) (64926%num) (64927%num) (64911%num) (pick_64927 s) (pick_64911 s) (Store.acc (11497%num) s) E64912 H64927 H64911.
 change (wire te s (64912%num) (resolve (pick_64912 s) (Store.acc (11497%num) s))) in H64912.
 have H64885 := branch choices phase te s (64885%num) (64910%num) (64912%num) (64911%num) (pick_64912 s) (pick_64911 s) (Store.acc (11497%num) s) E64885 H64912 H64911.
 change (wire te s (64885%num) (resolve (pick_64885 s) (Store.acc (11497%num) s))) in H64885.
 have H64905 := leaf choices phase te s (64905%num) (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (70438%num))) E64905 T64905.
 have H64901 := branch choices phase te s (64901%num) (64904%num) (64885%num) (64905%num) (pick_64885 s) (Some (Store.acc (64905%num) s)) (Store.acc (11497%num) s) E64901 H64885 H64905.
 change (wire te s (64901%num) (resolve (pick_64901 s) (Store.acc (11497%num) s))) in H64901.
 have H64886 := branch choices phase te s (64886%num) (64900%num) (64901%num) (64885%num) (pick_64901 s) (pick_64885 s) (Store.acc (11497%num) s) E64886 H64901 H64885.
 change (wire te s (64886%num) (resolve (pick_64886 s) (Store.acc (11497%num) s))) in H64886.
 have H41194 := branch choices phase te s (41194%num) (64884%num) (64886%num) (64885%num) (pick_64886 s) (pick_64885 s) (Store.acc (11497%num) s) E41194 H64886 H64885.
 change (wire te s (41194%num) (resolve (pick_41194 s) (Store.acc (11497%num) s))) in H41194.
 have H41197 := branch choices phase te s (41197%num) (41122%num) (41225%num) (41194%num) (Some (Store.acc (41225%num) s)) (pick_41194 s) (Store.acc (11497%num) s) E41197 H41225 H41194.
 change (wire te s (41197%num) (resolve (pick_41197 s) (Store.acc (11497%num) s))) in H41197.
 have H41196 := branch choices phase te s (41196%num) (30706%num) (41197%num) (41194%num) (pick_41197 s) (pick_41194 s) (Store.acc (11497%num) s) E41196 H41197 H41194.
 change (wire te s (41196%num) (resolve (pick_41196 s) (Store.acc (11497%num) s))) in H41196.
 have H41195 := branch choices phase te s (41195%num) (30666%num) (41196%num) (41194%num) (pick_41196 s) (pick_41194 s) (Store.acc (11497%num) s) E41195 H41196 H41194.
 change (wire te s (41195%num) (resolve (pick_41195 s) (Store.acc (11497%num) s))) in H41195.
 have H41188 := branch choices phase te s (41188%num) (30588%num) (41195%num) (41194%num) (pick_41195 s) (pick_41194 s) (Store.acc (11497%num) s) E41188 H41195 H41194.
 change (wire te s (41188%num) (resolve (pick_41188 s) (Store.acc (11497%num) s))) in H41188.
 have H41192 := branch choices phase te s (41192%num) (29291%num) (41193%num) (41188%num) (Some (Store.acc (41193%num) s)) (pick_41188 s) (Store.acc (11497%num) s) E41192 H41193 H41188.
 change (wire te s (41192%num) (resolve (pick_41192 s) (Store.acc (11497%num) s))) in H41192.
 have H41191 := branch choices phase te s (41191%num) (28545%num) (41192%num) (41188%num) (pick_41192 s) (pick_41188 s) (Store.acc (11497%num) s) E41191 H41192 H41188.
 change (wire te s (41191%num) (resolve (pick_41191 s) (Store.acc (11497%num) s))) in H41191.
 have H41190 := branch choices phase te s (41190%num) (28538%num) (41191%num) (41188%num) (pick_41191 s) (pick_41188 s) (Store.acc (11497%num) s) E41190 H41191 H41188.
 change (wire te s (41190%num) (resolve (pick_41190 s) (Store.acc (11497%num) s))) in H41190.
 have H41189 := branch choices phase te s (41189%num) (28500%num) (41190%num) (41188%num) (pick_41190 s) (pick_41188 s) (Store.acc (11497%num) s) E41189 H41190 H41188.
 change (wire te s (41189%num) (resolve (pick_41189 s) (Store.acc (11497%num) s))) in H41189.
 have H41182 := branch choices phase te s (41182%num) (28418%num) (41189%num) (41188%num) (pick_41189 s) (pick_41188 s) (Store.acc (11497%num) s) E41182 H41189 H41188.
 change (wire te s (41182%num) (resolve (pick_41182 s) (Store.acc (11497%num) s))) in H41182.
 have H41186 := branch choices phase te s (41186%num) (27121%num) (41187%num) (41182%num) (Some (Store.acc (41187%num) s)) (pick_41182 s) (Store.acc (11497%num) s) E41186 H41187 H41182.
 change (wire te s (41186%num) (resolve (pick_41186 s) (Store.acc (11497%num) s))) in H41186.
 have H41185 := branch choices phase te s (41185%num) (26375%num) (41186%num) (41182%num) (pick_41186 s) (pick_41182 s) (Store.acc (11497%num) s) E41185 H41186 H41182.
 change (wire te s (41185%num) (resolve (pick_41185 s) (Store.acc (11497%num) s))) in H41185.
 have H41184 := branch choices phase te s (41184%num) (26368%num) (41185%num) (41182%num) (pick_41185 s) (pick_41182 s) (Store.acc (11497%num) s) E41184 H41185 H41182.
 change (wire te s (41184%num) (resolve (pick_41184 s) (Store.acc (11497%num) s))) in H41184.
 have H41183 := branch choices phase te s (41183%num) (26329%num) (41184%num) (41182%num) (pick_41184 s) (pick_41182 s) (Store.acc (11497%num) s) E41183 H41184 H41182.
 change (wire te s (41183%num) (resolve (pick_41183 s) (Store.acc (11497%num) s))) in H41183.
 have H41177 := branch choices phase te s (41177%num) (26247%num) (41183%num) (41182%num) (pick_41183 s) (pick_41182 s) (Store.acc (11497%num) s) E41177 H41183 H41182.
 change (wire te s (41177%num) (resolve (pick_41177 s) (Store.acc (11497%num) s))) in H41177.
 have H41180 := branch choices phase te s (41180%num) (24916%num) (41181%num) (41177%num) (Some (Store.acc (41181%num) s)) (pick_41177 s) (Store.acc (11497%num) s) E41180 H41181 H41177.
 change (wire te s (41180%num) (resolve (pick_41180 s) (Store.acc (11497%num) s))) in H41180.
 have H41179 := branch choices phase te s (41179%num) (24168%num) (41180%num) (41177%num) (pick_41180 s) (pick_41177 s) (Store.acc (11497%num) s) E41179 H41180 H41177.
 change (wire te s (41179%num) (resolve (pick_41179 s) (Store.acc (11497%num) s))) in H41179.
 have H41178 := branch choices phase te s (41178%num) (24129%num) (41179%num) (41177%num) (pick_41179 s) (pick_41177 s) (Store.acc (11497%num) s) E41178 H41179 H41177.
 change (wire te s (41178%num) (resolve (pick_41178 s) (Store.acc (11497%num) s))) in H41178.
 have H41171 := branch choices phase te s (41171%num) (24051%num) (41178%num) (41177%num) (pick_41178 s) (pick_41177 s) (Store.acc (11497%num) s) E41171 H41178 H41177.
 change (wire te s (41171%num) (resolve (pick_41171 s) (Store.acc (11497%num) s))) in H41171.
 have H41175 := branch choices phase te s (41175%num) (22754%num) (41176%num) (41171%num) (Some (Store.acc (41176%num) s)) (pick_41171 s) (Store.acc (11497%num) s) E41175 H41176 H41171.
 change (wire te s (41175%num) (resolve (pick_41175 s) (Store.acc (11497%num) s))) in H41175.
 have H41174 := branch choices phase te s (41174%num) (22008%num) (41175%num) (41171%num) (pick_41175 s) (pick_41171 s) (Store.acc (11497%num) s) E41174 H41175 H41171.
 change (wire te s (41174%num) (resolve (pick_41174 s) (Store.acc (11497%num) s))) in H41174.
 have H41173 := branch choices phase te s (41173%num) (22003%num) (41174%num) (41171%num) (pick_41174 s) (pick_41171 s) (Store.acc (11497%num) s) E41173 H41174 H41171.
 change (wire te s (41173%num) (resolve (pick_41173 s) (Store.acc (11497%num) s))) in H41173.
 have H41172 := branch choices phase te s (41172%num) (21965%num) (41173%num) (41171%num) (pick_41173 s) (pick_41171 s) (Store.acc (11497%num) s) E41172 H41173 H41171.
 change (wire te s (41172%num) (resolve (pick_41172 s) (Store.acc (11497%num) s))) in H41172.
 have H41165 := branch choices phase te s (41165%num) (21887%num) (41172%num) (41171%num) (pick_41172 s) (pick_41171 s) (Store.acc (11497%num) s) E41165 H41172 H41171.
 change (wire te s (41165%num) (resolve (pick_41165 s) (Store.acc (11497%num) s))) in H41165.
 have H41169 := branch choices phase te s (41169%num) (20422%num) (41170%num) (41165%num) (Some (Store.acc (41170%num) s)) (pick_41165 s) (Store.acc (11497%num) s) E41169 H41170 H41165.
 change (wire te s (41169%num) (resolve (pick_41169 s) (Store.acc (11497%num) s))) in H41169.
 have H41168 := branch choices phase te s (41168%num) (19676%num) (41169%num) (41165%num) (pick_41169 s) (pick_41165 s) (Store.acc (11497%num) s) E41168 H41169 H41165.
 change (wire te s (41168%num) (resolve (pick_41168 s) (Store.acc (11497%num) s))) in H41168.
 have H41167 := branch choices phase te s (41167%num) (19670%num) (41168%num) (41165%num) (pick_41168 s) (pick_41165 s) (Store.acc (11497%num) s) E41167 H41168 H41165.
 change (wire te s (41167%num) (resolve (pick_41167 s) (Store.acc (11497%num) s))) in H41167.
 have H41166 := branch choices phase te s (41166%num) (19631%num) (41167%num) (41165%num) (pick_41167 s) (pick_41165 s) (Store.acc (11497%num) s) E41166 H41167 H41165.
 change (wire te s (41166%num) (resolve (pick_41166 s) (Store.acc (11497%num) s))) in H41166.
 have H41125 := branch choices phase te s (41125%num) (19553%num) (41166%num) (41165%num) (pick_41166 s) (pick_41165 s) (Store.acc (11497%num) s) E41125 H41166 H41165.
 change (wire te s (41125%num) (resolve (pick_41125 s) (Store.acc (11497%num) s))) in H41125.
 have H13837 := leaf choices phase te s (13837%num) (@Eref VarOrder.T (41158%num)) E13837 T13837.
 have H13840 := leaf choices phase te s (13840%num) (@Eref VarOrder.T (41155%num)) E13840 T13840.
 have H41152 : wire te s (41152%num) (resolve (pick_41152 s) (Store.acc (11497%num) s)).
 { unfold pick_41152. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_right choices phase te s (41152%num) (41154%num) (13840%num) _ E41152 H13840). }
 change (wire te s (41152%num) (resolve (pick_41152 s) (Store.acc (11497%num) s))) in H41152.
 have H41150 := branch choices phase te s (41150%num) (41153%num) (13837%num) (41152%num) (Some (Store.acc (13837%num) s)) (pick_41152 s) (Store.acc (11497%num) s) E41150 H13837 H41152.
 change (wire te s (41150%num) (resolve (pick_41150 s) (Store.acc (11497%num) s))) in H41150.
 have H41147 : wire te s (41147%num) (resolve (pick_41147 s) (Store.acc (11497%num) s)).
 { unfold pick_41147. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (41147%num) (41151%num) (41150%num) _ E41147 H41150). }
 change (wire te s (41147%num) (resolve (pick_41147 s) (Store.acc (11497%num) s))) in H41147.
 have H41145 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (41145%num) (41149%num) (41148%num) (41147%num) (pick_41147 s) (Store.acc (11497%num) s) E41145 T41148 H41147.
 change (wire te s (41145%num) (resolve (pick_41145 s) (Store.acc (11497%num) s))) in H41145.
 have H41129 : wire te s (41129%num) (resolve (pick_41129 s) (Store.acc (11497%num) s)).
 { unfold pick_41129. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (41129%num) (41146%num) (41145%num) _ E41129 H41145). }
 change (wire te s (41129%num) (resolve (pick_41129 s) (Store.acc (11497%num) s))) in H41129.
 have H41138 : wire te s (41138%num) (resolve (pick_41138 s) (Store.acc (11497%num) s)).
 { unfold pick_41138. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_right choices phase te s (41138%num) (41140%num) (13840%num) _ E41138 H13840). }
 change (wire te s (41138%num) (resolve (pick_41138 s) (Store.acc (11497%num) s))) in H41138.
 have H41136 := branch choices phase te s (41136%num) (41139%num) (13837%num) (41138%num) (Some (Store.acc (13837%num) s)) (pick_41138 s) (Store.acc (11497%num) s) E41136 H13837 H41138.
 change (wire te s (41136%num) (resolve (pick_41136 s) (Store.acc (11497%num) s))) in H41136.
 have H41133 : wire te s (41133%num) (resolve (pick_41133 s) (Store.acc (11497%num) s)).
 { unfold pick_41133. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (41133%num) (41137%num) (41136%num) _ E41133 H41136). }
 change (wire te s (41133%num) (resolve (pick_41133 s) (Store.acc (11497%num) s))) in H41133.
 have H41131 := CSRPortTrapLogic.CSRPortTrapLogic.branch32 choices phase te s (41131%num) (41135%num) (41134%num) (41133%num) (pick_41133 s) (Store.acc (11497%num) s) E41131 T41134 H41133.
 change (wire te s (41131%num) (resolve (pick_41131 s) (Store.acc (11497%num) s))) in H41131.
 have H41130 : wire te s (41130%num) (resolve (pick_41130 s) (Store.acc (11497%num) s)).
 { unfold pick_41130. rewrite CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact (CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (41130%num) (41132%num) (41131%num) _ E41130 H41131). }
 change (wire te s (41130%num) (resolve (pick_41130 s) (Store.acc (11497%num) s))) in H41130.
 have H41128 := branch choices phase te s (41128%num) (19334%num) (41130%num) (41125%num) (pick_41130 s) (pick_41125 s) (Store.acc (11497%num) s) E41128 H41130 H41125.
 change (wire te s (41128%num) (resolve (pick_41128 s) (Store.acc (11497%num) s))) in H41128.
 have H41127 := branch choices phase te s (41127%num) (19328%num) (41129%num) (41128%num) (pick_41129 s) (pick_41128 s) (Store.acc (11497%num) s) E41127 H41129 H41128.
 change (wire te s (41127%num) (resolve (pick_41127 s) (Store.acc (11497%num) s))) in H41127.
 have H41126 := branch choices phase te s (41126%num) (19320%num) (41125%num) (41127%num) (pick_41125 s) (pick_41127 s) (Store.acc (11497%num) s) E41126 H41125 H41127.
 change (wire te s (41126%num) (resolve (pick_41126 s) (Store.acc (11497%num) s))) in H41126.
 have H41124 := branch choices phase te s (41124%num) (19315%num) (41126%num) (41125%num) (pick_41126 s) (pick_41125 s) (Store.acc (11497%num) s) E41124 H41126 H41125.
 change (wire te s (41124%num) (resolve (pick_41124 s) (Store.acc (11497%num) s))) in H41124.
 have H41123 := branch choices phase te s (41123%num) (11610%num) (41124%num) (21500%num) (pick_41124 s) None (Store.acc (11497%num) s) E41123 H41124 H21500.
 change (wire te s (41123%num) (resolve (pick_41123 s) (Store.acc (11497%num) s))) in H41123.
 change (wire te s (41123%num) (resolve (mtval_write s) (Store.acc (11497%num) s))) in H41123.
 have H13752 := alias choices phase te s (13752%num) (41123%num) _ E13752 H41123.
 have H12569 := connect choices phase te s (12569%num) (13752%num) _ E12569 T12569 H13752.
 have H10523 := connect choices phase te s (10523%num) (12569%num) _ E10523 T10523 H12569.
 have H13462 : wire te s (13462%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13462%num) _ E13462 Logic.eq_refl.
 have H13461 := alias choices phase te s (13461%num) (13462%num) _ E13461 H13462.
 have H12047 := alias choices phase te s (12047%num) (13461%num) _ E12047 H13461.
 have H10376 := connect choices phase te s (10376%num) (9886%num) _ E10376 T10376 H9886.
 have H12046 := select choices phase te s (12046%num) (10430%num) (10376%num) (12569%num) _ _ E12046 H10376 H12569.
 have H78800 := leaf choices phase te s (78812%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78827%num)) (@Eref VarOrder.T (78821%num))) E78800 T78800.
 have H78837 := leaf choices phase te s (78849%num) (@Emux VarOrder.T (@Eref VarOrder.T (78345%num)) (@Eref VarOrder.T (78852%num)) (@Eref VarOrder.T (78851%num))) E78837 T78837.
 have H79022 := leaf choices phase te s (79034%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79037%num)) (@Eref VarOrder.T (79036%num))) E79022 T79022.
 have H78822 := select choices phase te s (78834%num) (79035%num) (79034%num) (76579%num) _ _ E78822 H79022 H76567.
 have H78823 := select choices phase te s (78835%num) (78850%num) (78849%num) (78834%num) _ _ E78823 H78837 H78822.
 have H78799 := select choices phase te s (78811%num) (78833%num) (78835%num) (78834%num) _ _ E78799 H78823 H78822.
 have H77884 := select choices phase te s (77896%num) (78813%num) (78812%num) (78811%num) _ _ E77884 H78800 H78799.
 have H77986 := CSRPortTrapMux.CSRPortTrapMux.zero_left choices phase te s (77998%num) (78022%num) (77896%num) _ E77986 H77884.
 have H77885 := select choices phase te s (77897%num) (77999%num) (77896%num) (77998%num) _ _ E77885 H77884 H77986.
 have H76677 := select choices phase te s (76689%num) (77895%num) (77897%num) (77896%num) _ _ E76677 H77885 H77884.
 split.
 - move=> C. have Hd : wire te s (10523%num) (Store.acc (76580%num) s).
   { destruct H10523 as [Tb Val]. split; first exact Tb. by rewrite -D Val (Diff C). }
   exact (compare choices phase te s (9998%num) (9886%num) (10523%num) _ _ E9998 H9886 Hd Logic.eq_refl).
 split; first exact H12047. split.
 - destruct H12046 as [Ty Value]. split; first exact Ty.
   rewrite Value. unfold choose. case C: (active s (10430%num)); last reflexivity.
   by rewrite -D (Diff (Sync C)).
 - unfold mtval_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76677.
Qed.
Print Assumptions mtval_paths.
End CSRPortValuePorts.
