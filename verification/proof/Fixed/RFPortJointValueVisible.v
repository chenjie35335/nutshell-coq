From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointBits RFPortStorage ForwardNodes CheckerWiring CSRPortDecode MemoryAddressRepresentable.
From NutFixed Require Import CSRPortValuePorts CSRPortValueCones CSRPortValueTrace CSRPortValueIntent
 CSRPortValueMasks CSRPortValuePolicy CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

(* Independent read and update paths taken from the two certified
   physical chains in CSRPortValuePorts. Do not require the original
   synchronization or priority of effective writes on the two sides. *)
Module RFJointValuePaths.
Import CSRPortValueWriteCones CSRPortValuePorts.CSRPortValuePorts
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma stval_output choices phase te s :
 equations choices phase te s stval_slice -> widths te stval_widths ->
 TE.vtyp 76569%num te=Fuint 64 -> TE.vtyp 76570%num te=Fuint 64 ->
 TE.vtyp 11071%num te=Fuint 64 ->
 Store.acc 76569%num s=norm (Store.acc 76569%num s) ->
 Store.acc 76570%num s=norm (Store.acc 76570%num s) ->
 Store.acc 11071%num s=norm (Store.acc 11071%num s) ->
 active s 10430%num=false ->
 Store.acc 9673%num s=Store.acc 76570%num s /\
 Store.acc 10502%num s=norm (resolve (stval_write s) (Store.acc 11071%num s)) /\

 wire te s 11621%num (zeros 64) /\
 wire te s 11620%num (resolve (stval_write s) (Store.acc 11071%num s)) /\
 wire te s 76666%num (resolve (stval_port s) (Store.acc 76569%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76557:wire te s 76569%num (Store.acc 76569%num s):=conj Tv V.
 have H76558:wire te s 76570%num (Store.acc 76570%num s):=conj Td D.
 have H11071:wire te s 11071%num (Store.acc 11071%num s):=conj Tr R.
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
 split;first exact (Logic.eq_trans (proj2 H9673) (Logic.eq_sym D)).
 split;first exact (proj2 H10502).
 split;first exact H11621. split.
 - destruct H11620 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 unfold stval_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76654.
Qed.
Lemma mtval_output choices phase te s :
 equations choices phase te s mtval_slice -> widths te mtval_widths ->
 TE.vtyp 76579%num te=Fuint 64 -> TE.vtyp 76580%num te=Fuint 64 ->
 TE.vtyp 11497%num te=Fuint 64 ->
 Store.acc 76579%num s=norm (Store.acc 76579%num s) ->
 Store.acc 76580%num s=norm (Store.acc 76580%num s) ->
 Store.acc 11497%num s=norm (Store.acc 11497%num s) ->
 active s 10430%num=false ->
 Store.acc 9886%num s=Store.acc 76580%num s /\
 Store.acc 10523%num s=norm (resolve (mtval_write s) (Store.acc 11497%num s)) /\

 wire te s 12047%num (zeros 64) /\
 wire te s 12046%num (resolve (mtval_write s) (Store.acc 11497%num s)) /\
 wire te s 76689%num (resolve (mtval_port s) (Store.acc 76579%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76567:wire te s 76579%num (Store.acc 76579%num s):=conj Tv V.
 have H76568:wire te s 76580%num (Store.acc 76580%num s):=conj Td D.
 have H11497:wire te s 11497%num (Store.acc 11497%num s):=conj Tr R.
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
 split;first exact (Logic.eq_trans (proj2 H9886) (Logic.eq_sym D)).
 split;first exact (proj2 H10523).
 split;first exact H12047. split.
 - destruct H12046 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 unfold mtval_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76677.
Qed.
End RFJointValuePaths.
Module RFJointValueLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortValueBindings CSRPortValuePorts.CSRPortValuePorts CSRPortValueTrace.CSRPortValueTrace
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData
 CSRPortValuePolicy.CSRPortValuePolicy CSRPortValueIntent.CSRPortValueInstructions.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition dut (b:bool) := if b then 76579%num else 76569%num.
Definition delay (b:bool) := if b then 76580%num else 76570%num.
Definition physical (b:bool) := if b then 11497%num else 11071%num.
Definition left_wire (b:bool) := if b then 9886%num else 9673%num.
Definition right_wire (b:bool) := if b then 10523%num else 10502%num.
Definition issued (b:bool) := if b then mtval_issue else stval_issue.
Definition reported (b:bool) := if b then mtval_reference else stval_reference.
Section Replay.
Variable b:bool.
Definition run_op op prior :=
 norm (resolve (option_map candidate op) prior).
Definition execute x prior :=
 if reset x then zeros 64 else run_op (issued b x) prior.
Definition report x prior := run_op (reported b x) prior.
Definition retire x prior :=
 if active x 10444%num then zeros 64 else report x prior.
Fixpoint core (xs:seq Store.t):bits:=
 if xs is x::tail then execute x (core tail) else zeros 64.
Fixpoint spec (xs:seq Store.t):bits:=
 if xs is x::tail then retire x (spec tail) else zeros 64.
Definition visible (xs:seq Store.t) :=
 if xs is x::tail then report x (spec tail) else zeros 64.
Lemma core_size xs: size (core xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [core]. unfold execute. case:(reset x);first reflexivity.
 by rewrite /run_op /norm fit_uint_low size_low.
Qed.
Lemma spec_size xs: size (spec xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [spec]. unfold retire. case:(active x 10444%num);first reflexivity.
 by rewrite /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma visible_size xs:size (visible xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 by rewrite /visible /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma canon word:size word=64 -> word=norm word.
Proof. by move=> W;rewrite /norm fit_at_width. Qed.
Definition held (xs:seq Store.t) (a:C.module_state):=
 Store.acc (dut b) (C.next_registers a)=core xs /\
 Store.acc (delay b) (C.next_registers a)=core (behead xs) /\
 Store.acc (physical b) (C.next_registers a)=spec xs.
Definition ports (xs:seq Store.t) (s:Store.t):=
 Store.acc (left_wire b) s=core (behead (behead xs)) /\
 Store.acc (right_wire b) s=visible xs.
End Replay.
Lemma input_view {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortValueWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortValueWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma stval_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76569%num x=Store.acc 76569%num (C.next_registers old) /\
 Store.acc 76570%num x=Store.acc 76570%num (C.next_registers old) /\
 Store.acc 11071%num x=Store.acc 11071%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76569%num ltac:(by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stval_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76570%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stval_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11071%num ltac:(do 4 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stval_spec_binding Curr)).
Qed.
Lemma stval_step old past :
 C.state_at [::] prev=Some old -> held false past old ->
 held false (x::past) (view_state v) /\ ports false (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=stval_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76569%num x=norm (Store.acc 76569%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76570%num x=norm (Store.acc 76570%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11071%num x=norm (Store.acc 11071%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 E1]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortValueWriteCertificate.reg_widths _ W.
 have [W0 W1]:=widths_cat te CSRPortValueWriteCones.stval_widths _ Ws.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   RFJointValuePaths.stval_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) DW LW RW No.
 have Good:=CSRPortValueMasks.CSRPortValueLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortValueMasks.CSRPortValueLocal.good (view_root v) in Good.
 have [Ops [En Pd]]:=Good.
 have [IX IY]:=stval_projection x Ops En.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    stval_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    stval_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    stval_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76666%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11621%num 11620%num _ _ Boot RefPort).
 change (Store.acc 76570%num (C.next_registers (view_state v))=norm (Store.acc 76569%num x)) in NextL.
 have Read:Store.acc 10502%num x=report false x (spec false past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76569%num (C.next_registers (view_state v))=execute false x (core false past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   by case:(reset x).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11071%num (C.next_registers (view_state v))=retire false x (spec false past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma mtval_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76579%num x=Store.acc 76579%num (C.next_registers old) /\
 Store.acc 76580%num x=Store.acc 76580%num (C.next_registers old) /\
 Store.acc 11497%num x=Store.acc 11497%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76579%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtval_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76580%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtval_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11497%num ltac:(do 5 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtval_spec_binding Curr)).
Qed.
Lemma mtval_step old past :
 C.state_at [::] prev=Some old -> held true past old ->
 held true (x::past) (view_state v) /\ ports true (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mtval_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76579%num x=norm (Store.acc 76579%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76580%num x=norm (Store.acc 76580%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11497%num x=norm (Store.acc 11497%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 E1]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortValueWriteCertificate.reg_widths _ W.
 have [W0 W1]:=widths_cat te CSRPortValueWriteCones.stval_widths _ Ws.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   RFJointValuePaths.mtval_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) DW LW RW No.
 have Good:=CSRPortValueMasks.CSRPortValueLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortValueMasks.CSRPortValueLocal.good (view_root v) in Good.
 have [Ops [En Pd]]:=Good.
 have [IX IY]:=mtval_projection x Ops Pd.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtval_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtval_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtval_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76689%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12047%num 12046%num _ _ Boot RefPort).
 change (Store.acc 76580%num (C.next_registers (view_state v))=norm (Store.acc 76579%num x)) in NextL.
 have Read:Store.acc 10523%num x=report true x (spec true past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76579%num (C.next_registers (view_state v))=execute true x (core true past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   by case:(reset x).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11497%num (C.next_registers (view_state v))=retire true x (spec true past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.

Theorem history b choices init initial xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final stores ->
 exists state, C.state_at [::] final=Some state /\ held b stores state /\
  (stores<>[::] -> ports b stores (C.current_values state)).
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
     RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   exists next. split;first exact Here. split;last exact (fun N => False_rect _ (N Logic.eq_refl)).
   change (C.next_registers next = i) in Fin. unfold held. rewrite Fin.
   case:b.
   + exact (proj2 (CSRPortValueStep.mtval_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   exact (proj2 (CSRPortValueStep.stval_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (mtval_step v Eval old prior Before).
   exact (stval_step v Eval old prior Before). }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.

Definition update_bit (op:option bool) old:=if op is Some b then b else old.
Definition pulse i (cmd:option command) :=
 option_map (fun c=>nth false (norm (candidate c)) i) cmd.
Lemma from_op q old i : size old=64 ->
 nth false (run_op q old) i=update_bit (pulse i q) (nth false old i).
Proof.
 move=> Wide. case:q=>[cmd|];first reflexivity.
 change (nth false (norm old) i=nth false old i).
 by rewrite -(canon old Wide).
Qed.
Definition dport b i s:=
 if reset s then Some false else pulse i (issued b s).
Definition rport b i (entry:bool*Store.t) :=
 if entry.1 && active entry.2 10444%num then Some false else pulse i (reported b entry.2).
Definition tagged (past:seq Store.t):=List.map (pair true) past.
Definition samples_at_output (xs:seq Store.t):=
 if xs is y::past then (false,y)::tagged past else [::].
Lemma reset_zero i : nth false (zeros 64) i=false.
Proof. by rewrite /zeros nth_nseq; case:(i<64). Qed.
Lemma dut_bit b xs i : i<64 ->
 nth false (core b xs) i=LatestVisibleWrite.latest (dport b i) (fun a=>a) false xs.
Proof.
 move=> B. elim:xs=>[|x xs IH];first exact (reset_zero i).
 cbn [core LatestVisibleWrite.latest]. rewrite /execute /dport.
 case:(reset x); first exact (reset_zero i).
 rewrite (from_op _ _ _ (core_size b xs)) IH. reflexivity.
Qed.
Lemma ref_bit b xs i : i<64 ->
 nth false (spec b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (tagged xs).
Proof.
 move=> B. elim:xs=>[|x xs IH];first exact (reset_zero i).
 change (nth false (retire b x (spec b xs)) i=
   LatestVisibleWrite.latest (rport b i) (fun a=>a) false ((true,x)::tagged xs)).
 have Head:rport b i (true,x)=(if active x 10444%num then Some false else pulse i (reported b x)) by reflexivity.
 rewrite /retire. cbn [LatestVisibleWrite.latest]. rewrite Head.
 case:(active x 10444%num);first exact (reset_zero i).
 rewrite /report (from_op _ _ _ (spec_size b xs)) IH. reflexivity.
Qed.
Lemma ref_output b xs i : i<64 ->
 nth false (visible b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (samples_at_output xs).
Proof.
 move=> B. case:xs=>[|x xs];first exact (reset_zero i).
 rewrite /visible /report (from_op _ _ _ (spec_size b xs)) (ref_bit _ _ _ B). reflexivity.
Qed.
Definition preserved b stores:=forall i,i<64 ->
 LatestBoolSources.LatestBoolSources.source_agreement
   (dport b i) (rport b i) false false (behead (behead stores)) (samples_at_output stores).
Lemma whole b stores:preserved b stores <-> core b (behead (behead stores))=visible b stores.
Proof.
 split.
 - move=> Bits. apply (@eq_from_nth _ false);first by rewrite core_size visible_size.
   move=> i. rewrite core_size. move=> Bound.
   rewrite (dut_bit _ _ _ Bound) (ref_output _ _ _ Bound).
   exact (proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) (Bits i Bound)).
 move=> Eq i Bound. apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 by rewrite -(dut_bit _ _ _ Bound) -(ref_output _ _ _ Bound) Eq.
Qed.

Definition line (b:bool):=if b then CSR_mtval else CSR_stval.
Lemma observed b: List.In (line b) rows.
Proof. case:b;[do 25 right|do 18 right]; by left. Qed.
Lemma selectors b:
 enable (line b)=CSRPortResetFacts.CSRPortResetFacts.common_enable
 (if b then 9999%num else 9985%num) /\
 lhs (line b)=left_wire b /\ rhs (line b)=right_wire b /\ CheckerRows.CheckerRows.width (line b)=64.
Proof. case:b;by repeat split. Qed.
Section Terminal.
Context {choices:F.invalid_choices} {inputs:seq (VarOrder.T*seq bits)} {result:C.execution}.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Variable b:bool.
Lemma ready past:
 RFObservation.logged choices initial (samples inputs) (C.final_state result) past ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 ports b past (C.current_values state).
Proof.
 move=> Log On.
 have Gate:=proj1 (selectors b).
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit _ _
   choices (R.observation_phase inputs) state Gate On.
 have Active:is_zero (Store.acc 8990%num (C.current_values state))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values state)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [q [older Shape]]:=CSRPortPCResolved77.CSRPortPCResolved77.live _ _ _ _ _ _ _
    Init Log (S.root Snap) Active.
 have [st [Root [_ Raw]]]:=history b _ _ _ _ _ _ Init Log.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst st.
 exact (Raw ltac:(by rewrite Shape)).
Qed.
Lemma local_iff stores :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) <->
  (CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state -> preserved b stores)).
Proof.
 move=> Log. split.
 - move=> Check On. have [D R0]:=ready stores Log On.
   have [I [J K]]:=proj2 (selectors b).
   have L:size (Store.acc (lhs (line b)) (C.current_values state))=CheckerRows.CheckerRows.width (line b).
   { by rewrite I K D core_size. }
   have W:size (Store.acc (rhs (line b)) (C.current_values state))=CheckerRows.CheckerRows.width (line b).
   { by rewrite J K R0 visible_size. }
   have Eq:=CheckerRowsExact.CheckerRowsExact.operands_necessary Snap (line b) (observed b) L W Check On.
   have Raw:Store.acc (left_wire b) (C.current_values state)=Store.acc (right_wire b) (C.current_values state).
   { by rewrite I J in Eq. }
   exact (proj2 (whole b stores) (Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans Raw R0))).
 move=> Consistent. apply (CheckerRows.CheckerRows.from_operands Snap (line b) (observed b)).
 move=> On. have [D R0]:=ready stores Log On.
 have Eq:=Logic.eq_trans D (Logic.eq_trans (proj1 (whole b stores) (Consistent On)) (Logic.eq_sym R0)).
 have [I [J _]]:=proj2 (selectors b). by rewrite I J.
Qed.
End Terminal.
Definition scope b choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 preserved b stores.
Theorem run_iff b choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) <->
  scope b choices inputs result).
Proof.
 move=> Run. have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores state Init Log Root.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (local_iff initial Init st te Snap b stores Log) Check).
 move=> Policy.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff start Init st te Snap b stores Log) (Policy start stores st Init Log (S.root Snap))).
Qed.

Theorem stval_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_63_24 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope false choices inputs result).
Proof. exact (run_iff false choices inputs result). Qed.
Theorem mtval_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_56_31 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope true choices inputs result).
Proof. exact (run_iff true choices inputs result). Qed.

(* A later reset or any genuinely selected write closes this suffix. *)
Definition selected_address x:=
 reset x=false /\ active x 77895%num=true /\
 (active x 77999%num || ~~ active x 78022%num)=true /\
 active x 78813%num=true.
Definition address x:=CSRPortDecode.CSRPortDecode.run_binop Bcat 25 39 (Store.acc 78827%num x) (Store.acc 78821%num x).
Lemma selected x: selected_address x -> issued true x=Some (Fault (address x)).
Proof.
 move=> [R0 [T [F0 A]]].
 change (mtval_issue x=Some (Fault (address x))).
 rewrite /mtval_issue /choose R0 T A.
 case E:(active x 77999%num); first reflexivity.
 rewrite E in F0. have Clear:active x 78022%num=false by move: F0; case: (active x 78022%num).
 by rewrite Clear.
Qed.
Definition last_address stores x:=
 exists newer older, behead (behead stores) = List.app newer (x::older) /\
 List.Forall (fun t=>reset t=false /\ issued true t=None) newer /\ selected_address x.
Definition last_fault stores word:=
 exists newer older (entry:bool*Store.t), samples_at_output stores=List.app newer (entry::older) /\
 List.Forall (fun t:bool*Store.t=>(t.1 && active t.2 10444%num)=false /\ reported true t.2=None) newer /\
 (entry.1 && active entry.2 10444%num)=false /\ reported true entry.2=Some (Fault word).
Lemma last_bit_d stores x i : last_address stores x ->
 LatestBoolSources.LatestBoolSources.last_source (dport true i) (behead (behead stores))
 (nth false (norm (address x)) i).
Proof.
 move=> [newer [older [Cut [Quiet W]]]].
 exists newer,x,older. split;first exact Cut.
 split.
 - unfold LatestBoolSources.LatestBoolSources.quiet.
   apply List.Forall_forall. move=>t InT.
   have [F0 N]:=proj1 (List.Forall_forall _ _) Quiet t InT.
   by rewrite /dport F0 N.
 by rewrite /dport (proj1 W) (selected x W).
Qed.
Lemma last_bit_r stores word i : last_fault stores word ->
 LatestBoolSources.LatestBoolSources.last_source (rport true i) (samples_at_output stores)
 (nth false (norm word) i).
Proof.
 move=> [newer [older [entry [Cut [Quiet [R0 W]]]]]].
 exists newer,entry,older. split;first exact Cut.
 split.
 - unfold LatestBoolSources.LatestBoolSources.quiet.
   apply List.Forall_forall. move=>t InT.
   have [F0 N]:=proj1 (List.Forall_forall _ _) Quiet t InT.
   by rewrite /rport F0 N.
 by rewrite /rport R0 W.
Qed.
Theorem final_sources stores x word :
 last_address stores x -> last_fault stores word ->
 (preserved true stores <-> norm (address x)=norm word).
Proof.
 move=> D0 R0.
 have Dt:core true (behead (behead stores))=norm (address x).
 { apply (@eq_from_nth _ false);first by rewrite core_size /norm fit_uint_low size_low.
   move=>i. rewrite core_size=>Bound.
   rewrite (dut_bit _ _ _ Bound).
   exact (LatestBoolSources.LatestBoolSources.latest_source _ _ _ _ (last_bit_d _ _ i D0)). }
 have Rt:visible true stores=norm word.
 { apply (@eq_from_nth _ false);first by rewrite visible_size /norm fit_uint_low size_low.
   move=>i. rewrite visible_size=>Bound.
   rewrite (ref_output _ _ _ Bound).
   exact (LatestBoolSources.LatestBoolSources.latest_source _ _ _ _ (last_bit_r _ _ i R0)). }
 rewrite -Dt -Rt. exact (whole _ _).
Qed.
End RFJointValueLedger.
Module RFJointValueAddress.
Import LoRunPrefixSamples.LoRunPrefixSamples CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData RFJointValueLedger CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes
 ForwardNodes.CSRRead CheckerWiring RFJointBits.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary R.eval_module.
(* The TVAL write samples the LSU sum even when misalignment prevents
   a bus request. No queued transaction is needed for this path. *)
Lemma wiring:
 hit 78821%num (ext 38 0 78830%num) /\
 hit 78829%num (ext 38 38 78821%num) /\
 hit 78828%num (ext 0 0 78829%num) /\
 hit 78827%num (gate (ref 78828%num) (num 25 (ones 25)) (num 25 (zeros 25))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma take_bit b:size b= 1 -> extract 0 0 b=b.
Proof. move=> Len. rewrite -(@low_as_extract 1 _ Logic.eq_refl). by rewrite -Len low_size. Qed.

Theorem format {choices ph prev i states} (v:edge_view choices ph prev i states):
 let x:=lane_store v in
 address x=low 64 (low 39 (Store.acc 78830%num x) ++
    MemoryAddressRepresentable.MemoryAddressRepresentable.extension (low 39 (Store.acc 78830%num x))).
Proof.
 move=>x. have Snap:=RFStorage.snapshot v.
 have [K [B [A M]]]:=wiring.
 have L:=RFJointBits.raw Snap _ _ _ _ K.
 have G:=RFJointBits.slice Snap _ _ _ _ _ _ B L.
 have D:=RFJointBits.slice Snap _ _ _ _ _ _ A G.
 have H:=RFJointBits.extend Snap _ _ _ _ _ M D.
 have Low:=proj1 (proj2 L). have High:=proj1 (proj2 H).
 have One:=take_bit _ (proj2 (proj2 G)).
 rewrite One in High.

 rewrite /address /x /lane_store Low High -(@low_as_extract 39 _ Logic.eq_refl).
 unfold RFJointBits.sign, MemoryAddressRepresentable.MemoryAddressRepresentable.extension.
 case:(is_zero _); apply (fit_uint_low 64).
Qed.
Definition fits (x:Store.t) word:=
 low 39 (Store.acc 78830%num x)=low 39 (norm word) /\
 high 25 (norm word)=MemoryAddressRepresentable.MemoryAddressRepresentable.extension (norm word).
Theorem exact_bits {choices ph prev i states} (v:edge_view choices ph prev i states) word:
 (norm (address (lane_store v))=norm word <-> fits (lane_store v) word).
Proof.
 rewrite (format v) /fits.
 have Wide:size (norm word)=64 by rewrite /norm fit_uint_low size_low.
 have N:forall y,norm (low 64 y)=low 64 y.
 { move=> y. by rewrite /norm fit_uint_low low_low. }
 rewrite N.
 split.
 - move=> Eq.
   have Low:low 39 (Store.acc 78830%num (lane_store v))=low 39 (norm word).
   { rewrite -Eq (low_low _ (Logic.eq_refl true:39<=64)).
     by rewrite (@low_size_cat 39 _ _ (size_low _ _)). }
   split;first exact Low. rewrite Low in Eq.
   exact (proj2 (proj1 (MemoryAddressRepresentable.MemoryAddressRepresentable.exact_format _) Eq)).
 move=> [Low Upper]. rewrite Low.
 exact (proj2 (MemoryAddressRepresentable.MemoryAddressRepresentable.exact_format _) (conj Wide Upper)).
Qed.
Theorem terminal {choices ph prev i edge_states} (v:edge_view choices ph prev i edge_states)
 inputs result initial stores st word :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some st ->
 CheckerRows.CheckerRows.enabled (line true) choices (R.observation_phase inputs) st ->
 last_address stores (lane_store v) -> last_fault stores word ->
 (lo_assert_backend_wbu_checker_checker_assert_56_31 choices (R.observation_phase inputs) (C.final_state result)
  <-> fits (lane_store v) word).
Proof.
 move=> Run Init Log Root On D0 R0.
 have [t [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have T:=local_iff initial Init t te Snap true stores Log.
 split.
 - move=> Check.
   exact (proj1 (exact_bits v word) (proj1 (final_sources _ _ _ D0 R0) (proj1 T Check On))).
 move=> Match. apply (proj2 T). move=>_.
 exact (proj2 (final_sources _ _ _ D0 R0) (proj2 (exact_bits v word) Match)).
Qed.
End RFJointValueAddress.

Definition value_visible_audit :=
 (@RFJointValuePaths.stval_output,
  @RFJointValuePaths.mtval_output,
  @RFJointValueLedger.stval_carry,
  @RFJointValueLedger.stval_step,
  @RFJointValueLedger.mtval_carry,
  @RFJointValueLedger.mtval_step,
  @RFJointValueLedger.history,
  @RFJointValueLedger.dut_bit,
  @RFJointValueLedger.ref_bit,
  @RFJointValueLedger.ref_output,
  @RFJointValueLedger.whole,
  @RFJointValueLedger.ready,
  @RFJointValueLedger.local_iff,
  @RFJointValueLedger.run_iff,
  @RFJointValueLedger.stval_iff,
  @RFJointValueLedger.mtval_iff,
  @RFJointValueLedger.selected,
  @RFJointValueLedger.last_bit_d,
  @RFJointValueLedger.last_bit_r,
  @RFJointValueLedger.final_sources,
  @RFJointValueAddress.wiring,
  @RFJointValueAddress.format,
  @RFJointValueAddress.exact_bits,
  @RFJointValueAddress.terminal).
Print Assumptions value_visible_audit.
