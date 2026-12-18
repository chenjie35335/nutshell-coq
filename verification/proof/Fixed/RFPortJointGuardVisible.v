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
From NutFixed Require RFPortJointIRQVisible.
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources
 CSRPortGuardIntent CSRPortGuardPolicy CSRPortStatusPolicy CSRPortTrapLogic CSRPortReserved CSRPortArithmetic
 CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

(* Independent read and update paths taken from the two certified
   physical chains in CSRPortGuardEdges. Split the operands before the
   historical alignment used by GroupWrites. *)
Module RFJointGuardPaths.
Import CSRPortGuardWriteCones CSRPortGuardEdges.GroupWrites
 CSRPortTrapLogic.CSRPortTrapLogic CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma mepc_output choices phase te s :
 equations choices phase te s mepc_slice -> widths te mepc_widths ->
 TE.vtyp 76583%num te=Fuint 64 -> TE.vtyp 76584%num te=Fuint 64 ->
 TE.vtyp 11503%num te=Fuint 64 ->
 Store.acc 76583%num s=norm (Store.acc 76583%num s) ->
 Store.acc 76584%num s=norm (Store.acc 76584%num s) ->
 Store.acc 11503%num s=norm (Store.acc 11503%num s) ->
 active s 10430%num=false ->
 Store.acc 9889%num s=Store.acc 76584%num s /\
 Store.acc 10529%num s=norm (resolve (mepc_write s) (Store.acc 11503%num s)) /\
 Store.acc 20529%num s=Store.acc 11503%num s /\
 wire te s 12053%num (zeros 64) /\
 wire te s 12052%num (resolve (mepc_write s) (Store.acc 11503%num s)) /\
 wire te s 76688%num (resolve (priority s 79042%num 79041%num) (Store.acc 76583%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76571:wire te s 76583%num (Store.acc 76583%num s):=conj Tv V.
 have H76572:wire te s 76584%num (Store.acc 76584%num s):=conj Td D.
 have H11503:wire te s 11503%num (Store.acc 11503%num s):=conj Tr R.
 destruct T as [T9889 T].
 destruct T as [T9506 T].
 destruct T as [T8140 T].
 destruct T as [T8837 T].
 destruct T as [T76331 T].
 destruct T as [T10529 T].
 destruct T as [T12572 T].
 destruct T as [T45151 T].
 destruct T as [T45157 T].
 destruct T as [T45162 T].
 destruct T as [T45168 T].
 destruct T as [T45174 T].
 destruct T as [T45178 T].
 destruct T as [T11504 T].
 destruct T as [T19147 T].
 destruct T as [T10379 T].
 destruct T as [T79029 T].
 destruct T as [T77997 T].
 destruct E as [E76902 E].
 destruct E as [E76331 E].
 destruct E as [E8837 E].
 destruct E as [E8139 E].
 destruct E as [E8140 E].
 destruct E as [E9505 E].
 destruct E as [E9506 E].
 destruct E as [E9889 E].
 destruct E as [E45151 E].
 destruct E as [E45157 E].
 destruct E as [E45162 E].
 destruct E as [E45168 E].
 destruct E as [E45174 E].
 destruct E as [E45178 E].
 destruct E as [E11504 E].
 destruct E as [E20529 E].
 destruct E as [E45177 E].
 destruct E as [E45176 E].
 destruct E as [E45175 E].
 destruct E as [E45169 E].
 destruct E as [E45173 E].
 destruct E as [E45172 E].
 destruct E as [E45171 E].
 destruct E as [E45170 E].
 destruct E as [E45163 E].
 destruct E as [E45167 E].
 destruct E as [E45166 E].
 destruct E as [E45165 E].
 destruct E as [E45164 E].
 destruct E as [E45158 E].
 destruct E as [E45161 E].
 destruct E as [E45160 E].
 destruct E as [E45159 E].
 destruct E as [E45152 E].
 destruct E as [E45156 E].
 destruct E as [E45155 E].
 destruct E as [E45154 E].
 destruct E as [E45153 E].
 destruct E as [E45146 E].
 destruct E as [E45150 E].
 destruct E as [E45149 E].
 destruct E as [E45148 E].
 destruct E as [E45147 E].
 destruct E as [E45136 E].
 destruct E as [E19147 E].
 destruct E as [E45139 E].
 destruct E as [E45138 E].
 destruct E as [E45137 E].
 destruct E as [E45135 E].
 destruct E as [E45134 E].
 destruct E as [E13755 E].
 destruct E as [E12572 E].
 destruct E as [E10529 E].
 destruct E as [E10002 E].
 destruct E as [E13468 E].
 destruct E as [E13467 E].
 destruct E as [E12053 E].
 destruct E as [E10379 E].
 destruct E as [E12052 E].
 destruct E as [E79029 E].
 destruct E as [E77886 E].
 destruct E as [E77997 E].
 destruct E as [E77887 E].
 destruct E as [E76676 E].
 have H76902 := alias choices phase te s (76914%num) (76584%num) _ E76902 H76572.
 have H76331 := connect choices phase te s (76343%num) (76914%num) _ E76331 T76331 H76902.
 have H8837 := connect choices phase te s (8837%num) (76343%num) _ E8837 T8837 H76331.
 have H8139 := alias choices phase te s (8139%num) (8837%num) _ E8139 H8837.
 have H8140 := connect choices phase te s (8140%num) (8139%num) _ E8140 T8140 H8139.
 have H9505 := alias choices phase te s (9505%num) (8140%num) _ E9505 H8140.
 have H9506 := connect choices phase te s (9506%num) (9505%num) _ E9506 T9506 H9505.
 have H9889 := connect choices phase te s (9889%num) (9506%num) _ E9889 T9889 H9506.
 have H45151 := leaf choices phase te s (45151%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45206%num)) (@Eref VarOrder.T (45205%num))) E45151 T45151.
 have H45157 := leaf choices phase te s (45157%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45201%num)) (@Eref VarOrder.T (45200%num))) E45157 T45157.
 have H45162 := leaf choices phase te s (45162%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45196%num)) (@Eref VarOrder.T (45195%num))) E45162 T45162.
 have H45168 := leaf choices phase te s (45168%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45191%num)) (@Eref VarOrder.T (45190%num))) E45168 T45168.
 have H45174 := leaf choices phase te s (45174%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45186%num)) (@Eref VarOrder.T (45185%num))) E45174 T45174.
 have H45178 := leaf choices phase te s (45178%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45180%num)) (@Eref VarOrder.T (45179%num))) E45178 T45178.
 have H11504 := connect choices phase te s (11504%num) (11503%num) _ E11504 T11504 H11503.
 have H20529 := alias choices phase te s (20529%num) (11504%num) _ E20529 H11504.
 pose e45177 := choose s (41415%num) (Some (Store.acc (45178%num) s)) None.
 have H45177 := branch choices phase te s (45177%num) (41415%num) (45178%num) (20529%num) (Some (Store.acc (45178%num) s)) None (Store.acc 11503%num s) E45177 H45178 H20529.
 pose e45176 := choose s (30706%num) e45177 None.
 have H45176 := branch choices phase te s (45176%num) (30706%num) (45177%num) (20529%num) e45177 None (Store.acc 11503%num s) E45176 H45177 H20529.
 pose e45175 := choose s (30666%num) e45176 None.
 have H45175 := branch choices phase te s (45175%num) (30666%num) (45176%num) (20529%num) e45176 None (Store.acc 11503%num s) E45175 H45176 H20529.
 pose e45169 := choose s (30588%num) e45175 None.
 have H45169 := branch choices phase te s (45169%num) (30588%num) (45175%num) (20529%num) e45175 None (Store.acc 11503%num s) E45169 H45175 H20529.
 pose e45173 := choose s (29306%num) (Some (Store.acc (45174%num) s)) e45169.
 have H45173 := branch choices phase te s (45173%num) (29306%num) (45174%num) (45169%num) (Some (Store.acc (45174%num) s)) e45169 (Store.acc 11503%num s) E45173 H45174 H45169.
 pose e45172 := choose s (28545%num) e45173 e45169.
 have H45172 := branch choices phase te s (45172%num) (28545%num) (45173%num) (45169%num) e45173 e45169 (Store.acc 11503%num s) E45172 H45173 H45169.
 pose e45171 := choose s (28538%num) e45172 e45169.
 have H45171 := branch choices phase te s (45171%num) (28538%num) (45172%num) (45169%num) e45172 e45169 (Store.acc 11503%num s) E45171 H45172 H45169.
 pose e45170 := choose s (28500%num) e45171 e45169.
 have H45170 := branch choices phase te s (45170%num) (28500%num) (45171%num) (45169%num) e45171 e45169 (Store.acc 11503%num s) E45170 H45171 H45169.
 pose e45163 := choose s (28418%num) e45170 e45169.
 have H45163 := branch choices phase te s (45163%num) (28418%num) (45170%num) (45169%num) e45170 e45169 (Store.acc 11503%num s) E45163 H45170 H45169.
 pose e45167 := choose s (27136%num) (Some (Store.acc (45168%num) s)) e45163.
 have H45167 := branch choices phase te s (45167%num) (27136%num) (45168%num) (45163%num) (Some (Store.acc (45168%num) s)) e45163 (Store.acc 11503%num s) E45167 H45168 H45163.
 pose e45166 := choose s (26375%num) e45167 e45163.
 have H45166 := branch choices phase te s (45166%num) (26375%num) (45167%num) (45163%num) e45167 e45163 (Store.acc 11503%num s) E45166 H45167 H45163.
 pose e45165 := choose s (26368%num) e45166 e45163.
 have H45165 := branch choices phase te s (45165%num) (26368%num) (45166%num) (45163%num) e45166 e45163 (Store.acc 11503%num s) E45165 H45166 H45163.
 pose e45164 := choose s (26329%num) e45165 e45163.
 have H45164 := branch choices phase te s (45164%num) (26329%num) (45165%num) (45163%num) e45165 e45163 (Store.acc 11503%num s) E45164 H45165 H45163.
 pose e45158 := choose s (26247%num) e45164 e45163.
 have H45158 := branch choices phase te s (45158%num) (26247%num) (45164%num) (45163%num) e45164 e45163 (Store.acc 11503%num s) E45158 H45164 H45163.
 pose e45161 := choose s (24931%num) (Some (Store.acc (45162%num) s)) e45158.
 have H45161 := branch choices phase te s (45161%num) (24931%num) (45162%num) (45158%num) (Some (Store.acc (45162%num) s)) e45158 (Store.acc 11503%num s) E45161 H45162 H45158.
 pose e45160 := choose s (24168%num) e45161 e45158.
 have H45160 := branch choices phase te s (45160%num) (24168%num) (45161%num) (45158%num) e45161 e45158 (Store.acc 11503%num s) E45160 H45161 H45158.
 pose e45159 := choose s (24129%num) e45160 e45158.
 have H45159 := branch choices phase te s (45159%num) (24129%num) (45160%num) (45158%num) e45160 e45158 (Store.acc 11503%num s) E45159 H45160 H45158.
 pose e45152 := choose s (24051%num) e45159 e45158.
 have H45152 := branch choices phase te s (45152%num) (24051%num) (45159%num) (45158%num) e45159 e45158 (Store.acc 11503%num s) E45152 H45159 H45158.
 pose e45156 := choose s (22769%num) (Some (Store.acc (45157%num) s)) e45152.
 have H45156 := branch choices phase te s (45156%num) (22769%num) (45157%num) (45152%num) (Some (Store.acc (45157%num) s)) e45152 (Store.acc 11503%num s) E45156 H45157 H45152.
 pose e45155 := choose s (22008%num) e45156 e45152.
 have H45155 := branch choices phase te s (45155%num) (22008%num) (45156%num) (45152%num) e45156 e45152 (Store.acc 11503%num s) E45155 H45156 H45152.
 pose e45154 := choose s (22003%num) e45155 e45152.
 have H45154 := branch choices phase te s (45154%num) (22003%num) (45155%num) (45152%num) e45155 e45152 (Store.acc 11503%num s) E45154 H45155 H45152.
 pose e45153 := choose s (21965%num) e45154 e45152.
 have H45153 := branch choices phase te s (45153%num) (21965%num) (45154%num) (45152%num) e45154 e45152 (Store.acc 11503%num s) E45153 H45154 H45152.
 pose e45146 := choose s (21887%num) e45153 e45152.
 have H45146 := branch choices phase te s (45146%num) (21887%num) (45153%num) (45152%num) e45153 e45152 (Store.acc 11503%num s) E45146 H45153 H45152.
 pose e45150 := choose s (20437%num) (Some (Store.acc (45151%num) s)) e45146.
 have H45150 := branch choices phase te s (45150%num) (20437%num) (45151%num) (45146%num) (Some (Store.acc (45151%num) s)) e45146 (Store.acc 11503%num s) E45150 H45151 H45146.
 pose e45149 := choose s (19676%num) e45150 e45146.
 have H45149 := branch choices phase te s (45149%num) (19676%num) (45150%num) (45146%num) e45150 e45146 (Store.acc 11503%num s) E45149 H45150 H45146.
 pose e45148 := choose s (19670%num) e45149 e45146.
 have H45148 := branch choices phase te s (45148%num) (19670%num) (45149%num) (45146%num) e45149 e45146 (Store.acc 11503%num s) E45148 H45149 H45146.
 pose e45147 := choose s (19631%num) e45148 e45146.
 have H45147 := branch choices phase te s (45147%num) (19631%num) (45148%num) (45146%num) e45148 e45146 (Store.acc 11503%num s) E45147 H45148 H45146.
 pose e45136 := choose s (19553%num) e45147 e45146.
 have H45136 := branch choices phase te s (45136%num) (19553%num) (45147%num) (45146%num) e45147 e45146 (Store.acc 11503%num s) E45136 H45147 H45146.
 have H19147 := leaf choices phase te s (19147%num) (@Eref VarOrder.T (11602%num)) E19147 T19147.
 pose e45139 := choose s (19334%num) (Some (Store.acc (19147%num) s)) e45136.
 have H45139 := branch choices phase te s (45139%num) (19334%num) (19147%num) (45136%num) (Some (Store.acc (19147%num) s)) e45136 (Store.acc 11503%num s) E45139 H19147 H45136.
 pose e45138 := choose s (19328%num) (Some (Store.acc (19147%num) s)) e45139.
 have H45138 := branch choices phase te s (45138%num) (19328%num) (19147%num) (45139%num) (Some (Store.acc (19147%num) s)) e45139 (Store.acc 11503%num s) E45138 H19147 H45139.
 pose e45137 := choose s (19320%num) e45136 e45138.
 have H45137 := branch choices phase te s (45137%num) (19320%num) (45136%num) (45138%num) e45136 e45138 (Store.acc 11503%num s) E45137 H45136 H45138.
 pose e45135 := choose s (19315%num) e45137 e45136.
 have H45135 := branch choices phase te s (45135%num) (19315%num) (45137%num) (45136%num) e45137 e45136 (Store.acc 11503%num s) E45135 H45137 H45136.
 pose e45134 := choose s (11610%num) e45135 None.
 have H45134 := branch choices phase te s (45134%num) (11610%num) (45135%num) (20529%num) e45135 None (Store.acc 11503%num s) E45134 H45135 H20529.
 change (wire te s (45134%num) (resolve (mepc_write s) (Store.acc 11503%num s))) in H45134.
 have H13755 := alias choices phase te s (13755%num) (45134%num) _ E13755 H45134.
 have H12572 := connect choices phase te s (12572%num) (13755%num) _ E12572 T12572 H13755.
 have H10529 := connect choices phase te s (10529%num) (12572%num) _ E10529 T10529 H12572.
 have H13468 : wire te s (13468%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13468%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13468 Logic.eq_refl.
 have H13467 := alias choices phase te s (13467%num) (13468%num) _ E13467 H13468.
 have H12053 := alias choices phase te s (12053%num) (13467%num) _ E12053 H13467.
 have H10379 := connect choices phase te s (10379%num) (9889%num) _ E10379 T10379 H9889.
 have H12052 := select choices phase te s (12052%num) (10430%num) (10379%num) (12572%num) _ _ E12052 H10379 H12572.
 have H79029 := leaf choices phase te s (79041%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79044%num)) (@Eref VarOrder.T (79043%num))) E79029 T79029.
 have H77886 := select choices phase te s (77898%num) (79042%num) (79041%num) (76583%num) _ _ E77886 H79029 H76571.
 have H77997 := leaf choices phase te s (78009%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78023%num)) (@Eref VarOrder.T (76034%num))) E77997 T77997.
 have H77887 := select choices phase te s (77899%num) (77999%num) (77898%num) (78009%num) _ _ E77887 H77886 H77997.
 have H76676 := select choices phase te s (76688%num) (77895%num) (77899%num) (77898%num) _ _ E76676 H77887 H77886.
 split;first exact (Logic.eq_trans (proj2 H9889) (Logic.eq_sym D)).
 split;first exact (proj2 H10529).
 split;first exact (Logic.eq_trans (proj2 H20529) (Logic.eq_sym R)).
 split;first exact H12053. split.
 - destruct H12052 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 { change (wire te s (76688%num) (resolve (choose s (77895%num) (choose s (77999%num) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None) (Some (Store.acc (78009%num) s))) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None)) (Store.acc (76583%num) s))).
   rewrite !distribute.
   exact H76676. }


Qed.
Lemma mtvec_output choices phase te s :
 equations choices phase te s mtvec_slice -> widths te mtvec_widths ->
 TE.vtyp 76595%num te=Fuint 64 -> TE.vtyp 76596%num te=Fuint 64 ->
 TE.vtyp 11513%num te=Fuint 64 ->
 Store.acc 76595%num s=norm (Store.acc 76595%num s) ->
 Store.acc 76596%num s=norm (Store.acc 76596%num s) ->
 Store.acc 11513%num s=norm (Store.acc 11513%num s) ->
 active s 10430%num=false ->
 Store.acc 9894%num s=Store.acc 76596%num s /\
 Store.acc 10539%num s=norm (resolve (mtvec_write s) (Store.acc 11513%num s)) /\
 Store.acc 19340%num s=Store.acc 11513%num s /\
 wire te s 12063%num (zeros 64) /\
 wire te s 12062%num (resolve (mtvec_write s) (Store.acc 11513%num s)) /\
 wire te s 76692%num (resolve (priority s 79154%num 79153%num) (Store.acc 76595%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76583:wire te s 76595%num (Store.acc 76595%num s):=conj Tv V.
 have H76584:wire te s 76596%num (Store.acc 76596%num s):=conj Td D.
 have H11513:wire te s 11513%num (Store.acc 11513%num s):=conj Tr R.
 destruct T as [T9894 T].
 destruct T as [T9516 T].
 destruct T as [T8150 T].
 destruct T as [T8842 T].
 destruct T as [T76336 T].
 destruct T as [T10539 T].
 destruct T as [T12579 T].
 destruct T as [T41499 T].
 destruct T as [T41505 T].
 destruct T as [T41510 T].
 destruct T as [T41516 T].
 destruct T as [T41522 T].
 destruct T as [T41543 T].
 destruct T as [T11514 T].
 destruct T as [T10384 T].
 destruct T as [T79141 T].
 destruct E as [E76907 E].
 destruct E as [E76336 E].
 destruct E as [E8842 E].
 destruct E as [E8149 E].
 destruct E as [E8150 E].
 destruct E as [E9515 E].
 destruct E as [E9516 E].
 destruct E as [E9894 E].
 destruct E as [E41499 E].
 destruct E as [E41505 E].
 destruct E as [E41510 E].
 destruct E as [E41516 E].
 destruct E as [E41522 E].
 destruct E as [E41543 E].
 destruct E as [E11514 E].
 destruct E as [E19340 E].
 destruct E as [E41525 E].
 destruct E as [E41524 E].
 destruct E as [E41523 E].
 destruct E as [E41517 E].
 destruct E as [E41521 E].
 destruct E as [E41520 E].
 destruct E as [E41519 E].
 destruct E as [E41518 E].
 destruct E as [E41511 E].
 destruct E as [E41515 E].
 destruct E as [E41514 E].
 destruct E as [E41513 E].
 destruct E as [E41512 E].
 destruct E as [E41506 E].
 destruct E as [E41509 E].
 destruct E as [E41508 E].
 destruct E as [E41507 E].
 destruct E as [E41500 E].
 destruct E as [E41504 E].
 destruct E as [E41503 E].
 destruct E as [E41502 E].
 destruct E as [E41501 E].
 destruct E as [E41494 E].
 destruct E as [E41498 E].
 destruct E as [E41497 E].
 destruct E as [E41496 E].
 destruct E as [E41495 E].
 destruct E as [E41493 E].
 destruct E as [E41492 E].
 destruct E as [E13760 E].
 destruct E as [E12579 E].
 destruct E as [E10539 E].
 destruct E as [E10010 E].
 destruct E as [E13478 E].
 destruct E as [E13477 E].
 destruct E as [E12063 E].
 destruct E as [E10384 E].
 destruct E as [E12062 E].
 destruct E as [E79141 E].
 destruct E as [E76680 E].
 have H76907 := alias choices phase te s (76919%num) (76596%num) _ E76907 H76584.
 have H76336 := connect choices phase te s (76348%num) (76919%num) _ E76336 T76336 H76907.
 have H8842 := connect choices phase te s (8842%num) (76348%num) _ E8842 T8842 H76336.
 have H8149 := alias choices phase te s (8149%num) (8842%num) _ E8149 H8842.
 have H8150 := connect choices phase te s (8150%num) (8149%num) _ E8150 T8150 H8149.
 have H9515 := alias choices phase te s (9515%num) (8150%num) _ E9515 H8150.
 have H9516 := connect choices phase te s (9516%num) (9515%num) _ E9516 T9516 H9515.
 have H9894 := connect choices phase te s (9894%num) (9516%num) _ E9894 T9894 H9516.
 have H41499 := leaf choices phase te s (41499%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41539%num)) (@Eref VarOrder.T (41538%num))) E41499 T41499.
 have H41505 := leaf choices phase te s (41505%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41536%num)) (@Eref VarOrder.T (41535%num))) E41505 T41505.
 have H41510 := leaf choices phase te s (41510%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41533%num)) (@Eref VarOrder.T (41532%num))) E41510 T41510.
 have H41516 := leaf choices phase te s (41516%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41530%num)) (@Eref VarOrder.T (41529%num))) E41516 T41516.
 have H41522 := leaf choices phase te s (41522%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41527%num)) (@Eref VarOrder.T (41526%num))) E41522 T41522.
 have H41543 := leaf choices phase te s (41543%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41545%num)) (@Eref VarOrder.T (41544%num))) E41543 T41543.
 have H11514 := connect choices phase te s (11514%num) (11513%num) _ E11514 T11514 H11513.
 have H19340 := alias choices phase te s (19340%num) (11514%num) _ E19340 H11514.
 pose e41525 := choose s (41491%num) (Some (Store.acc (41543%num) s)) None.
 have H41525 := branch choices phase te s (41525%num) (41491%num) (41543%num) (19340%num) (Some (Store.acc (41543%num) s)) None (Store.acc 11513%num s) E41525 H41543 H19340.
 pose e41524 := choose s (30706%num) e41525 None.
 have H41524 := branch choices phase te s (41524%num) (30706%num) (41525%num) (19340%num) e41525 None (Store.acc 11513%num s) E41524 H41525 H19340.
 pose e41523 := choose s (30666%num) e41524 None.
 have H41523 := branch choices phase te s (41523%num) (30666%num) (41524%num) (19340%num) e41524 None (Store.acc 11513%num s) E41523 H41524 H19340.
 pose e41517 := choose s (30588%num) e41523 None.
 have H41517 := branch choices phase te s (41517%num) (30588%num) (41523%num) (19340%num) e41523 None (Store.acc 11513%num s) E41517 H41523 H19340.
 pose e41521 := choose s (29316%num) (Some (Store.acc (41522%num) s)) e41517.
 have H41521 := branch choices phase te s (41521%num) (29316%num) (41522%num) (41517%num) (Some (Store.acc (41522%num) s)) e41517 (Store.acc 11513%num s) E41521 H41522 H41517.
 pose e41520 := choose s (28545%num) e41521 e41517.
 have H41520 := branch choices phase te s (41520%num) (28545%num) (41521%num) (41517%num) e41521 e41517 (Store.acc 11513%num s) E41520 H41521 H41517.
 pose e41519 := choose s (28538%num) e41520 e41517.
 have H41519 := branch choices phase te s (41519%num) (28538%num) (41520%num) (41517%num) e41520 e41517 (Store.acc 11513%num s) E41519 H41520 H41517.
 pose e41518 := choose s (28500%num) e41519 e41517.
 have H41518 := branch choices phase te s (41518%num) (28500%num) (41519%num) (41517%num) e41519 e41517 (Store.acc 11513%num s) E41518 H41519 H41517.
 pose e41511 := choose s (28418%num) e41518 e41517.
 have H41511 := branch choices phase te s (41511%num) (28418%num) (41518%num) (41517%num) e41518 e41517 (Store.acc 11513%num s) E41511 H41518 H41517.
 pose e41515 := choose s (27146%num) (Some (Store.acc (41516%num) s)) e41511.
 have H41515 := branch choices phase te s (41515%num) (27146%num) (41516%num) (41511%num) (Some (Store.acc (41516%num) s)) e41511 (Store.acc 11513%num s) E41515 H41516 H41511.
 pose e41514 := choose s (26375%num) e41515 e41511.
 have H41514 := branch choices phase te s (41514%num) (26375%num) (41515%num) (41511%num) e41515 e41511 (Store.acc 11513%num s) E41514 H41515 H41511.
 pose e41513 := choose s (26368%num) e41514 e41511.
 have H41513 := branch choices phase te s (41513%num) (26368%num) (41514%num) (41511%num) e41514 e41511 (Store.acc 11513%num s) E41513 H41514 H41511.
 pose e41512 := choose s (26329%num) e41513 e41511.
 have H41512 := branch choices phase te s (41512%num) (26329%num) (41513%num) (41511%num) e41513 e41511 (Store.acc 11513%num s) E41512 H41513 H41511.
 pose e41506 := choose s (26247%num) e41512 e41511.
 have H41506 := branch choices phase te s (41506%num) (26247%num) (41512%num) (41511%num) e41512 e41511 (Store.acc 11513%num s) E41506 H41512 H41511.
 pose e41509 := choose s (24941%num) (Some (Store.acc (41510%num) s)) e41506.
 have H41509 := branch choices phase te s (41509%num) (24941%num) (41510%num) (41506%num) (Some (Store.acc (41510%num) s)) e41506 (Store.acc 11513%num s) E41509 H41510 H41506.
 pose e41508 := choose s (24168%num) e41509 e41506.
 have H41508 := branch choices phase te s (41508%num) (24168%num) (41509%num) (41506%num) e41509 e41506 (Store.acc 11513%num s) E41508 H41509 H41506.
 pose e41507 := choose s (24129%num) e41508 e41506.
 have H41507 := branch choices phase te s (41507%num) (24129%num) (41508%num) (41506%num) e41508 e41506 (Store.acc 11513%num s) E41507 H41508 H41506.
 pose e41500 := choose s (24051%num) e41507 e41506.
 have H41500 := branch choices phase te s (41500%num) (24051%num) (41507%num) (41506%num) e41507 e41506 (Store.acc 11513%num s) E41500 H41507 H41506.
 pose e41504 := choose s (22779%num) (Some (Store.acc (41505%num) s)) e41500.
 have H41504 := branch choices phase te s (41504%num) (22779%num) (41505%num) (41500%num) (Some (Store.acc (41505%num) s)) e41500 (Store.acc 11513%num s) E41504 H41505 H41500.
 pose e41503 := choose s (22008%num) e41504 e41500.
 have H41503 := branch choices phase te s (41503%num) (22008%num) (41504%num) (41500%num) e41504 e41500 (Store.acc 11513%num s) E41503 H41504 H41500.
 pose e41502 := choose s (22003%num) e41503 e41500.
 have H41502 := branch choices phase te s (41502%num) (22003%num) (41503%num) (41500%num) e41503 e41500 (Store.acc 11513%num s) E41502 H41503 H41500.
 pose e41501 := choose s (21965%num) e41502 e41500.
 have H41501 := branch choices phase te s (41501%num) (21965%num) (41502%num) (41500%num) e41502 e41500 (Store.acc 11513%num s) E41501 H41502 H41500.
 pose e41494 := choose s (21887%num) e41501 e41500.
 have H41494 := branch choices phase te s (41494%num) (21887%num) (41501%num) (41500%num) e41501 e41500 (Store.acc 11513%num s) E41494 H41501 H41500.
 pose e41498 := choose s (20447%num) (Some (Store.acc (41499%num) s)) e41494.
 have H41498 := branch choices phase te s (41498%num) (20447%num) (41499%num) (41494%num) (Some (Store.acc (41499%num) s)) e41494 (Store.acc 11513%num s) E41498 H41499 H41494.
 pose e41497 := choose s (19676%num) e41498 e41494.
 have H41497 := branch choices phase te s (41497%num) (19676%num) (41498%num) (41494%num) e41498 e41494 (Store.acc 11513%num s) E41497 H41498 H41494.
 pose e41496 := choose s (19670%num) e41497 e41494.
 have H41496 := branch choices phase te s (41496%num) (19670%num) (41497%num) (41494%num) e41497 e41494 (Store.acc 11513%num s) E41496 H41497 H41494.
 pose e41495 := choose s (19631%num) e41496 e41494.
 have H41495 := branch choices phase te s (41495%num) (19631%num) (41496%num) (41494%num) e41496 e41494 (Store.acc 11513%num s) E41495 H41496 H41494.
 pose e41493 := choose s (19553%num) e41495 e41494.
 have H41493 := branch choices phase te s (41493%num) (19553%num) (41495%num) (41494%num) e41495 e41494 (Store.acc 11513%num s) E41493 H41495 H41494.
 pose e41492 := choose s (11610%num) e41493 None.
 have H41492 := branch choices phase te s (41492%num) (11610%num) (41493%num) (19340%num) e41493 None (Store.acc 11513%num s) E41492 H41493 H19340.
 change (wire te s (41492%num) (resolve (mtvec_write s) (Store.acc 11513%num s))) in H41492.
 have H13760 := alias choices phase te s (13760%num) (41492%num) _ E13760 H41492.
 have H12579 := connect choices phase te s (12579%num) (13760%num) _ E12579 T12579 H13760.
 have H10539 := connect choices phase te s (10539%num) (12579%num) _ E10539 T10539 H12579.
 have H13478 : wire te s (13478%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13478%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13478 Logic.eq_refl.
 have H13477 := alias choices phase te s (13477%num) (13478%num) _ E13477 H13478.
 have H12063 := alias choices phase te s (12063%num) (13477%num) _ E12063 H13477.
 have H10384 := connect choices phase te s (10384%num) (9894%num) _ E10384 T10384 H9894.
 have H12062 := select choices phase te s (12062%num) (10430%num) (10384%num) (12579%num) _ _ E12062 H10384 H12579.
 have H79141 := leaf choices phase te s (79153%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79156%num)) (@Eref VarOrder.T (79155%num))) E79141 T79141.
 have H76680 := select choices phase te s (76692%num) (79154%num) (79153%num) (76595%num) _ _ E76680 H79141 H76583.
 split;first exact (Logic.eq_trans (proj2 H9894) (Logic.eq_sym D)).
 split;first exact (proj2 H10539).
 split;first exact (Logic.eq_trans (proj2 H19340) (Logic.eq_sym R)).
 split;first exact H12063. split.
 - destruct H12062 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 { change (wire te s (76692%num) (resolve (choose s (77895%num) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None)) (Store.acc (76595%num) s))).
   rewrite !distribute.
   unfold choose. case: (active s (77895%num)); exact H76680. }


Qed.
End RFJointGuardPaths.
Module RFJointGuardLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortGuardBindings CSRPortGuardEdges.GroupWrites CSRPortGuardEdges.CSRPortGuardSilentHistory
 CSRPortTrapLogic.CSRPortTrapLogic CSRPortData.CSRPortData
 CSRPortALU.CSRPortALU CSRPortReserved.CSRPortReserved CSRPortArithmetic.CSRPortArithmetic
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition target (b:bool):=if b then VEC else EPC.
Definition dut (b:bool) := if b then 76595%num else 76583%num.
Definition delay (b:bool) := if b then 76596%num else 76584%num.
Definition physical (b:bool) := if b then 11513%num else 11503%num.
Definition left_wire (b:bool) := if b then 9894%num else 9889%num.
Definition right_wire (b:bool) := if b then 10539%num else 10529%num.
Definition issued (b:bool) := if b then mtvec_issue else mepc_issue.
Definition reported (b:bool) := if b then mtvec_reference else mepc_reference.
Section Replay.
Variable b:bool.
Definition run_op (act:bits -> command -> bits) op prior :=
 norm (resolve (option_map (act prior) op) prior).
Definition execute x prior :=
 if reset x then zeros 64 else run_op (candidate (target b)) (issued b x) prior.
Definition report x prior := run_op (reference (target b)) (reported b x) prior.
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
 CSRPortGuardWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortGuardWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma mepc_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76583%num x=Store.acc 76583%num (C.next_registers old) /\
 Store.acc 76584%num x=Store.acc 76584%num (C.next_registers old) /\
 Store.acc 11503%num x=Store.acc 11503%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76583%num ltac:(by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mepc_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76584%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mepc_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11503%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mepc_spec_binding Curr)).
Qed.
Lemma mepc_step old past :
 C.state_at [::] prev=Some old -> held false past old ->
 held false (x::past) (view_state v) /\ ports false (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mepc_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76583%num x=norm (Store.acc 76583%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76584%num x=norm (Store.acc 76584%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11503%num x=norm (Store.acc 11503%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 _]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Rest]:=widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 _]:=widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Rest.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   RFJointGuardPaths.mepc_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortGuardSources.CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardSources.CSRPortGuardLocal.good (view_root v) in Good.
 have [Ops [En [Pd _]]]:=Good.
 have [IX [IY _]]:=mepc_projection x Ops En.
 change (option_map (candidate EPC (Store.acc 76583%num x)) (mepc_issue x)=issue x 79042%num 79041%num) in IX.
 change (option_map (reference EPC (Store.acc 20529%num x)) (mepc_reference x)=mepc_write x) in IY.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mepc_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mepc_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mepc_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (CSRPortWindow.CSRPortWindow.zero_mux te x 76688%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12053%num 12052%num _ _ Boot RefPort).
 change (Store.acc 76584%num (C.next_registers (view_state v))=norm (Store.acc 76583%num x)) in NextL.
 have Read:Store.acc 10529%num x=report false x (spec false past).
 { rewrite Right R1 /report /run_op /reported /target. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76583%num (C.next_registers (view_state v))=execute false x (core false past)).
   rewrite Dut D0 /execute /run_op /issued /target. cbn beta iota. rewrite IX /issue.
   have Gate: CSRPortWindow.CSRPortWindow.reset x=CSRPortTrapLogic.CSRPortTrapLogic.reset x by reflexivity.
   rewrite Gate. case:(reset x); reflexivity.
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11503%num (C.next_registers (view_state v))=retire false x (spec false past)).
 rewrite Ref R1 /retire /report /run_op /reported /target. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma mtvec_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76595%num x=Store.acc 76595%num (C.next_registers old) /\
 Store.acc 76596%num x=Store.acc 76596%num (C.next_registers old) /\
 Store.acc 11513%num x=Store.acc 11513%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76595%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtvec_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76596%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtvec_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11513%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtvec_spec_binding Curr)).
Qed.
Lemma mtvec_step old past :
 C.state_at [::] prev=Some old -> held true past old ->
 held true (x::past) (view_state v) /\ ports true (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mtvec_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76595%num x=norm (Store.acc 76595%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76596%num x=norm (Store.acc 76596%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11513%num x=norm (Store.acc 11513%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 _]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Rest]:=widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 _]:=widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Rest.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   RFJointGuardPaths.mtvec_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))) DW LW RW No.
 have Good:=CSRPortGuardSources.CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardSources.CSRPortGuardLocal.good (view_root v) in Good.
 have [Ops [En [Pd _]]]:=Good.
 have [IX [IY _]]:=mtvec_projection x Ops Pd.
 change (option_map (candidate VEC (Store.acc 76595%num x)) (mtvec_issue x)=issue x 79154%num 79153%num) in IX.
 change (option_map (reference VEC (Store.acc 19340%num x)) (mtvec_reference x)=mtvec_write x) in IY.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtvec_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtvec_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mtvec_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (CSRPortWindow.CSRPortWindow.zero_mux te x 76692%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12063%num 12062%num _ _ Boot RefPort).
 change (Store.acc 76596%num (C.next_registers (view_state v))=norm (Store.acc 76595%num x)) in NextL.
 have Read:Store.acc 10539%num x=report true x (spec true past).
 { rewrite Right R1 /report /run_op /reported /target. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76595%num (C.next_registers (view_state v))=execute true x (core true past)).
   rewrite Dut D0 /execute /run_op /issued /target. cbn beta iota. rewrite IX /issue.
   have Gate: CSRPortWindow.CSRPortWindow.reset x=CSRPortTrapLogic.CSRPortTrapLogic.reset x by reflexivity.
   rewrite Gate. case:(reset x); reflexivity.
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11513%num (C.next_registers (view_state v))=retire true x (spec true past)).
 rewrite Ref R1 /retire /report /run_op /reported /target. cbn beta iota. rewrite IY.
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
   + exact (proj2 (CSRPortGuardStep.mtvec_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   exact (proj2 (CSRPortGuardStep.mepc_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (mtvec_step v Eval old prior Before).
   exact (mepc_step v Eval old prior Before). }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.

Local Notation nth_low_inside := CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Local Notation update_bit := RFPortJointIRQVisible.RFJointIRQLedger.update_bit.
Local Notation select_bit := RFPortJointIRQVisible.RFJointIRQLedger.select_bit.
Definition mask (b:bool):=if b then vec_mask else epc_mask.
Definition offset (b:bool):=if b then 1 else 0.
Definition local_bit i cmd :=
 Some (nth false (match cmd with Software q=>data q | Trap pc=>pc end) i).
Definition checked_bit b i cmd :=
 match cmd with Software q=>select_bit i (data q) (mask b) (invert (mask b))
 | Trap pc=>Some (nth false pc i) end.
Definition pulse (f:command->option bool) (cmd:option command) :=
 if cmd is Some c then f c else None.
Lemma from_dut b q old i : i<64 ->
 nth false (run_op (candidate (target b)) q old) i=update_bit (pulse (local_bit i) q) (nth false old i).
Proof.
 move=> B. rewrite /run_op /norm fit_uint_low (nth_low_inside _ _ _ B).
 by case:q=>[[op|pc]|];case:b.
Qed.
Lemma from_spec b q old i : i<64 ->
 nth false (run_op (reference (target b)) q old) i=update_bit (pulse (checked_bit b i) q) (nth false old i).
Proof.
 move=> B. rewrite /run_op /norm fit_uint_low (nth_low_inside _ _ _ B).
 case:q=>[[op|pc]|];try reflexivity.
 case:b.
 - exact (RFPortJointIRQVisible.RFJointIRQLedger.overlay vec_mask (data op) old i B).
 exact (RFPortJointIRQVisible.RFJointIRQLedger.overlay epc_mask (data op) old i B).
Qed.
Definition dport b i s:=
 if reset s then Some false else pulse (local_bit i) (issued b s).
Definition rport b i (entry:bool*Store.t) :=
 if entry.1 && active entry.2 10444%num then Some false else pulse (checked_bit b i) (reported b entry.2).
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
 rewrite (from_dut b _ _ _ B) IH. reflexivity.
Qed.
Lemma ref_bit b xs i : i<64 ->
 nth false (spec b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (tagged xs).
Proof.
 move=> B. elim:xs=>[|x xs IH];first exact (reset_zero i).
 change (nth false (retire b x (spec b xs)) i=
   LatestVisibleWrite.latest (rport b i) (fun a=>a) false ((true,x)::tagged xs)).
 have Head:rport b i (true,x)=(if active x 10444%num then Some false else pulse (checked_bit b i) (reported b x)) by reflexivity.
 rewrite /retire. cbn [LatestVisibleWrite.latest]. rewrite Head.
 case:(active x 10444%num);first exact (reset_zero i).
 rewrite /report (from_spec b _ _ _ B) IH. reflexivity.
Qed.
Lemma ref_output b xs i : i<64 ->
 nth false (visible b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (samples_at_output xs).
Proof.
 move=> B. case:xs=>[|x xs];first exact (reset_zero i).
 rewrite /visible /report (from_spec b _ _ _ B) (ref_bit _ _ _ B). reflexivity.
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

(* The reference ignores software writes to the excluded bit, even when
   the other 63 bits change. The trap command uses the PC bit directly. *)
Definition exception_source b (entry:bool*Store.t) :=
 if entry.1 && active entry.2 10444%num then Some false
 else match reported b entry.2 with
      | Some (Trap pc) => Some (nth false pc (offset b))
      | _ => None end.
Lemma ignored b op:checked_bit b (offset b) (Software op)=None.
Proof.
 case:b.
 - change ((if nth false (data op) 1 && false then Some true else None)=None).
   by rewrite andbF.
 change ((if nth false (data op) 0 && false then Some true else None)=None).
 by rewrite andbF.
Qed.
Lemma raw_reference b entry:rport b (offset b) entry=exception_source b entry.
Proof.
 rewrite /rport /exception_source. case:ifP=>_;first reflexivity.
 case:(reported b entry.2)=>[[op|pc]|];try reflexivity. exact (ignored b op).
Qed.
Definition protected_bit b stores :=
 LatestBoolSources.LatestBoolSources.source_agreement
   (dport b (offset b)) (exception_source b) false false
   (behead (behead stores)) (samples_at_output stores).
Lemma necessary b stores : preserved b stores -> protected_bit b stores.
Proof.
 move=> P. apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 have B:offset b<64 by clear P; case:b;reflexivity.
 have Q:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) (P (offset b) B).
 rewrite Q. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
 cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
Qed.
Definition line (b:bool):=if b then CSR_mtvec else CSR_mepc.
Lemma observed b: List.In (line b) rows.
Proof. case:b;[do 31 right|do 27 right]; by left. Qed.
Lemma selectors b:
 enable (line b)=CSRPortResetFacts.CSRPortResetFacts.common_enable
 (if b then 10011%num else 10003%num) /\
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

Theorem bit_required b choices inputs result initial stores state :
 generated_lo_run choices inputs=Some result ->
 CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) ->
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 protected_bit b stores.
Proof.
 move=> Run Check Init Log Root On.
 exact (necessary b stores (proj1 (run_iff b _ _ _ Run) Check _ _ _ Init Log Root On)).
Qed.
Theorem mepc_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_54_33 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope false choices inputs result).
Proof. exact (run_iff false choices inputs result). Qed.
Theorem mtvec_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_50_37 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope true choices inputs result).
Proof. exact (run_iff true choices inputs result). Qed.
End RFJointGuardLedger.
Definition guard_visible_audit :=
 (@RFJointGuardPaths.mepc_output,
  @RFJointGuardPaths.mtvec_output,
  @RFJointGuardLedger.mepc_step,
  @RFJointGuardLedger.mtvec_step,
  @RFJointGuardLedger.history,
  @RFJointGuardLedger.from_dut,
  @RFJointGuardLedger.from_spec,
  @RFJointGuardLedger.dut_bit,
  @RFJointGuardLedger.ref_bit,
  @RFJointGuardLedger.ref_output,
  @RFJointGuardLedger.whole,
  @RFJointGuardLedger.ignored,
  @RFJointGuardLedger.raw_reference,
  @RFJointGuardLedger.necessary,
  @RFJointGuardLedger.local_iff,
  @RFJointGuardLedger.run_iff,
  @RFJointGuardLedger.bit_required,
  @RFJointGuardLedger.mepc_iff,
  @RFJointGuardLedger.mtvec_iff).
Print Assumptions guard_visible_audit.
