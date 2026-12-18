From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortWrites CSRPortAdvance CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortWriteCones CSRPortAddrEdges CSRPortConfigEdges.
Module EventReplayPlainBasicPaths.
Import CSRPortData.CSRPortData CSRPortWriteCones.CSRPortWriteCones CSRPortWrites.CSRPortWrites.
Lemma mscratch_output choices phase te s :
 equations choices phase te s mscratch_slice -> widths te mscratch_widths ->
 TE.vtyp (76597%num) te = Fuint 64 -> TE.vtyp (76598%num) te = Fuint 64 ->
 TE.vtyp (11505%num) te = Fuint 64 ->
 Store.acc 76597%num s=norm (Store.acc 76597%num s) ->
 Store.acc 76598%num s=norm (Store.acc 76598%num s) ->
 Store.acc 11505%num s=norm (Store.acc 11505%num s) ->
 active s 10430%num=false ->
 Store.acc 9890%num s=Store.acc 76598%num s /\
 Store.acc 10542%num s=norm (resolve (mscratch_write s) (Store.acc (11505%num) s)) /\
 wire te s 12055%num (zeros 64) /\
 wire te s 12054%num (resolve (mscratch_write s) (Store.acc (11505%num) s)) /\
 wire te s 76679%num (choose s 79049%num (Store.acc 79048%num s) (Store.acc 76597%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76585:wire te s 76597%num (Store.acc 76597%num s):=conj Tv V.
 have H76586:wire te s 76598%num (Store.acc 76598%num s):=conj Td D.
 have H11505:wire te s 11505%num (Store.acc 11505%num s):=conj Tr R.
 pose old:=Store.acc 11505%num s.
 destruct T as [T9890 T].
 destruct T as [T9508 T].
 destruct T as [T8142 T].
 destruct T as [T8838 T].
 destruct T as [T76332 T].
 destruct T as [T10542 T].
 destruct T as [T12573 T].
 destruct T as [T41428 T].
 destruct T as [T41434 T].
 destruct T as [T41439 T].
 destruct T as [T41445 T].
 destruct T as [T41451 T].
 destruct T as [T41482 T].
 destruct T as [T11506 T].
 destruct T as [T10380 T].
 destruct T as [T79036 T].
 destruct E as [E76903 E].
 destruct E as [E76332 E].
 destruct E as [E8838 E].
 destruct E as [E8141 E].
 destruct E as [E8142 E].
 destruct E as [E9507 E].
 destruct E as [E9508 E].
 destruct E as [E9890 E].
 destruct E as [E41428 E].
 destruct E as [E41434 E].
 destruct E as [E41439 E].
 destruct E as [E41445 E].
 destruct E as [E41451 E].
 destruct E as [E41482 E].
 destruct E as [E11506 E].
 destruct E as [E21510 E].
 destruct E as [E41454 E].
 destruct E as [E41453 E].
 destruct E as [E41452 E].
 destruct E as [E41446 E].
 destruct E as [E41450 E].
 destruct E as [E41449 E].
 destruct E as [E41448 E].
 destruct E as [E41447 E].
 destruct E as [E41440 E].
 destruct E as [E41444 E].
 destruct E as [E41443 E].
 destruct E as [E41442 E].
 destruct E as [E41441 E].
 destruct E as [E41435 E].
 destruct E as [E41438 E].
 destruct E as [E41437 E].
 destruct E as [E41436 E].
 destruct E as [E41429 E].
 destruct E as [E41433 E].
 destruct E as [E41432 E].
 destruct E as [E41431 E].
 destruct E as [E41430 E].
 destruct E as [E41423 E].
 destruct E as [E41427 E].
 destruct E as [E41426 E].
 destruct E as [E41425 E].
 destruct E as [E41424 E].
 destruct E as [E41422 E].
 destruct E as [E41421 E].
 destruct E as [E13756 E].
 destruct E as [E12573 E].
 destruct E as [E10542 E].
 destruct E as [E10012 E].
 destruct E as [E13470 E].
 destruct E as [E13469 E].
 destruct E as [E12055 E].
 destruct E as [E10380 E].
 destruct E as [E12054 E].
 destruct E as [E79036 E].
 destruct E as [E76667 E].
 have H76903 := alias choices phase te s (76915%num) (76598%num) _ E76903 H76586.
 have H76332 := connect choices phase te s (76344%num) (76915%num) _ E76332 T76332 H76903.
 have H8838 := connect choices phase te s (8838%num) (76344%num) _ E8838 T8838 H76332.
 have H8141 := alias choices phase te s (8141%num) (8838%num) _ E8141 H8838.
 have H8142 := connect choices phase te s (8142%num) (8141%num) _ E8142 T8142 H8141.
 have H9507 := alias choices phase te s (9507%num) (8142%num) _ E9507 H8142.
 have H9508 := connect choices phase te s (9508%num) (9507%num) _ E9508 T9508 H9507.
 have H9890 := connect choices phase te s (9890%num) (9508%num) _ E9890 T9890 H9508.
 have H41428 := leaf choices phase te s (41428%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41476%num)) (@Eref VarOrder.T (41475%num))) E41428 T41428.
 have H41434 := leaf choices phase te s (41434%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41471%num)) (@Eref VarOrder.T (41470%num))) E41434 T41434.
 have H41439 := leaf choices phase te s (41439%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41466%num)) (@Eref VarOrder.T (41465%num))) E41439 T41439.
 have H41445 := leaf choices phase te s (41445%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41461%num)) (@Eref VarOrder.T (41460%num))) E41445 T41445.
 have H41451 := leaf choices phase te s (41451%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41456%num)) (@Eref VarOrder.T (41455%num))) E41451 T41451.
 have H41482 := leaf choices phase te s (41482%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41484%num)) (@Eref VarOrder.T (41483%num))) E41482 T41482.
 have H11506 := connect choices phase te s (11506%num) (11505%num) _ E11506 T11506 H11505.
 have H21510 := alias choices phase te s (21510%num) (11506%num) _ E21510 H11506.
 pose e41454 := choose s (41420%num) (Some (Store.acc (41482%num) s)) None.
 have H41454 := branch choices phase te s (41454%num) (41420%num) (41482%num) (21510%num) (Some (Store.acc (41482%num) s)) None old E41454 H41482 H21510.
 pose e41453 := choose s (30706%num) e41454 None.
 have H41453 := branch choices phase te s (41453%num) (30706%num) (41454%num) (21510%num) e41454 None old E41453 H41454 H21510.
 pose e41452 := choose s (30666%num) e41453 None.
 have H41452 := branch choices phase te s (41452%num) (30666%num) (41453%num) (21510%num) e41453 None old E41452 H41453 H21510.
 pose e41446 := choose s (30588%num) e41452 None.
 have H41446 := branch choices phase te s (41446%num) (30588%num) (41452%num) (21510%num) e41452 None old E41446 H41452 H21510.
 pose e41450 := choose s (29311%num) (Some (Store.acc (41451%num) s)) e41446.
 have H41450 := branch choices phase te s (41450%num) (29311%num) (41451%num) (41446%num) (Some (Store.acc (41451%num) s)) e41446 old E41450 H41451 H41446.
 pose e41449 := choose s (28545%num) e41450 e41446.
 have H41449 := branch choices phase te s (41449%num) (28545%num) (41450%num) (41446%num) e41450 e41446 old E41449 H41450 H41446.
 pose e41448 := choose s (28538%num) e41449 e41446.
 have H41448 := branch choices phase te s (41448%num) (28538%num) (41449%num) (41446%num) e41449 e41446 old E41448 H41449 H41446.
 pose e41447 := choose s (28500%num) e41448 e41446.
 have H41447 := branch choices phase te s (41447%num) (28500%num) (41448%num) (41446%num) e41448 e41446 old E41447 H41448 H41446.
 pose e41440 := choose s (28418%num) e41447 e41446.
 have H41440 := branch choices phase te s (41440%num) (28418%num) (41447%num) (41446%num) e41447 e41446 old E41440 H41447 H41446.
 pose e41444 := choose s (27141%num) (Some (Store.acc (41445%num) s)) e41440.
 have H41444 := branch choices phase te s (41444%num) (27141%num) (41445%num) (41440%num) (Some (Store.acc (41445%num) s)) e41440 old E41444 H41445 H41440.
 pose e41443 := choose s (26375%num) e41444 e41440.
 have H41443 := branch choices phase te s (41443%num) (26375%num) (41444%num) (41440%num) e41444 e41440 old E41443 H41444 H41440.
 pose e41442 := choose s (26368%num) e41443 e41440.
 have H41442 := branch choices phase te s (41442%num) (26368%num) (41443%num) (41440%num) e41443 e41440 old E41442 H41443 H41440.
 pose e41441 := choose s (26329%num) e41442 e41440.
 have H41441 := branch choices phase te s (41441%num) (26329%num) (41442%num) (41440%num) e41442 e41440 old E41441 H41442 H41440.
 pose e41435 := choose s (26247%num) e41441 e41440.
 have H41435 := branch choices phase te s (41435%num) (26247%num) (41441%num) (41440%num) e41441 e41440 old E41435 H41441 H41440.
 pose e41438 := choose s (24936%num) (Some (Store.acc (41439%num) s)) e41435.
 have H41438 := branch choices phase te s (41438%num) (24936%num) (41439%num) (41435%num) (Some (Store.acc (41439%num) s)) e41435 old E41438 H41439 H41435.
 pose e41437 := choose s (24168%num) e41438 e41435.
 have H41437 := branch choices phase te s (41437%num) (24168%num) (41438%num) (41435%num) e41438 e41435 old E41437 H41438 H41435.
 pose e41436 := choose s (24129%num) e41437 e41435.
 have H41436 := branch choices phase te s (41436%num) (24129%num) (41437%num) (41435%num) e41437 e41435 old E41436 H41437 H41435.
 pose e41429 := choose s (24051%num) e41436 e41435.
 have H41429 := branch choices phase te s (41429%num) (24051%num) (41436%num) (41435%num) e41436 e41435 old E41429 H41436 H41435.
 pose e41433 := choose s (22774%num) (Some (Store.acc (41434%num) s)) e41429.
 have H41433 := branch choices phase te s (41433%num) (22774%num) (41434%num) (41429%num) (Some (Store.acc (41434%num) s)) e41429 old E41433 H41434 H41429.
 pose e41432 := choose s (22008%num) e41433 e41429.
 have H41432 := branch choices phase te s (41432%num) (22008%num) (41433%num) (41429%num) e41433 e41429 old E41432 H41433 H41429.
 pose e41431 := choose s (22003%num) e41432 e41429.
 have H41431 := branch choices phase te s (41431%num) (22003%num) (41432%num) (41429%num) e41432 e41429 old E41431 H41432 H41429.
 pose e41430 := choose s (21965%num) e41431 e41429.
 have H41430 := branch choices phase te s (41430%num) (21965%num) (41431%num) (41429%num) e41431 e41429 old E41430 H41431 H41429.
 pose e41423 := choose s (21887%num) e41430 e41429.
 have H41423 := branch choices phase te s (41423%num) (21887%num) (41430%num) (41429%num) e41430 e41429 old E41423 H41430 H41429.
 pose e41427 := choose s (20442%num) (Some (Store.acc (41428%num) s)) e41423.
 have H41427 := branch choices phase te s (41427%num) (20442%num) (41428%num) (41423%num) (Some (Store.acc (41428%num) s)) e41423 old E41427 H41428 H41423.
 pose e41426 := choose s (19676%num) e41427 e41423.
 have H41426 := branch choices phase te s (41426%num) (19676%num) (41427%num) (41423%num) e41427 e41423 old E41426 H41427 H41423.
 pose e41425 := choose s (19670%num) e41426 e41423.
 have H41425 := branch choices phase te s (41425%num) (19670%num) (41426%num) (41423%num) e41426 e41423 old E41425 H41426 H41423.
 pose e41424 := choose s (19631%num) e41425 e41423.
 have H41424 := branch choices phase te s (41424%num) (19631%num) (41425%num) (41423%num) e41425 e41423 old E41424 H41425 H41423.
 pose e41422 := choose s (19553%num) e41424 e41423.
 have H41422 := branch choices phase te s (41422%num) (19553%num) (41424%num) (41423%num) e41424 e41423 old E41422 H41424 H41423.
 pose e41421 := choose s (11610%num) e41422 None.
 have H41421 := branch choices phase te s (41421%num) (11610%num) (41422%num) (21510%num) e41422 None old E41421 H41422 H21510.
 change (wire te s (41421%num) (resolve (mscratch_write s) old)) in H41421.
 have H13756 := alias choices phase te s (13756%num) (41421%num) _ E13756 H41421.
 have H12573 := connect choices phase te s (12573%num) (13756%num) _ E12573 T12573 H13756.
 have H10542 := connect choices phase te s (10542%num) (12573%num) _ E10542 T10542 H12573.
 have H13470 : wire te s (13470%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13470%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13470 Logic.eq_refl.
 have H13469 := alias choices phase te s (13469%num) (13470%num) _ E13469 H13470.
 have H12055 := alias choices phase te s (12055%num) (13469%num) _ E12055 H13469.
 have H10380 := connect choices phase te s (10380%num) (9890%num) _ E10380 T10380 H9890.
 have H12054 := select choices phase te s (12054%num) (10430%num) (10380%num) (12573%num) _ _ E12054 H10380 H12573.
 have H79036 := leaf choices phase te s (79048%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79051%num)) (@Eref VarOrder.T (79050%num))) E79036 T79036.
 have H76667 := select choices phase te s (76679%num) (79049%num) (79048%num) (76597%num) _ _ E76667 H79036 H76585.
 split;first exact (Logic.eq_trans (proj2 H9890) (Logic.eq_sym D)).
 split;first exact (proj2 H10542).
 split;first exact H12055. split;last exact H76667.
 destruct H12054 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma sscratch_output choices phase te s :
 equations choices phase te s sscratch_slice -> widths te sscratch_widths ->
 TE.vtyp (76567%num) te = Fuint 64 -> TE.vtyp (76568%num) te = Fuint 64 ->
 TE.vtyp (11077%num) te = Fuint 64 ->
 Store.acc 76567%num s=norm (Store.acc 76567%num s) ->
 Store.acc 76568%num s=norm (Store.acc 76568%num s) ->
 Store.acc 11077%num s=norm (Store.acc 11077%num s) ->
 active s 10430%num=false ->
 Store.acc 9676%num s=Store.acc 76568%num s /\
 Store.acc 10490%num s=norm (resolve (sscratch_write s) (Store.acc (11077%num) s)) /\
 wire te s 11627%num (zeros 64) /\
 wire te s 11626%num (resolve (sscratch_write s) (Store.acc (11077%num) s)) /\
 wire te s 76665%num (choose s 79214%num (Store.acc 79213%num s) (Store.acc 76567%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76555:wire te s 76567%num (Store.acc 76567%num s):=conj Tv V.
 have H76556:wire te s 76568%num (Store.acc 76568%num s):=conj Td D.
 have H11077:wire te s 11077%num (Store.acc 11077%num s):=conj Tr R.
 pose old:=Store.acc 11077%num s.
 destruct T as [T9676 T].
 destruct T as [T9080 T].
 destruct T as [T7714 T].
 destruct T as [T8624 T].
 destruct T as [T76118 T].
 destruct T as [T10490 T].
 destruct T as [T12160 T].
 destruct T as [T31201 T].
 destruct T as [T31207 T].
 destruct T as [T31212 T].
 destruct T as [T31218 T].
 destruct T as [T31224 T].
 destruct T as [T31255 T].
 destruct T as [T11078 T].
 destruct T as [T10166 T].
 destruct T as [T79201 T].
 destruct E as [E76689 E].
 destruct E as [E76118 E].
 destruct E as [E8624 E].
 destruct E as [E7713 E].
 destruct E as [E7714 E].
 destruct E as [E9079 E].
 destruct E as [E9080 E].
 destruct E as [E9676 E].
 destruct E as [E31201 E].
 destruct E as [E31207 E].
 destruct E as [E31212 E].
 destruct E as [E31218 E].
 destruct E as [E31224 E].
 destruct E as [E31255 E].
 destruct E as [E11078 E].
 destruct E as [E21044 E].
 destruct E as [E31227 E].
 destruct E as [E31226 E].
 destruct E as [E31225 E].
 destruct E as [E31219 E].
 destruct E as [E31223 E].
 destruct E as [E31222 E].
 destruct E as [E31221 E].
 destruct E as [E31220 E].
 destruct E as [E31213 E].
 destruct E as [E31217 E].
 destruct E as [E31216 E].
 destruct E as [E31215 E].
 destruct E as [E31214 E].
 destruct E as [E31208 E].
 destruct E as [E31211 E].
 destruct E as [E31210 E].
 destruct E as [E31209 E].
 destruct E as [E31202 E].
 destruct E as [E31206 E].
 destruct E as [E31205 E].
 destruct E as [E31204 E].
 destruct E as [E31203 E].
 destruct E as [E31196 E].
 destruct E as [E31200 E].
 destruct E as [E31199 E].
 destruct E as [E31198 E].
 destruct E as [E31197 E].
 destruct E as [E31195 E].
 destruct E as [E31194 E].
 destruct E as [E13542 E].
 destruct E as [E12160 E].
 destruct E as [E10490 E].
 destruct E as [E9976 E].
 destruct E as [E13042 E].
 destruct E as [E13041 E].
 destruct E as [E11627 E].
 destruct E as [E10166 E].
 destruct E as [E11626 E].
 destruct E as [E79201 E].
 destruct E as [E76653 E].
 have H76689 := alias choices phase te s (76701%num) (76568%num) _ E76689 H76556.
 have H76118 := connect choices phase te s (76130%num) (76701%num) _ E76118 T76118 H76689.
 have H8624 := connect choices phase te s (8624%num) (76130%num) _ E8624 T8624 H76118.
 have H7713 := alias choices phase te s (7713%num) (8624%num) _ E7713 H8624.
 have H7714 := connect choices phase te s (7714%num) (7713%num) _ E7714 T7714 H7713.
 have H9079 := alias choices phase te s (9079%num) (7714%num) _ E9079 H7714.
 have H9080 := connect choices phase te s (9080%num) (9079%num) _ E9080 T9080 H9079.
 have H9676 := connect choices phase te s (9676%num) (9080%num) _ E9676 T9676 H9080.
 have H31201 := leaf choices phase te s (31201%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31249%num)) (@Eref VarOrder.T (31248%num))) E31201 T31201.
 have H31207 := leaf choices phase te s (31207%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31244%num)) (@Eref VarOrder.T (31243%num))) E31207 T31207.
 have H31212 := leaf choices phase te s (31212%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31239%num)) (@Eref VarOrder.T (31238%num))) E31212 T31212.
 have H31218 := leaf choices phase te s (31218%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31234%num)) (@Eref VarOrder.T (31233%num))) E31218 T31218.
 have H31224 := leaf choices phase te s (31224%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31229%num)) (@Eref VarOrder.T (31228%num))) E31224 T31224.
 have H31255 := leaf choices phase te s (31255%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31257%num)) (@Eref VarOrder.T (31256%num))) E31255 T31255.
 have H11078 := connect choices phase te s (11078%num) (11077%num) _ E11078 T11078 H11077.
 have H21044 := alias choices phase te s (21044%num) (11078%num) _ E21044 H11078.
 pose e31227 := choose s (31193%num) (Some (Store.acc (31255%num) s)) None.
 have H31227 := branch choices phase te s (31227%num) (31193%num) (31255%num) (21044%num) (Some (Store.acc (31255%num) s)) None old E31227 H31255 H21044.
 pose e31226 := choose s (30706%num) e31227 None.
 have H31226 := branch choices phase te s (31226%num) (30706%num) (31227%num) (21044%num) e31227 None old E31226 H31227 H21044.
 pose e31225 := choose s (30666%num) e31226 None.
 have H31225 := branch choices phase te s (31225%num) (30666%num) (31226%num) (21044%num) e31226 None old E31225 H31226 H21044.
 pose e31219 := choose s (30588%num) e31225 None.
 have H31219 := branch choices phase te s (31219%num) (30588%num) (31225%num) (21044%num) e31225 None old E31219 H31225 H21044.
 pose e31223 := choose s (28586%num) (Some (Store.acc (31224%num) s)) e31219.
 have H31223 := branch choices phase te s (31223%num) (28586%num) (31224%num) (31219%num) (Some (Store.acc (31224%num) s)) e31219 old E31223 H31224 H31219.
 pose e31222 := choose s (28545%num) e31223 e31219.
 have H31222 := branch choices phase te s (31222%num) (28545%num) (31223%num) (31219%num) e31223 e31219 old E31222 H31223 H31219.
 pose e31221 := choose s (28538%num) e31222 e31219.
 have H31221 := branch choices phase te s (31221%num) (28538%num) (31222%num) (31219%num) e31222 e31219 old E31221 H31222 H31219.
 pose e31220 := choose s (28500%num) e31221 e31219.
 have H31220 := branch choices phase te s (31220%num) (28500%num) (31221%num) (31219%num) e31221 e31219 old E31220 H31221 H31219.
 pose e31213 := choose s (28418%num) e31220 e31219.
 have H31213 := branch choices phase te s (31213%num) (28418%num) (31220%num) (31219%num) e31220 e31219 old E31213 H31220 H31219.
 pose e31217 := choose s (26416%num) (Some (Store.acc (31218%num) s)) e31213.
 have H31217 := branch choices phase te s (31217%num) (26416%num) (31218%num) (31213%num) (Some (Store.acc (31218%num) s)) e31213 old E31217 H31218 H31213.
 pose e31216 := choose s (26375%num) e31217 e31213.
 have H31216 := branch choices phase te s (31216%num) (26375%num) (31217%num) (31213%num) e31217 e31213 old E31216 H31217 H31213.
 pose e31215 := choose s (26368%num) e31216 e31213.
 have H31215 := branch choices phase te s (31215%num) (26368%num) (31216%num) (31213%num) e31216 e31213 old E31215 H31216 H31213.
 pose e31214 := choose s (26329%num) e31215 e31213.
 have H31214 := branch choices phase te s (31214%num) (26329%num) (31215%num) (31213%num) e31215 e31213 old E31214 H31215 H31213.
 pose e31208 := choose s (26247%num) e31214 e31213.
 have H31208 := branch choices phase te s (31208%num) (26247%num) (31214%num) (31213%num) e31214 e31213 old E31208 H31214 H31213.
 pose e31211 := choose s (24211%num) (Some (Store.acc (31212%num) s)) e31208.
 have H31211 := branch choices phase te s (31211%num) (24211%num) (31212%num) (31208%num) (Some (Store.acc (31212%num) s)) e31208 old E31211 H31212 H31208.
 pose e31210 := choose s (24168%num) e31211 e31208.
 have H31210 := branch choices phase te s (31210%num) (24168%num) (31211%num) (31208%num) e31211 e31208 old E31210 H31211 H31208.
 pose e31209 := choose s (24129%num) e31210 e31208.
 have H31209 := branch choices phase te s (31209%num) (24129%num) (31210%num) (31208%num) e31210 e31208 old E31209 H31210 H31208.
 pose e31202 := choose s (24051%num) e31209 e31208.
 have H31202 := branch choices phase te s (31202%num) (24051%num) (31209%num) (31208%num) e31209 e31208 old E31202 H31209 H31208.
 pose e31206 := choose s (22049%num) (Some (Store.acc (31207%num) s)) e31202.
 have H31206 := branch choices phase te s (31206%num) (22049%num) (31207%num) (31202%num) (Some (Store.acc (31207%num) s)) e31202 old E31206 H31207 H31202.
 pose e31205 := choose s (22008%num) e31206 e31202.
 have H31205 := branch choices phase te s (31205%num) (22008%num) (31206%num) (31202%num) e31206 e31202 old E31205 H31206 H31202.
 pose e31204 := choose s (22003%num) e31205 e31202.
 have H31204 := branch choices phase te s (31204%num) (22003%num) (31205%num) (31202%num) e31205 e31202 old E31204 H31205 H31202.
 pose e31203 := choose s (21965%num) e31204 e31202.
 have H31203 := branch choices phase te s (31203%num) (21965%num) (31204%num) (31202%num) e31204 e31202 old E31203 H31204 H31202.
 pose e31196 := choose s (21887%num) e31203 e31202.
 have H31196 := branch choices phase te s (31196%num) (21887%num) (31203%num) (31202%num) e31203 e31202 old E31196 H31203 H31202.
 pose e31200 := choose s (19717%num) (Some (Store.acc (31201%num) s)) e31196.
 have H31200 := branch choices phase te s (31200%num) (19717%num) (31201%num) (31196%num) (Some (Store.acc (31201%num) s)) e31196 old E31200 H31201 H31196.
 pose e31199 := choose s (19676%num) e31200 e31196.
 have H31199 := branch choices phase te s (31199%num) (19676%num) (31200%num) (31196%num) e31200 e31196 old E31199 H31200 H31196.
 pose e31198 := choose s (19670%num) e31199 e31196.
 have H31198 := branch choices phase te s (31198%num) (19670%num) (31199%num) (31196%num) e31199 e31196 old E31198 H31199 H31196.
 pose e31197 := choose s (19631%num) e31198 e31196.
 have H31197 := branch choices phase te s (31197%num) (19631%num) (31198%num) (31196%num) e31198 e31196 old E31197 H31198 H31196.
 pose e31195 := choose s (19553%num) e31197 e31196.
 have H31195 := branch choices phase te s (31195%num) (19553%num) (31197%num) (31196%num) e31197 e31196 old E31195 H31197 H31196.
 pose e31194 := choose s (11610%num) e31195 None.
 have H31194 := branch choices phase te s (31194%num) (11610%num) (31195%num) (21044%num) e31195 None old E31194 H31195 H21044.
 change (wire te s (31194%num) (resolve (sscratch_write s) old)) in H31194.
 have H13542 := alias choices phase te s (13542%num) (31194%num) _ E13542 H31194.
 have H12160 := connect choices phase te s (12160%num) (13542%num) _ E12160 T12160 H13542.
 have H10490 := connect choices phase te s (10490%num) (12160%num) _ E10490 T10490 H12160.
 have H13042 : wire te s (13042%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13042 Logic.eq_refl.
 have H13041 := alias choices phase te s (13041%num) (13042%num) _ E13041 H13042.
 have H11627 := alias choices phase te s (11627%num) (13041%num) _ E11627 H13041.
 have H10166 := connect choices phase te s (10166%num) (9676%num) _ E10166 T10166 H9676.
 have H11626 := select choices phase te s (11626%num) (10430%num) (10166%num) (12160%num) _ _ E11626 H10166 H12160.
 have H79201 := leaf choices phase te s (79213%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79216%num)) (@Eref VarOrder.T (79215%num))) E79201 T79201.
 have H76653 := select choices phase te s (76665%num) (79214%num) (79213%num) (76567%num) _ _ E76653 H79201 H76555.
 split;first exact (Logic.eq_trans (proj2 H9676) (Logic.eq_sym D)).
 split;first exact (proj2 H10490).
 split;first exact H11627. split;last exact H76653.
 destruct H11626 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpcfg0_output choices phase te s :
 equations choices phase te s pmpcfg0_slice -> widths te pmpcfg0_widths ->
 TE.vtyp (76563%num) te = Fuint 64 -> TE.vtyp (76564%num) te = Fuint 64 ->
 TE.vtyp (11487%num) te = Fuint 64 ->
 Store.acc 76563%num s=norm (Store.acc 76563%num s) ->
 Store.acc 76564%num s=norm (Store.acc 76564%num s) ->
 Store.acc 11487%num s=norm (Store.acc 11487%num s) ->
 active s 10430%num=false ->
 Store.acc 9881%num s=Store.acc 76564%num s /\
 Store.acc 10484%num s=norm (resolve (pmpcfg0_write s) (Store.acc (11487%num) s)) /\
 wire te s 12037%num (zeros 64) /\
 wire te s 12036%num (resolve (pmpcfg0_write s) (Store.acc (11487%num) s)) /\
 wire te s 76678%num (choose s 79021%num (Store.acc 79020%num s) (Store.acc 76563%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76551:wire te s 76563%num (Store.acc 76563%num s):=conj Tv V.
 have H76552:wire te s 76564%num (Store.acc 76564%num s):=conj Td D.
 have H11487:wire te s 11487%num (Store.acc 11487%num s):=conj Tr R.
 pose old:=Store.acc 11487%num s.
 destruct T as [T9881 T].
 destruct T as [T9490 T].
 destruct T as [T8124 T].
 destruct T as [T8829 T].
 destruct T as [T76323 T].
 destruct T as [T10484 T].
 destruct T as [T12560 T].
 destruct T as [T37325 T].
 destruct T as [T37331 T].
 destruct T as [T37336 T].
 destruct T as [T37342 T].
 destruct T as [T37348 T].
 destruct T as [T37379 T].
 destruct T as [T11488 T].
 destruct T as [T10371 T].
 destruct T as [T79008 T].
 destruct E as [E76894 E].
 destruct E as [E76323 E].
 destruct E as [E8829 E].
 destruct E as [E8123 E].
 destruct E as [E8124 E].
 destruct E as [E9489 E].
 destruct E as [E9490 E].
 destruct E as [E9881 E].
 destruct E as [E37325 E].
 destruct E as [E37331 E].
 destruct E as [E37336 E].
 destruct E as [E37342 E].
 destruct E as [E37348 E].
 destruct E as [E37379 E].
 destruct E as [E11488 E].
 destruct E as [E21313 E].
 destruct E as [E37351 E].
 destruct E as [E37350 E].
 destruct E as [E37349 E].
 destruct E as [E37343 E].
 destruct E as [E37347 E].
 destruct E as [E37346 E].
 destruct E as [E37345 E].
 destruct E as [E37344 E].
 destruct E as [E37337 E].
 destruct E as [E37341 E].
 destruct E as [E37340 E].
 destruct E as [E37339 E].
 destruct E as [E37338 E].
 destruct E as [E37332 E].
 destruct E as [E37335 E].
 destruct E as [E37334 E].
 destruct E as [E37333 E].
 destruct E as [E37326 E].
 destruct E as [E37330 E].
 destruct E as [E37329 E].
 destruct E as [E37328 E].
 destruct E as [E37327 E].
 destruct E as [E37320 E].
 destruct E as [E37324 E].
 destruct E as [E37323 E].
 destruct E as [E37322 E].
 destruct E as [E37321 E].
 destruct E as [E37319 E].
 destruct E as [E37318 E].
 destruct E as [E13747 E].
 destruct E as [E12560 E].
 destruct E as [E10484 E].
 destruct E as [E9972 E].
 destruct E as [E13452 E].
 destruct E as [E13451 E].
 destruct E as [E12037 E].
 destruct E as [E10371 E].
 destruct E as [E12036 E].
 destruct E as [E79008 E].
 destruct E as [E76666 E].
 have H76894 := alias choices phase te s (76906%num) (76564%num) _ E76894 H76552.
 have H76323 := connect choices phase te s (76335%num) (76906%num) _ E76323 T76323 H76894.
 have H8829 := connect choices phase te s (8829%num) (76335%num) _ E8829 T8829 H76323.
 have H8123 := alias choices phase te s (8123%num) (8829%num) _ E8123 H8829.
 have H8124 := connect choices phase te s (8124%num) (8123%num) _ E8124 T8124 H8123.
 have H9489 := alias choices phase te s (9489%num) (8124%num) _ E9489 H8124.
 have H9490 := connect choices phase te s (9490%num) (9489%num) _ E9490 T9490 H9489.
 have H9881 := connect choices phase te s (9881%num) (9490%num) _ E9881 T9881 H9490.
 have H37325 := leaf choices phase te s (37325%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37373%num)) (@Eref VarOrder.T (37372%num))) E37325 T37325.
 have H37331 := leaf choices phase te s (37331%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37368%num)) (@Eref VarOrder.T (37367%num))) E37331 T37331.
 have H37336 := leaf choices phase te s (37336%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37363%num)) (@Eref VarOrder.T (37362%num))) E37336 T37336.
 have H37342 := leaf choices phase te s (37342%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37358%num)) (@Eref VarOrder.T (37357%num))) E37342 T37342.
 have H37348 := leaf choices phase te s (37348%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37353%num)) (@Eref VarOrder.T (37352%num))) E37348 T37348.
 have H37379 := leaf choices phase te s (37379%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37381%num)) (@Eref VarOrder.T (37380%num))) E37379 T37379.
 have H11488 := connect choices phase te s (11488%num) (11487%num) _ E11488 T11488 H11487.
 have H21313 := alias choices phase te s (21313%num) (11488%num) _ E21313 H11488.
 pose e37351 := choose s (37317%num) (Some (Store.acc (37379%num) s)) None.
 have H37351 := branch choices phase te s (37351%num) (37317%num) (37379%num) (21313%num) (Some (Store.acc (37379%num) s)) None old E37351 H37379 H21313.
 pose e37350 := choose s (30706%num) e37351 None.
 have H37350 := branch choices phase te s (37350%num) (30706%num) (37351%num) (21313%num) e37351 None old E37350 H37351 H21313.
 pose e37349 := choose s (30666%num) e37350 None.
 have H37349 := branch choices phase te s (37349%num) (30666%num) (37350%num) (21313%num) e37350 None old E37349 H37350 H21313.
 pose e37343 := choose s (30588%num) e37349 None.
 have H37343 := branch choices phase te s (37343%num) (30588%num) (37349%num) (21313%num) e37349 None old E37343 H37349 H21313.
 pose e37347 := choose s (29034%num) (Some (Store.acc (37348%num) s)) e37343.
 have H37347 := branch choices phase te s (37347%num) (29034%num) (37348%num) (37343%num) (Some (Store.acc (37348%num) s)) e37343 old E37347 H37348 H37343.
 pose e37346 := choose s (28545%num) e37347 e37343.
 have H37346 := branch choices phase te s (37346%num) (28545%num) (37347%num) (37343%num) e37347 e37343 old E37346 H37347 H37343.
 pose e37345 := choose s (28538%num) e37346 e37343.
 have H37345 := branch choices phase te s (37345%num) (28538%num) (37346%num) (37343%num) e37346 e37343 old E37345 H37346 H37343.
 pose e37344 := choose s (28500%num) e37345 e37343.
 have H37344 := branch choices phase te s (37344%num) (28500%num) (37345%num) (37343%num) e37345 e37343 old E37344 H37345 H37343.
 pose e37337 := choose s (28418%num) e37344 e37343.
 have H37337 := branch choices phase te s (37337%num) (28418%num) (37344%num) (37343%num) e37344 e37343 old E37337 H37344 H37343.
 pose e37341 := choose s (26864%num) (Some (Store.acc (37342%num) s)) e37337.
 have H37341 := branch choices phase te s (37341%num) (26864%num) (37342%num) (37337%num) (Some (Store.acc (37342%num) s)) e37337 old E37341 H37342 H37337.
 pose e37340 := choose s (26375%num) e37341 e37337.
 have H37340 := branch choices phase te s (37340%num) (26375%num) (37341%num) (37337%num) e37341 e37337 old E37340 H37341 H37337.
 pose e37339 := choose s (26368%num) e37340 e37337.
 have H37339 := branch choices phase te s (37339%num) (26368%num) (37340%num) (37337%num) e37340 e37337 old E37339 H37340 H37337.
 pose e37338 := choose s (26329%num) e37339 e37337.
 have H37338 := branch choices phase te s (37338%num) (26329%num) (37339%num) (37337%num) e37339 e37337 old E37338 H37339 H37337.
 pose e37332 := choose s (26247%num) e37338 e37337.
 have H37332 := branch choices phase te s (37332%num) (26247%num) (37338%num) (37337%num) e37338 e37337 old E37332 H37338 H37337.
 pose e37335 := choose s (24659%num) (Some (Store.acc (37336%num) s)) e37332.
 have H37335 := branch choices phase te s (37335%num) (24659%num) (37336%num) (37332%num) (Some (Store.acc (37336%num) s)) e37332 old E37335 H37336 H37332.
 pose e37334 := choose s (24168%num) e37335 e37332.
 have H37334 := branch choices phase te s (37334%num) (24168%num) (37335%num) (37332%num) e37335 e37332 old E37334 H37335 H37332.
 pose e37333 := choose s (24129%num) e37334 e37332.
 have H37333 := branch choices phase te s (37333%num) (24129%num) (37334%num) (37332%num) e37334 e37332 old E37333 H37334 H37332.
 pose e37326 := choose s (24051%num) e37333 e37332.
 have H37326 := branch choices phase te s (37326%num) (24051%num) (37333%num) (37332%num) e37333 e37332 old E37326 H37333 H37332.
 pose e37330 := choose s (22497%num) (Some (Store.acc (37331%num) s)) e37326.
 have H37330 := branch choices phase te s (37330%num) (22497%num) (37331%num) (37326%num) (Some (Store.acc (37331%num) s)) e37326 old E37330 H37331 H37326.
 pose e37329 := choose s (22008%num) e37330 e37326.
 have H37329 := branch choices phase te s (37329%num) (22008%num) (37330%num) (37326%num) e37330 e37326 old E37329 H37330 H37326.
 pose e37328 := choose s (22003%num) e37329 e37326.
 have H37328 := branch choices phase te s (37328%num) (22003%num) (37329%num) (37326%num) e37329 e37326 old E37328 H37329 H37326.
 pose e37327 := choose s (21965%num) e37328 e37326.
 have H37327 := branch choices phase te s (37327%num) (21965%num) (37328%num) (37326%num) e37328 e37326 old E37327 H37328 H37326.
 pose e37320 := choose s (21887%num) e37327 e37326.
 have H37320 := branch choices phase te s (37320%num) (21887%num) (37327%num) (37326%num) e37327 e37326 old E37320 H37327 H37326.
 pose e37324 := choose s (20165%num) (Some (Store.acc (37325%num) s)) e37320.
 have H37324 := branch choices phase te s (37324%num) (20165%num) (37325%num) (37320%num) (Some (Store.acc (37325%num) s)) e37320 old E37324 H37325 H37320.
 pose e37323 := choose s (19676%num) e37324 e37320.
 have H37323 := branch choices phase te s (37323%num) (19676%num) (37324%num) (37320%num) e37324 e37320 old E37323 H37324 H37320.
 pose e37322 := choose s (19670%num) e37323 e37320.
 have H37322 := branch choices phase te s (37322%num) (19670%num) (37323%num) (37320%num) e37323 e37320 old E37322 H37323 H37320.
 pose e37321 := choose s (19631%num) e37322 e37320.
 have H37321 := branch choices phase te s (37321%num) (19631%num) (37322%num) (37320%num) e37322 e37320 old E37321 H37322 H37320.
 pose e37319 := choose s (19553%num) e37321 e37320.
 have H37319 := branch choices phase te s (37319%num) (19553%num) (37321%num) (37320%num) e37321 e37320 old E37319 H37321 H37320.
 pose e37318 := choose s (11610%num) e37319 None.
 have H37318 := branch choices phase te s (37318%num) (11610%num) (37319%num) (21313%num) e37319 None old E37318 H37319 H21313.
 change (wire te s (37318%num) (resolve (pmpcfg0_write s) old)) in H37318.
 have H13747 := alias choices phase te s (13747%num) (37318%num) _ E13747 H37318.
 have H12560 := connect choices phase te s (12560%num) (13747%num) _ E12560 T12560 H13747.
 have H10484 := connect choices phase te s (10484%num) (12560%num) _ E10484 T10484 H12560.
 have H13452 : wire te s (13452%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13452%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13452 Logic.eq_refl.
 have H13451 := alias choices phase te s (13451%num) (13452%num) _ E13451 H13452.
 have H12037 := alias choices phase te s (12037%num) (13451%num) _ E12037 H13451.
 have H10371 := connect choices phase te s (10371%num) (9881%num) _ E10371 T10371 H9881.
 have H12036 := select choices phase te s (12036%num) (10430%num) (10371%num) (12560%num) _ _ E12036 H10371 H12560.
 have H79008 := leaf choices phase te s (79020%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79023%num)) (@Eref VarOrder.T (79022%num))) E79008 T79008.
 have H76666 := select choices phase te s (76678%num) (79021%num) (79020%num) (76563%num) _ _ E76666 H79008 H76551.
 split;first exact (Logic.eq_trans (proj2 H9881) (Logic.eq_sym D)).
 split;first exact (proj2 H10484).
 split;first exact H12037. split;last exact H76666.
 destruct H12036 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpcfg1_output choices phase te s :
 equations choices phase te s pmpcfg1_slice -> widths te pmpcfg1_widths ->
 TE.vtyp (76561%num) te = Fuint 64 -> TE.vtyp (76562%num) te = Fuint 64 ->
 TE.vtyp (11485%num) te = Fuint 64 ->
 Store.acc 76561%num s=norm (Store.acc 76561%num s) ->
 Store.acc 76562%num s=norm (Store.acc 76562%num s) ->
 Store.acc 11485%num s=norm (Store.acc 11485%num s) ->
 active s 10430%num=false ->
 Store.acc 9880%num s=Store.acc 76562%num s /\
 Store.acc 10481%num s=norm (resolve (pmpcfg1_write s) (Store.acc (11485%num) s)) /\
 wire te s 12035%num (zeros 64) /\
 wire te s 12034%num (resolve (pmpcfg1_write s) (Store.acc (11485%num) s)) /\
 wire te s 76677%num (choose s 79056%num (Store.acc 79055%num s) (Store.acc 76561%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76549:wire te s 76561%num (Store.acc 76561%num s):=conj Tv V.
 have H76550:wire te s 76562%num (Store.acc 76562%num s):=conj Td D.
 have H11485:wire te s 11485%num (Store.acc 11485%num s):=conj Tr R.
 pose old:=Store.acc 11485%num s.
 destruct T as [T9880 T].
 destruct T as [T9488 T].
 destruct T as [T8122 T].
 destruct T as [T8828 T].
 destruct T as [T76322 T].
 destruct T as [T10481 T].
 destruct T as [T12559 T].
 destruct T as [T37254 T].
 destruct T as [T37260 T].
 destruct T as [T37265 T].
 destruct T as [T37271 T].
 destruct T as [T37277 T].
 destruct T as [T37308 T].
 destruct T as [T11486 T].
 destruct T as [T10370 T].
 destruct T as [T79043 T].
 destruct E as [E76893 E].
 destruct E as [E76322 E].
 destruct E as [E8828 E].
 destruct E as [E8121 E].
 destruct E as [E8122 E].
 destruct E as [E9487 E].
 destruct E as [E9488 E].
 destruct E as [E9880 E].
 destruct E as [E37254 E].
 destruct E as [E37260 E].
 destruct E as [E37265 E].
 destruct E as [E37271 E].
 destruct E as [E37277 E].
 destruct E as [E37308 E].
 destruct E as [E11486 E].
 destruct E as [E21310 E].
 destruct E as [E37280 E].
 destruct E as [E37279 E].
 destruct E as [E37278 E].
 destruct E as [E37272 E].
 destruct E as [E37276 E].
 destruct E as [E37275 E].
 destruct E as [E37274 E].
 destruct E as [E37273 E].
 destruct E as [E37266 E].
 destruct E as [E37270 E].
 destruct E as [E37269 E].
 destruct E as [E37268 E].
 destruct E as [E37267 E].
 destruct E as [E37261 E].
 destruct E as [E37264 E].
 destruct E as [E37263 E].
 destruct E as [E37262 E].
 destruct E as [E37255 E].
 destruct E as [E37259 E].
 destruct E as [E37258 E].
 destruct E as [E37257 E].
 destruct E as [E37256 E].
 destruct E as [E37249 E].
 destruct E as [E37253 E].
 destruct E as [E37252 E].
 destruct E as [E37251 E].
 destruct E as [E37250 E].
 destruct E as [E37248 E].
 destruct E as [E37247 E].
 destruct E as [E13746 E].
 destruct E as [E12559 E].
 destruct E as [E10481 E].
 destruct E as [E9970 E].
 destruct E as [E13450 E].
 destruct E as [E13449 E].
 destruct E as [E12035 E].
 destruct E as [E10370 E].
 destruct E as [E12034 E].
 destruct E as [E79043 E].
 destruct E as [E76665 E].
 have H76893 := alias choices phase te s (76905%num) (76562%num) _ E76893 H76550.
 have H76322 := connect choices phase te s (76334%num) (76905%num) _ E76322 T76322 H76893.
 have H8828 := connect choices phase te s (8828%num) (76334%num) _ E8828 T8828 H76322.
 have H8121 := alias choices phase te s (8121%num) (8828%num) _ E8121 H8828.
 have H8122 := connect choices phase te s (8122%num) (8121%num) _ E8122 T8122 H8121.
 have H9487 := alias choices phase te s (9487%num) (8122%num) _ E9487 H8122.
 have H9488 := connect choices phase te s (9488%num) (9487%num) _ E9488 T9488 H9487.
 have H9880 := connect choices phase te s (9880%num) (9488%num) _ E9880 T9880 H9488.
 have H37254 := leaf choices phase te s (37254%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37302%num)) (@Eref VarOrder.T (37301%num))) E37254 T37254.
 have H37260 := leaf choices phase te s (37260%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37297%num)) (@Eref VarOrder.T (37296%num))) E37260 T37260.
 have H37265 := leaf choices phase te s (37265%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37292%num)) (@Eref VarOrder.T (37291%num))) E37265 T37265.
 have H37271 := leaf choices phase te s (37271%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37287%num)) (@Eref VarOrder.T (37286%num))) E37271 T37271.
 have H37277 := leaf choices phase te s (37277%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37282%num)) (@Eref VarOrder.T (37281%num))) E37277 T37277.
 have H37308 := leaf choices phase te s (37308%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37310%num)) (@Eref VarOrder.T (37309%num))) E37308 T37308.
 have H11486 := connect choices phase te s (11486%num) (11485%num) _ E11486 T11486 H11485.
 have H21310 := alias choices phase te s (21310%num) (11486%num) _ E21310 H11486.
 pose e37280 := choose s (37246%num) (Some (Store.acc (37308%num) s)) None.
 have H37280 := branch choices phase te s (37280%num) (37246%num) (37308%num) (21310%num) (Some (Store.acc (37308%num) s)) None old E37280 H37308 H21310.
 pose e37279 := choose s (30706%num) e37280 None.
 have H37279 := branch choices phase te s (37279%num) (30706%num) (37280%num) (21310%num) e37280 None old E37279 H37280 H21310.
 pose e37278 := choose s (30666%num) e37279 None.
 have H37278 := branch choices phase te s (37278%num) (30666%num) (37279%num) (21310%num) e37279 None old E37278 H37279 H21310.
 pose e37272 := choose s (30588%num) e37278 None.
 have H37272 := branch choices phase te s (37272%num) (30588%num) (37278%num) (21310%num) e37278 None old E37272 H37278 H21310.
 pose e37276 := choose s (29029%num) (Some (Store.acc (37277%num) s)) e37272.
 have H37276 := branch choices phase te s (37276%num) (29029%num) (37277%num) (37272%num) (Some (Store.acc (37277%num) s)) e37272 old E37276 H37277 H37272.
 pose e37275 := choose s (28545%num) e37276 e37272.
 have H37275 := branch choices phase te s (37275%num) (28545%num) (37276%num) (37272%num) e37276 e37272 old E37275 H37276 H37272.
 pose e37274 := choose s (28538%num) e37275 e37272.
 have H37274 := branch choices phase te s (37274%num) (28538%num) (37275%num) (37272%num) e37275 e37272 old E37274 H37275 H37272.
 pose e37273 := choose s (28500%num) e37274 e37272.
 have H37273 := branch choices phase te s (37273%num) (28500%num) (37274%num) (37272%num) e37274 e37272 old E37273 H37274 H37272.
 pose e37266 := choose s (28418%num) e37273 e37272.
 have H37266 := branch choices phase te s (37266%num) (28418%num) (37273%num) (37272%num) e37273 e37272 old E37266 H37273 H37272.
 pose e37270 := choose s (26859%num) (Some (Store.acc (37271%num) s)) e37266.
 have H37270 := branch choices phase te s (37270%num) (26859%num) (37271%num) (37266%num) (Some (Store.acc (37271%num) s)) e37266 old E37270 H37271 H37266.
 pose e37269 := choose s (26375%num) e37270 e37266.
 have H37269 := branch choices phase te s (37269%num) (26375%num) (37270%num) (37266%num) e37270 e37266 old E37269 H37270 H37266.
 pose e37268 := choose s (26368%num) e37269 e37266.
 have H37268 := branch choices phase te s (37268%num) (26368%num) (37269%num) (37266%num) e37269 e37266 old E37268 H37269 H37266.
 pose e37267 := choose s (26329%num) e37268 e37266.
 have H37267 := branch choices phase te s (37267%num) (26329%num) (37268%num) (37266%num) e37268 e37266 old E37267 H37268 H37266.
 pose e37261 := choose s (26247%num) e37267 e37266.
 have H37261 := branch choices phase te s (37261%num) (26247%num) (37267%num) (37266%num) e37267 e37266 old E37261 H37267 H37266.
 pose e37264 := choose s (24654%num) (Some (Store.acc (37265%num) s)) e37261.
 have H37264 := branch choices phase te s (37264%num) (24654%num) (37265%num) (37261%num) (Some (Store.acc (37265%num) s)) e37261 old E37264 H37265 H37261.
 pose e37263 := choose s (24168%num) e37264 e37261.
 have H37263 := branch choices phase te s (37263%num) (24168%num) (37264%num) (37261%num) e37264 e37261 old E37263 H37264 H37261.
 pose e37262 := choose s (24129%num) e37263 e37261.
 have H37262 := branch choices phase te s (37262%num) (24129%num) (37263%num) (37261%num) e37263 e37261 old E37262 H37263 H37261.
 pose e37255 := choose s (24051%num) e37262 e37261.
 have H37255 := branch choices phase te s (37255%num) (24051%num) (37262%num) (37261%num) e37262 e37261 old E37255 H37262 H37261.
 pose e37259 := choose s (22492%num) (Some (Store.acc (37260%num) s)) e37255.
 have H37259 := branch choices phase te s (37259%num) (22492%num) (37260%num) (37255%num) (Some (Store.acc (37260%num) s)) e37255 old E37259 H37260 H37255.
 pose e37258 := choose s (22008%num) e37259 e37255.
 have H37258 := branch choices phase te s (37258%num) (22008%num) (37259%num) (37255%num) e37259 e37255 old E37258 H37259 H37255.
 pose e37257 := choose s (22003%num) e37258 e37255.
 have H37257 := branch choices phase te s (37257%num) (22003%num) (37258%num) (37255%num) e37258 e37255 old E37257 H37258 H37255.
 pose e37256 := choose s (21965%num) e37257 e37255.
 have H37256 := branch choices phase te s (37256%num) (21965%num) (37257%num) (37255%num) e37257 e37255 old E37256 H37257 H37255.
 pose e37249 := choose s (21887%num) e37256 e37255.
 have H37249 := branch choices phase te s (37249%num) (21887%num) (37256%num) (37255%num) e37256 e37255 old E37249 H37256 H37255.
 pose e37253 := choose s (20160%num) (Some (Store.acc (37254%num) s)) e37249.
 have H37253 := branch choices phase te s (37253%num) (20160%num) (37254%num) (37249%num) (Some (Store.acc (37254%num) s)) e37249 old E37253 H37254 H37249.
 pose e37252 := choose s (19676%num) e37253 e37249.
 have H37252 := branch choices phase te s (37252%num) (19676%num) (37253%num) (37249%num) e37253 e37249 old E37252 H37253 H37249.
 pose e37251 := choose s (19670%num) e37252 e37249.
 have H37251 := branch choices phase te s (37251%num) (19670%num) (37252%num) (37249%num) e37252 e37249 old E37251 H37252 H37249.
 pose e37250 := choose s (19631%num) e37251 e37249.
 have H37250 := branch choices phase te s (37250%num) (19631%num) (37251%num) (37249%num) e37251 e37249 old E37250 H37251 H37249.
 pose e37248 := choose s (19553%num) e37250 e37249.
 have H37248 := branch choices phase te s (37248%num) (19553%num) (37250%num) (37249%num) e37250 e37249 old E37248 H37250 H37249.
 pose e37247 := choose s (11610%num) e37248 None.
 have H37247 := branch choices phase te s (37247%num) (11610%num) (37248%num) (21310%num) e37248 None old E37247 H37248 H21310.
 change (wire te s (37247%num) (resolve (pmpcfg1_write s) old)) in H37247.
 have H13746 := alias choices phase te s (13746%num) (37247%num) _ E13746 H37247.
 have H12559 := connect choices phase te s (12559%num) (13746%num) _ E12559 T12559 H13746.
 have H10481 := connect choices phase te s (10481%num) (12559%num) _ E10481 T10481 H12559.
 have H13450 : wire te s (13450%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13450%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13450 Logic.eq_refl.
 have H13449 := alias choices phase te s (13449%num) (13450%num) _ E13449 H13450.
 have H12035 := alias choices phase te s (12035%num) (13449%num) _ E12035 H13449.
 have H10370 := connect choices phase te s (10370%num) (9880%num) _ E10370 T10370 H9880.
 have H12034 := select choices phase te s (12034%num) (10430%num) (10370%num) (12559%num) _ _ E12034 H10370 H12559.
 have H79043 := leaf choices phase te s (79055%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79058%num)) (@Eref VarOrder.T (79057%num))) E79043 T79043.
 have H76665 := select choices phase te s (76677%num) (79056%num) (79055%num) (76561%num) _ _ E76665 H79043 H76549.
 split;first exact (Logic.eq_trans (proj2 H9880) (Logic.eq_sym D)).
 split;first exact (proj2 H10481).
 split;first exact H12035. split;last exact H76665.
 destruct H12034 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
End EventReplayPlainBasicPaths.
Module EventReplayPlainAddressPaths.
Import CSRPortData.CSRPortData CSRPortAddrWriteCones CSRPortAddrEdges.GroupWrites.
Lemma pmpaddr3_output choices phase te s :
 equations choices phase te s pmpaddr3_slice -> widths te pmpaddr3_widths ->
 TE.vtyp (76549%num) te = Fuint 64 -> TE.vtyp (76550%num) te = Fuint 64 ->
 TE.vtyp (11449%num) te = Fuint 64 ->
 Store.acc 76549%num s=norm (Store.acc 76549%num s) ->
 Store.acc 76550%num s=norm (Store.acc 76550%num s) ->
 Store.acc 11449%num s=norm (Store.acc 11449%num s) ->
 active s 10430%num=false ->
 Store.acc 9862%num s=Store.acc 76550%num s /\
 Store.acc 10463%num s=norm (resolve (pmpaddr3_write s) (Store.acc (11449%num) s)) /\
 wire te s 11999%num (zeros 64) /\
 wire te s 11998%num (resolve (pmpaddr3_write s) (Store.acc (11449%num) s)) /\
 wire te s 76671%num (choose s 79132%num (Store.acc 79131%num s) (Store.acc 76549%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76537:wire te s 76549%num (Store.acc 76549%num s):=conj Tv V.
 have H76538:wire te s 76550%num (Store.acc 76550%num s):=conj Td D.
 have H11449:wire te s 11449%num (Store.acc 11449%num s):=conj Tr R.
 pose old:=Store.acc 11449%num s.
 destruct T as [T9862 T].
 destruct T as [T9452 T].
 destruct T as [T8086 T].
 destruct T as [T8810 T].
 destruct T as [T76304 T].
 destruct T as [T10463 T].
 destruct T as [T12529 T].
 destruct T as [T35976 T].
 destruct T as [T35982 T].
 destruct T as [T35987 T].
 destruct T as [T35993 T].
 destruct T as [T35999 T].
 destruct T as [T36030 T].
 destruct T as [T11450 T].
 destruct T as [T10352 T].
 destruct T as [T79119 T].
 destruct E as [E76875 E].
 destruct E as [E76304 E].
 destruct E as [E8810 E].
 destruct E as [E8085 E].
 destruct E as [E8086 E].
 destruct E as [E9451 E].
 destruct E as [E9452 E].
 destruct E as [E9862 E].
 destruct E as [E35976 E].
 destruct E as [E35982 E].
 destruct E as [E35987 E].
 destruct E as [E35993 E].
 destruct E as [E35999 E].
 destruct E as [E36030 E].
 destruct E as [E11450 E].
 destruct E as [E21256 E].
 destruct E as [E36002 E].
 destruct E as [E36001 E].
 destruct E as [E36000 E].
 destruct E as [E35994 E].
 destruct E as [E35998 E].
 destruct E as [E35997 E].
 destruct E as [E35996 E].
 destruct E as [E35995 E].
 destruct E as [E35988 E].
 destruct E as [E35992 E].
 destruct E as [E35991 E].
 destruct E as [E35990 E].
 destruct E as [E35989 E].
 destruct E as [E35983 E].
 destruct E as [E35986 E].
 destruct E as [E35985 E].
 destruct E as [E35984 E].
 destruct E as [E35977 E].
 destruct E as [E35981 E].
 destruct E as [E35980 E].
 destruct E as [E35979 E].
 destruct E as [E35978 E].
 destruct E as [E35971 E].
 destruct E as [E35975 E].
 destruct E as [E35974 E].
 destruct E as [E35973 E].
 destruct E as [E35972 E].
 destruct E as [E35970 E].
 destruct E as [E35969 E].
 destruct E as [E13728 E].
 destruct E as [E12529 E].
 destruct E as [E10463 E].
 destruct E as [E9957 E].
 destruct E as [E13414 E].
 destruct E as [E13413 E].
 destruct E as [E11999 E].
 destruct E as [E10352 E].
 destruct E as [E11998 E].
 destruct E as [E79119 E].
 destruct E as [E76659 E].
 have H76875 := alias choices phase te s (76887%num) (76550%num) _ E76875 H76538.
 have H76304 := connect choices phase te s (76316%num) (76887%num) _ E76304 T76304 H76875.
 have H8810 := connect choices phase te s (8810%num) (76316%num) _ E8810 T8810 H76304.
 have H8085 := alias choices phase te s (8085%num) (8810%num) _ E8085 H8810.
 have H8086 := connect choices phase te s (8086%num) (8085%num) _ E8086 T8086 H8085.
 have H9451 := alias choices phase te s (9451%num) (8086%num) _ E9451 H8086.
 have H9452 := connect choices phase te s (9452%num) (9451%num) _ E9452 T9452 H9451.
 have H9862 := connect choices phase te s (9862%num) (9452%num) _ E9862 T9862 H9452.
 have H35976 := leaf choices phase te s (35976%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36024%num)) (@Eref VarOrder.T (36023%num))) E35976 T35976.
 have H35982 := leaf choices phase te s (35982%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36019%num)) (@Eref VarOrder.T (36018%num))) E35982 T35982.
 have H35987 := leaf choices phase te s (35987%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36014%num)) (@Eref VarOrder.T (36013%num))) E35987 T35987.
 have H35993 := leaf choices phase te s (35993%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36009%num)) (@Eref VarOrder.T (36008%num))) E35993 T35993.
 have H35999 := leaf choices phase te s (35999%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36004%num)) (@Eref VarOrder.T (36003%num))) E35999 T35999.
 have H36030 := leaf choices phase te s (36030%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36032%num)) (@Eref VarOrder.T (36031%num))) E36030 T36030.
 have H11450 := connect choices phase te s (11450%num) (11449%num) _ E11450 T11450 H11449.
 have H21256 := alias choices phase te s (21256%num) (11450%num) _ E21256 H11450.
 pose e36002 := choose s (35968%num) (Some (Store.acc (36030%num) s)) None.
 have H36002 := branch choices phase te s (36002%num) (35968%num) (36030%num) (21256%num) (Some (Store.acc (36030%num) s)) None old E36002 H36030 H21256.
 pose e36001 := choose s (30706%num) e36002 None.
 have H36001 := branch choices phase te s (36001%num) (30706%num) (36002%num) (21256%num) e36002 None old E36001 H36002 H21256.
 pose e36000 := choose s (30666%num) e36001 None.
 have H36000 := branch choices phase te s (36000%num) (30666%num) (36001%num) (21256%num) e36001 None old E36000 H36001 H21256.
 pose e35994 := choose s (30588%num) e36000 None.
 have H35994 := branch choices phase te s (35994%num) (30588%num) (36000%num) (21256%num) e36000 None old E35994 H36000 H21256.
 pose e35998 := choose s (28939%num) (Some (Store.acc (35999%num) s)) e35994.
 have H35998 := branch choices phase te s (35998%num) (28939%num) (35999%num) (35994%num) (Some (Store.acc (35999%num) s)) e35994 old E35998 H35999 H35994.
 pose e35997 := choose s (28545%num) e35998 e35994.
 have H35997 := branch choices phase te s (35997%num) (28545%num) (35998%num) (35994%num) e35998 e35994 old E35997 H35998 H35994.
 pose e35996 := choose s (28538%num) e35997 e35994.
 have H35996 := branch choices phase te s (35996%num) (28538%num) (35997%num) (35994%num) e35997 e35994 old E35996 H35997 H35994.
 pose e35995 := choose s (28500%num) e35996 e35994.
 have H35995 := branch choices phase te s (35995%num) (28500%num) (35996%num) (35994%num) e35996 e35994 old E35995 H35996 H35994.
 pose e35988 := choose s (28418%num) e35995 e35994.
 have H35988 := branch choices phase te s (35988%num) (28418%num) (35995%num) (35994%num) e35995 e35994 old E35988 H35995 H35994.
 pose e35992 := choose s (26769%num) (Some (Store.acc (35993%num) s)) e35988.
 have H35992 := branch choices phase te s (35992%num) (26769%num) (35993%num) (35988%num) (Some (Store.acc (35993%num) s)) e35988 old E35992 H35993 H35988.
 pose e35991 := choose s (26375%num) e35992 e35988.
 have H35991 := branch choices phase te s (35991%num) (26375%num) (35992%num) (35988%num) e35992 e35988 old E35991 H35992 H35988.
 pose e35990 := choose s (26368%num) e35991 e35988.
 have H35990 := branch choices phase te s (35990%num) (26368%num) (35991%num) (35988%num) e35991 e35988 old E35990 H35991 H35988.
 pose e35989 := choose s (26329%num) e35990 e35988.
 have H35989 := branch choices phase te s (35989%num) (26329%num) (35990%num) (35988%num) e35990 e35988 old E35989 H35990 H35988.
 pose e35983 := choose s (26247%num) e35989 e35988.
 have H35983 := branch choices phase te s (35983%num) (26247%num) (35989%num) (35988%num) e35989 e35988 old E35983 H35989 H35988.
 pose e35986 := choose s (24564%num) (Some (Store.acc (35987%num) s)) e35983.
 have H35986 := branch choices phase te s (35986%num) (24564%num) (35987%num) (35983%num) (Some (Store.acc (35987%num) s)) e35983 old E35986 H35987 H35983.
 pose e35985 := choose s (24168%num) e35986 e35983.
 have H35985 := branch choices phase te s (35985%num) (24168%num) (35986%num) (35983%num) e35986 e35983 old E35985 H35986 H35983.
 pose e35984 := choose s (24129%num) e35985 e35983.
 have H35984 := branch choices phase te s (35984%num) (24129%num) (35985%num) (35983%num) e35985 e35983 old E35984 H35985 H35983.
 pose e35977 := choose s (24051%num) e35984 e35983.
 have H35977 := branch choices phase te s (35977%num) (24051%num) (35984%num) (35983%num) e35984 e35983 old E35977 H35984 H35983.
 pose e35981 := choose s (22402%num) (Some (Store.acc (35982%num) s)) e35977.
 have H35981 := branch choices phase te s (35981%num) (22402%num) (35982%num) (35977%num) (Some (Store.acc (35982%num) s)) e35977 old E35981 H35982 H35977.
 pose e35980 := choose s (22008%num) e35981 e35977.
 have H35980 := branch choices phase te s (35980%num) (22008%num) (35981%num) (35977%num) e35981 e35977 old E35980 H35981 H35977.
 pose e35979 := choose s (22003%num) e35980 e35977.
 have H35979 := branch choices phase te s (35979%num) (22003%num) (35980%num) (35977%num) e35980 e35977 old E35979 H35980 H35977.
 pose e35978 := choose s (21965%num) e35979 e35977.
 have H35978 := branch choices phase te s (35978%num) (21965%num) (35979%num) (35977%num) e35979 e35977 old E35978 H35979 H35977.
 pose e35971 := choose s (21887%num) e35978 e35977.
 have H35971 := branch choices phase te s (35971%num) (21887%num) (35978%num) (35977%num) e35978 e35977 old E35971 H35978 H35977.
 pose e35975 := choose s (20070%num) (Some (Store.acc (35976%num) s)) e35971.
 have H35975 := branch choices phase te s (35975%num) (20070%num) (35976%num) (35971%num) (Some (Store.acc (35976%num) s)) e35971 old E35975 H35976 H35971.
 pose e35974 := choose s (19676%num) e35975 e35971.
 have H35974 := branch choices phase te s (35974%num) (19676%num) (35975%num) (35971%num) e35975 e35971 old E35974 H35975 H35971.
 pose e35973 := choose s (19670%num) e35974 e35971.
 have H35973 := branch choices phase te s (35973%num) (19670%num) (35974%num) (35971%num) e35974 e35971 old E35973 H35974 H35971.
 pose e35972 := choose s (19631%num) e35973 e35971.
 have H35972 := branch choices phase te s (35972%num) (19631%num) (35973%num) (35971%num) e35973 e35971 old E35972 H35973 H35971.
 pose e35970 := choose s (19553%num) e35972 e35971.
 have H35970 := branch choices phase te s (35970%num) (19553%num) (35972%num) (35971%num) e35972 e35971 old E35970 H35972 H35971.
 pose e35969 := choose s (11610%num) e35970 None.
 have H35969 := branch choices phase te s (35969%num) (11610%num) (35970%num) (21256%num) e35970 None old E35969 H35970 H21256.
 change (wire te s (35969%num) (resolve (pmpaddr3_write s) old)) in H35969.
 have H13728 := alias choices phase te s (13728%num) (35969%num) _ E13728 H35969.
 have H12529 := connect choices phase te s (12529%num) (13728%num) _ E12529 T12529 H13728.
 have H10463 := connect choices phase te s (10463%num) (12529%num) _ E10463 T10463 H12529.
 have H13414 : wire te s (13414%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13414%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13414 Logic.eq_refl.
 have H13413 := alias choices phase te s (13413%num) (13414%num) _ E13413 H13414.
 have H11999 := alias choices phase te s (11999%num) (13413%num) _ E11999 H13413.
 have H10352 := connect choices phase te s (10352%num) (9862%num) _ E10352 T10352 H9862.
 have H11998 := select choices phase te s (11998%num) (10430%num) (10352%num) (12529%num) _ _ E11998 H10352 H12529.
 have H79119 := leaf choices phase te s (79131%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79134%num)) (@Eref VarOrder.T (79133%num))) E79119 T79119.
 have H76659 := select choices phase te s (76671%num) (79132%num) (79131%num) (76549%num) _ _ E76659 H79119 H76537.
 split;first exact (Logic.eq_trans (proj2 H9862) (Logic.eq_sym D)).
 split;first exact (proj2 H10463).
 split;first exact H11999. split;last exact H76659.
 destruct H11998 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpaddr2_output choices phase te s :
 equations choices phase te s pmpaddr2_slice -> widths te pmpaddr2_widths ->
 TE.vtyp (76551%num) te = Fuint 64 -> TE.vtyp (76552%num) te = Fuint 64 ->
 TE.vtyp (11451%num) te = Fuint 64 ->
 Store.acc 76551%num s=norm (Store.acc 76551%num s) ->
 Store.acc 76552%num s=norm (Store.acc 76552%num s) ->
 Store.acc 11451%num s=norm (Store.acc 11451%num s) ->
 active s 10430%num=false ->
 Store.acc 9863%num s=Store.acc 76552%num s /\
 Store.acc 10466%num s=norm (resolve (pmpaddr2_write s) (Store.acc (11451%num) s)) /\
 wire te s 12001%num (zeros 64) /\
 wire te s 12000%num (resolve (pmpaddr2_write s) (Store.acc (11451%num) s)) /\
 wire te s 76672%num (choose s 79063%num (Store.acc 79062%num s) (Store.acc 76551%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76539:wire te s 76551%num (Store.acc 76551%num s):=conj Tv V.
 have H76540:wire te s 76552%num (Store.acc 76552%num s):=conj Td D.
 have H11451:wire te s 11451%num (Store.acc 11451%num s):=conj Tr R.
 pose old:=Store.acc 11451%num s.
 destruct T as [T9863 T].
 destruct T as [T9454 T].
 destruct T as [T8088 T].
 destruct T as [T8811 T].
 destruct T as [T76305 T].
 destruct T as [T10466 T].
 destruct T as [T12530 T].
 destruct T as [T36047 T].
 destruct T as [T36053 T].
 destruct T as [T36058 T].
 destruct T as [T36064 T].
 destruct T as [T36070 T].
 destruct T as [T36101 T].
 destruct T as [T11452 T].
 destruct T as [T10353 T].
 destruct T as [T79050 T].
 destruct E as [E76876 E].
 destruct E as [E76305 E].
 destruct E as [E8811 E].
 destruct E as [E8087 E].
 destruct E as [E8088 E].
 destruct E as [E9453 E].
 destruct E as [E9454 E].
 destruct E as [E9863 E].
 destruct E as [E36047 E].
 destruct E as [E36053 E].
 destruct E as [E36058 E].
 destruct E as [E36064 E].
 destruct E as [E36070 E].
 destruct E as [E36101 E].
 destruct E as [E11452 E].
 destruct E as [E21259 E].
 destruct E as [E36073 E].
 destruct E as [E36072 E].
 destruct E as [E36071 E].
 destruct E as [E36065 E].
 destruct E as [E36069 E].
 destruct E as [E36068 E].
 destruct E as [E36067 E].
 destruct E as [E36066 E].
 destruct E as [E36059 E].
 destruct E as [E36063 E].
 destruct E as [E36062 E].
 destruct E as [E36061 E].
 destruct E as [E36060 E].
 destruct E as [E36054 E].
 destruct E as [E36057 E].
 destruct E as [E36056 E].
 destruct E as [E36055 E].
 destruct E as [E36048 E].
 destruct E as [E36052 E].
 destruct E as [E36051 E].
 destruct E as [E36050 E].
 destruct E as [E36049 E].
 destruct E as [E36042 E].
 destruct E as [E36046 E].
 destruct E as [E36045 E].
 destruct E as [E36044 E].
 destruct E as [E36043 E].
 destruct E as [E36041 E].
 destruct E as [E36040 E].
 destruct E as [E13729 E].
 destruct E as [E12530 E].
 destruct E as [E10466 E].
 destruct E as [E9960 E].
 destruct E as [E13416 E].
 destruct E as [E13415 E].
 destruct E as [E12001 E].
 destruct E as [E10353 E].
 destruct E as [E12000 E].
 destruct E as [E79050 E].
 destruct E as [E76660 E].
 have H76876 := alias choices phase te s (76888%num) (76552%num) _ E76876 H76540.
 have H76305 := connect choices phase te s (76317%num) (76888%num) _ E76305 T76305 H76876.
 have H8811 := connect choices phase te s (8811%num) (76317%num) _ E8811 T8811 H76305.
 have H8087 := alias choices phase te s (8087%num) (8811%num) _ E8087 H8811.
 have H8088 := connect choices phase te s (8088%num) (8087%num) _ E8088 T8088 H8087.
 have H9453 := alias choices phase te s (9453%num) (8088%num) _ E9453 H8088.
 have H9454 := connect choices phase te s (9454%num) (9453%num) _ E9454 T9454 H9453.
 have H9863 := connect choices phase te s (9863%num) (9454%num) _ E9863 T9863 H9454.
 have H36047 := leaf choices phase te s (36047%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36095%num)) (@Eref VarOrder.T (36094%num))) E36047 T36047.
 have H36053 := leaf choices phase te s (36053%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36090%num)) (@Eref VarOrder.T (36089%num))) E36053 T36053.
 have H36058 := leaf choices phase te s (36058%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36085%num)) (@Eref VarOrder.T (36084%num))) E36058 T36058.
 have H36064 := leaf choices phase te s (36064%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36080%num)) (@Eref VarOrder.T (36079%num))) E36064 T36064.
 have H36070 := leaf choices phase te s (36070%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36075%num)) (@Eref VarOrder.T (36074%num))) E36070 T36070.
 have H36101 := leaf choices phase te s (36101%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36103%num)) (@Eref VarOrder.T (36102%num))) E36101 T36101.
 have H11452 := connect choices phase te s (11452%num) (11451%num) _ E11452 T11452 H11451.
 have H21259 := alias choices phase te s (21259%num) (11452%num) _ E21259 H11452.
 pose e36073 := choose s (36039%num) (Some (Store.acc (36101%num) s)) None.
 have H36073 := branch choices phase te s (36073%num) (36039%num) (36101%num) (21259%num) (Some (Store.acc (36101%num) s)) None old E36073 H36101 H21259.
 pose e36072 := choose s (30706%num) e36073 None.
 have H36072 := branch choices phase te s (36072%num) (30706%num) (36073%num) (21259%num) e36073 None old E36072 H36073 H21259.
 pose e36071 := choose s (30666%num) e36072 None.
 have H36071 := branch choices phase te s (36071%num) (30666%num) (36072%num) (21259%num) e36072 None old E36071 H36072 H21259.
 pose e36065 := choose s (30588%num) e36071 None.
 have H36065 := branch choices phase te s (36065%num) (30588%num) (36071%num) (21259%num) e36071 None old E36065 H36071 H21259.
 pose e36069 := choose s (28944%num) (Some (Store.acc (36070%num) s)) e36065.
 have H36069 := branch choices phase te s (36069%num) (28944%num) (36070%num) (36065%num) (Some (Store.acc (36070%num) s)) e36065 old E36069 H36070 H36065.
 pose e36068 := choose s (28545%num) e36069 e36065.
 have H36068 := branch choices phase te s (36068%num) (28545%num) (36069%num) (36065%num) e36069 e36065 old E36068 H36069 H36065.
 pose e36067 := choose s (28538%num) e36068 e36065.
 have H36067 := branch choices phase te s (36067%num) (28538%num) (36068%num) (36065%num) e36068 e36065 old E36067 H36068 H36065.
 pose e36066 := choose s (28500%num) e36067 e36065.
 have H36066 := branch choices phase te s (36066%num) (28500%num) (36067%num) (36065%num) e36067 e36065 old E36066 H36067 H36065.
 pose e36059 := choose s (28418%num) e36066 e36065.
 have H36059 := branch choices phase te s (36059%num) (28418%num) (36066%num) (36065%num) e36066 e36065 old E36059 H36066 H36065.
 pose e36063 := choose s (26774%num) (Some (Store.acc (36064%num) s)) e36059.
 have H36063 := branch choices phase te s (36063%num) (26774%num) (36064%num) (36059%num) (Some (Store.acc (36064%num) s)) e36059 old E36063 H36064 H36059.
 pose e36062 := choose s (26375%num) e36063 e36059.
 have H36062 := branch choices phase te s (36062%num) (26375%num) (36063%num) (36059%num) e36063 e36059 old E36062 H36063 H36059.
 pose e36061 := choose s (26368%num) e36062 e36059.
 have H36061 := branch choices phase te s (36061%num) (26368%num) (36062%num) (36059%num) e36062 e36059 old E36061 H36062 H36059.
 pose e36060 := choose s (26329%num) e36061 e36059.
 have H36060 := branch choices phase te s (36060%num) (26329%num) (36061%num) (36059%num) e36061 e36059 old E36060 H36061 H36059.
 pose e36054 := choose s (26247%num) e36060 e36059.
 have H36054 := branch choices phase te s (36054%num) (26247%num) (36060%num) (36059%num) e36060 e36059 old E36054 H36060 H36059.
 pose e36057 := choose s (24569%num) (Some (Store.acc (36058%num) s)) e36054.
 have H36057 := branch choices phase te s (36057%num) (24569%num) (36058%num) (36054%num) (Some (Store.acc (36058%num) s)) e36054 old E36057 H36058 H36054.
 pose e36056 := choose s (24168%num) e36057 e36054.
 have H36056 := branch choices phase te s (36056%num) (24168%num) (36057%num) (36054%num) e36057 e36054 old E36056 H36057 H36054.
 pose e36055 := choose s (24129%num) e36056 e36054.
 have H36055 := branch choices phase te s (36055%num) (24129%num) (36056%num) (36054%num) e36056 e36054 old E36055 H36056 H36054.
 pose e36048 := choose s (24051%num) e36055 e36054.
 have H36048 := branch choices phase te s (36048%num) (24051%num) (36055%num) (36054%num) e36055 e36054 old E36048 H36055 H36054.
 pose e36052 := choose s (22407%num) (Some (Store.acc (36053%num) s)) e36048.
 have H36052 := branch choices phase te s (36052%num) (22407%num) (36053%num) (36048%num) (Some (Store.acc (36053%num) s)) e36048 old E36052 H36053 H36048.
 pose e36051 := choose s (22008%num) e36052 e36048.
 have H36051 := branch choices phase te s (36051%num) (22008%num) (36052%num) (36048%num) e36052 e36048 old E36051 H36052 H36048.
 pose e36050 := choose s (22003%num) e36051 e36048.
 have H36050 := branch choices phase te s (36050%num) (22003%num) (36051%num) (36048%num) e36051 e36048 old E36050 H36051 H36048.
 pose e36049 := choose s (21965%num) e36050 e36048.
 have H36049 := branch choices phase te s (36049%num) (21965%num) (36050%num) (36048%num) e36050 e36048 old E36049 H36050 H36048.
 pose e36042 := choose s (21887%num) e36049 e36048.
 have H36042 := branch choices phase te s (36042%num) (21887%num) (36049%num) (36048%num) e36049 e36048 old E36042 H36049 H36048.
 pose e36046 := choose s (20075%num) (Some (Store.acc (36047%num) s)) e36042.
 have H36046 := branch choices phase te s (36046%num) (20075%num) (36047%num) (36042%num) (Some (Store.acc (36047%num) s)) e36042 old E36046 H36047 H36042.
 pose e36045 := choose s (19676%num) e36046 e36042.
 have H36045 := branch choices phase te s (36045%num) (19676%num) (36046%num) (36042%num) e36046 e36042 old E36045 H36046 H36042.
 pose e36044 := choose s (19670%num) e36045 e36042.
 have H36044 := branch choices phase te s (36044%num) (19670%num) (36045%num) (36042%num) e36045 e36042 old E36044 H36045 H36042.
 pose e36043 := choose s (19631%num) e36044 e36042.
 have H36043 := branch choices phase te s (36043%num) (19631%num) (36044%num) (36042%num) e36044 e36042 old E36043 H36044 H36042.
 pose e36041 := choose s (19553%num) e36043 e36042.
 have H36041 := branch choices phase te s (36041%num) (19553%num) (36043%num) (36042%num) e36043 e36042 old E36041 H36043 H36042.
 pose e36040 := choose s (11610%num) e36041 None.
 have H36040 := branch choices phase te s (36040%num) (11610%num) (36041%num) (21259%num) e36041 None old E36040 H36041 H21259.
 change (wire te s (36040%num) (resolve (pmpaddr2_write s) old)) in H36040.
 have H13729 := alias choices phase te s (13729%num) (36040%num) _ E13729 H36040.
 have H12530 := connect choices phase te s (12530%num) (13729%num) _ E12530 T12530 H13729.
 have H10466 := connect choices phase te s (10466%num) (12530%num) _ E10466 T10466 H12530.
 have H13416 : wire te s (13416%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13416%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13416 Logic.eq_refl.
 have H13415 := alias choices phase te s (13415%num) (13416%num) _ E13415 H13416.
 have H12001 := alias choices phase te s (12001%num) (13415%num) _ E12001 H13415.
 have H10353 := connect choices phase te s (10353%num) (9863%num) _ E10353 T10353 H9863.
 have H12000 := select choices phase te s (12000%num) (10430%num) (10353%num) (12530%num) _ _ E12000 H10353 H12530.
 have H79050 := leaf choices phase te s (79062%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79065%num)) (@Eref VarOrder.T (79064%num))) E79050 T79050.
 have H76660 := select choices phase te s (76672%num) (79063%num) (79062%num) (76551%num) _ _ E76660 H79050 H76539.
 split;first exact (Logic.eq_trans (proj2 H9863) (Logic.eq_sym D)).
 split;first exact (proj2 H10466).
 split;first exact H12001. split;last exact H76660.
 destruct H12000 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpaddr1_output choices phase te s :
 equations choices phase te s pmpaddr1_slice -> widths te pmpaddr1_widths ->
 TE.vtyp (76553%num) te = Fuint 64 -> TE.vtyp (76554%num) te = Fuint 64 ->
 TE.vtyp (11453%num) te = Fuint 64 ->
 Store.acc 76553%num s=norm (Store.acc 76553%num s) ->
 Store.acc 76554%num s=norm (Store.acc 76554%num s) ->
 Store.acc 11453%num s=norm (Store.acc 11453%num s) ->
 active s 10430%num=false ->
 Store.acc 9864%num s=Store.acc 76554%num s /\
 Store.acc 10469%num s=norm (resolve (pmpaddr1_write s) (Store.acc (11453%num) s)) /\
 wire te s 12003%num (zeros 64) /\
 wire te s 12002%num (resolve (pmpaddr1_write s) (Store.acc (11453%num) s)) /\
 wire te s 76673%num (choose s 79228%num (Store.acc 79227%num s) (Store.acc 76553%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76541:wire te s 76553%num (Store.acc 76553%num s):=conj Tv V.
 have H76542:wire te s 76554%num (Store.acc 76554%num s):=conj Td D.
 have H11453:wire te s 11453%num (Store.acc 11453%num s):=conj Tr R.
 pose old:=Store.acc 11453%num s.
 destruct T as [T9864 T].
 destruct T as [T9456 T].
 destruct T as [T8090 T].
 destruct T as [T8812 T].
 destruct T as [T76306 T].
 destruct T as [T10469 T].
 destruct T as [T12531 T].
 destruct T as [T36118 T].
 destruct T as [T36124 T].
 destruct T as [T36129 T].
 destruct T as [T36135 T].
 destruct T as [T36141 T].
 destruct T as [T36172 T].
 destruct T as [T11454 T].
 destruct T as [T10354 T].
 destruct T as [T79215 T].
 destruct E as [E76877 E].
 destruct E as [E76306 E].
 destruct E as [E8812 E].
 destruct E as [E8089 E].
 destruct E as [E8090 E].
 destruct E as [E9455 E].
 destruct E as [E9456 E].
 destruct E as [E9864 E].
 destruct E as [E36118 E].
 destruct E as [E36124 E].
 destruct E as [E36129 E].
 destruct E as [E36135 E].
 destruct E as [E36141 E].
 destruct E as [E36172 E].
 destruct E as [E11454 E].
 destruct E as [E21262 E].
 destruct E as [E36144 E].
 destruct E as [E36143 E].
 destruct E as [E36142 E].
 destruct E as [E36136 E].
 destruct E as [E36140 E].
 destruct E as [E36139 E].
 destruct E as [E36138 E].
 destruct E as [E36137 E].
 destruct E as [E36130 E].
 destruct E as [E36134 E].
 destruct E as [E36133 E].
 destruct E as [E36132 E].
 destruct E as [E36131 E].
 destruct E as [E36125 E].
 destruct E as [E36128 E].
 destruct E as [E36127 E].
 destruct E as [E36126 E].
 destruct E as [E36119 E].
 destruct E as [E36123 E].
 destruct E as [E36122 E].
 destruct E as [E36121 E].
 destruct E as [E36120 E].
 destruct E as [E36113 E].
 destruct E as [E36117 E].
 destruct E as [E36116 E].
 destruct E as [E36115 E].
 destruct E as [E36114 E].
 destruct E as [E36112 E].
 destruct E as [E36111 E].
 destruct E as [E13730 E].
 destruct E as [E12531 E].
 destruct E as [E10469 E].
 destruct E as [E9962 E].
 destruct E as [E13418 E].
 destruct E as [E13417 E].
 destruct E as [E12003 E].
 destruct E as [E10354 E].
 destruct E as [E12002 E].
 destruct E as [E79215 E].
 destruct E as [E76661 E].
 have H76877 := alias choices phase te s (76889%num) (76554%num) _ E76877 H76542.
 have H76306 := connect choices phase te s (76318%num) (76889%num) _ E76306 T76306 H76877.
 have H8812 := connect choices phase te s (8812%num) (76318%num) _ E8812 T8812 H76306.
 have H8089 := alias choices phase te s (8089%num) (8812%num) _ E8089 H8812.
 have H8090 := connect choices phase te s (8090%num) (8089%num) _ E8090 T8090 H8089.
 have H9455 := alias choices phase te s (9455%num) (8090%num) _ E9455 H8090.
 have H9456 := connect choices phase te s (9456%num) (9455%num) _ E9456 T9456 H9455.
 have H9864 := connect choices phase te s (9864%num) (9456%num) _ E9864 T9864 H9456.
 have H36118 := leaf choices phase te s (36118%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36166%num)) (@Eref VarOrder.T (36165%num))) E36118 T36118.
 have H36124 := leaf choices phase te s (36124%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36161%num)) (@Eref VarOrder.T (36160%num))) E36124 T36124.
 have H36129 := leaf choices phase te s (36129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36156%num)) (@Eref VarOrder.T (36155%num))) E36129 T36129.
 have H36135 := leaf choices phase te s (36135%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36151%num)) (@Eref VarOrder.T (36150%num))) E36135 T36135.
 have H36141 := leaf choices phase te s (36141%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36146%num)) (@Eref VarOrder.T (36145%num))) E36141 T36141.
 have H36172 := leaf choices phase te s (36172%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36174%num)) (@Eref VarOrder.T (36173%num))) E36172 T36172.
 have H11454 := connect choices phase te s (11454%num) (11453%num) _ E11454 T11454 H11453.
 have H21262 := alias choices phase te s (21262%num) (11454%num) _ E21262 H11454.
 pose e36144 := choose s (36110%num) (Some (Store.acc (36172%num) s)) None.
 have H36144 := branch choices phase te s (36144%num) (36110%num) (36172%num) (21262%num) (Some (Store.acc (36172%num) s)) None old E36144 H36172 H21262.
 pose e36143 := choose s (30706%num) e36144 None.
 have H36143 := branch choices phase te s (36143%num) (30706%num) (36144%num) (21262%num) e36144 None old E36143 H36144 H21262.
 pose e36142 := choose s (30666%num) e36143 None.
 have H36142 := branch choices phase te s (36142%num) (30666%num) (36143%num) (21262%num) e36143 None old E36142 H36143 H21262.
 pose e36136 := choose s (30588%num) e36142 None.
 have H36136 := branch choices phase te s (36136%num) (30588%num) (36142%num) (21262%num) e36142 None old E36136 H36142 H21262.
 pose e36140 := choose s (28949%num) (Some (Store.acc (36141%num) s)) e36136.
 have H36140 := branch choices phase te s (36140%num) (28949%num) (36141%num) (36136%num) (Some (Store.acc (36141%num) s)) e36136 old E36140 H36141 H36136.
 pose e36139 := choose s (28545%num) e36140 e36136.
 have H36139 := branch choices phase te s (36139%num) (28545%num) (36140%num) (36136%num) e36140 e36136 old E36139 H36140 H36136.
 pose e36138 := choose s (28538%num) e36139 e36136.
 have H36138 := branch choices phase te s (36138%num) (28538%num) (36139%num) (36136%num) e36139 e36136 old E36138 H36139 H36136.
 pose e36137 := choose s (28500%num) e36138 e36136.
 have H36137 := branch choices phase te s (36137%num) (28500%num) (36138%num) (36136%num) e36138 e36136 old E36137 H36138 H36136.
 pose e36130 := choose s (28418%num) e36137 e36136.
 have H36130 := branch choices phase te s (36130%num) (28418%num) (36137%num) (36136%num) e36137 e36136 old E36130 H36137 H36136.
 pose e36134 := choose s (26779%num) (Some (Store.acc (36135%num) s)) e36130.
 have H36134 := branch choices phase te s (36134%num) (26779%num) (36135%num) (36130%num) (Some (Store.acc (36135%num) s)) e36130 old E36134 H36135 H36130.
 pose e36133 := choose s (26375%num) e36134 e36130.
 have H36133 := branch choices phase te s (36133%num) (26375%num) (36134%num) (36130%num) e36134 e36130 old E36133 H36134 H36130.
 pose e36132 := choose s (26368%num) e36133 e36130.
 have H36132 := branch choices phase te s (36132%num) (26368%num) (36133%num) (36130%num) e36133 e36130 old E36132 H36133 H36130.
 pose e36131 := choose s (26329%num) e36132 e36130.
 have H36131 := branch choices phase te s (36131%num) (26329%num) (36132%num) (36130%num) e36132 e36130 old E36131 H36132 H36130.
 pose e36125 := choose s (26247%num) e36131 e36130.
 have H36125 := branch choices phase te s (36125%num) (26247%num) (36131%num) (36130%num) e36131 e36130 old E36125 H36131 H36130.
 pose e36128 := choose s (24574%num) (Some (Store.acc (36129%num) s)) e36125.
 have H36128 := branch choices phase te s (36128%num) (24574%num) (36129%num) (36125%num) (Some (Store.acc (36129%num) s)) e36125 old E36128 H36129 H36125.
 pose e36127 := choose s (24168%num) e36128 e36125.
 have H36127 := branch choices phase te s (36127%num) (24168%num) (36128%num) (36125%num) e36128 e36125 old E36127 H36128 H36125.
 pose e36126 := choose s (24129%num) e36127 e36125.
 have H36126 := branch choices phase te s (36126%num) (24129%num) (36127%num) (36125%num) e36127 e36125 old E36126 H36127 H36125.
 pose e36119 := choose s (24051%num) e36126 e36125.
 have H36119 := branch choices phase te s (36119%num) (24051%num) (36126%num) (36125%num) e36126 e36125 old E36119 H36126 H36125.
 pose e36123 := choose s (22412%num) (Some (Store.acc (36124%num) s)) e36119.
 have H36123 := branch choices phase te s (36123%num) (22412%num) (36124%num) (36119%num) (Some (Store.acc (36124%num) s)) e36119 old E36123 H36124 H36119.
 pose e36122 := choose s (22008%num) e36123 e36119.
 have H36122 := branch choices phase te s (36122%num) (22008%num) (36123%num) (36119%num) e36123 e36119 old E36122 H36123 H36119.
 pose e36121 := choose s (22003%num) e36122 e36119.
 have H36121 := branch choices phase te s (36121%num) (22003%num) (36122%num) (36119%num) e36122 e36119 old E36121 H36122 H36119.
 pose e36120 := choose s (21965%num) e36121 e36119.
 have H36120 := branch choices phase te s (36120%num) (21965%num) (36121%num) (36119%num) e36121 e36119 old E36120 H36121 H36119.
 pose e36113 := choose s (21887%num) e36120 e36119.
 have H36113 := branch choices phase te s (36113%num) (21887%num) (36120%num) (36119%num) e36120 e36119 old E36113 H36120 H36119.
 pose e36117 := choose s (20080%num) (Some (Store.acc (36118%num) s)) e36113.
 have H36117 := branch choices phase te s (36117%num) (20080%num) (36118%num) (36113%num) (Some (Store.acc (36118%num) s)) e36113 old E36117 H36118 H36113.
 pose e36116 := choose s (19676%num) e36117 e36113.
 have H36116 := branch choices phase te s (36116%num) (19676%num) (36117%num) (36113%num) e36117 e36113 old E36116 H36117 H36113.
 pose e36115 := choose s (19670%num) e36116 e36113.
 have H36115 := branch choices phase te s (36115%num) (19670%num) (36116%num) (36113%num) e36116 e36113 old E36115 H36116 H36113.
 pose e36114 := choose s (19631%num) e36115 e36113.
 have H36114 := branch choices phase te s (36114%num) (19631%num) (36115%num) (36113%num) e36115 e36113 old E36114 H36115 H36113.
 pose e36112 := choose s (19553%num) e36114 e36113.
 have H36112 := branch choices phase te s (36112%num) (19553%num) (36114%num) (36113%num) e36114 e36113 old E36112 H36114 H36113.
 pose e36111 := choose s (11610%num) e36112 None.
 have H36111 := branch choices phase te s (36111%num) (11610%num) (36112%num) (21262%num) e36112 None old E36111 H36112 H21262.
 change (wire te s (36111%num) (resolve (pmpaddr1_write s) old)) in H36111.
 have H13730 := alias choices phase te s (13730%num) (36111%num) _ E13730 H36111.
 have H12531 := connect choices phase te s (12531%num) (13730%num) _ E12531 T12531 H13730.
 have H10469 := connect choices phase te s (10469%num) (12531%num) _ E10469 T10469 H12531.
 have H13418 : wire te s (13418%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13418%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13418 Logic.eq_refl.
 have H13417 := alias choices phase te s (13417%num) (13418%num) _ E13417 H13418.
 have H12003 := alias choices phase te s (12003%num) (13417%num) _ E12003 H13417.
 have H10354 := connect choices phase te s (10354%num) (9864%num) _ E10354 T10354 H9864.
 have H12002 := select choices phase te s (12002%num) (10430%num) (10354%num) (12531%num) _ _ E12002 H10354 H12531.
 have H79215 := leaf choices phase te s (79227%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79230%num)) (@Eref VarOrder.T (79229%num))) E79215 T79215.
 have H76661 := select choices phase te s (76673%num) (79228%num) (79227%num) (76553%num) _ _ E76661 H79215 H76541.
 split;first exact (Logic.eq_trans (proj2 H9864) (Logic.eq_sym D)).
 split;first exact (proj2 H10469).
 split;first exact H12003. split;last exact H76661.
 destruct H12002 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpaddr0_output choices phase te s :
 equations choices phase te s pmpaddr0_slice -> widths te pmpaddr0_widths ->
 TE.vtyp (76555%num) te = Fuint 64 -> TE.vtyp (76556%num) te = Fuint 64 ->
 TE.vtyp (11455%num) te = Fuint 64 ->
 Store.acc 76555%num s=norm (Store.acc 76555%num s) ->
 Store.acc 76556%num s=norm (Store.acc 76556%num s) ->
 Store.acc 11455%num s=norm (Store.acc 11455%num s) ->
 active s 10430%num=false ->
 Store.acc 9865%num s=Store.acc 76556%num s /\
 Store.acc 10472%num s=norm (resolve (pmpaddr0_write s) (Store.acc (11455%num) s)) /\
 wire te s 12005%num (zeros 64) /\
 wire te s 12004%num (resolve (pmpaddr0_write s) (Store.acc (11455%num) s)) /\
 wire te s 76674%num (choose s 79090%num (Store.acc 79089%num s) (Store.acc 76555%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76543:wire te s 76555%num (Store.acc 76555%num s):=conj Tv V.
 have H76544:wire te s 76556%num (Store.acc 76556%num s):=conj Td D.
 have H11455:wire te s 11455%num (Store.acc 11455%num s):=conj Tr R.
 pose old:=Store.acc 11455%num s.
 destruct T as [T9865 T].
 destruct T as [T9458 T].
 destruct T as [T8092 T].
 destruct T as [T8813 T].
 destruct T as [T76307 T].
 destruct T as [T10472 T].
 destruct T as [T12532 T].
 destruct T as [T36189 T].
 destruct T as [T36195 T].
 destruct T as [T36200 T].
 destruct T as [T36206 T].
 destruct T as [T36212 T].
 destruct T as [T36243 T].
 destruct T as [T11456 T].
 destruct T as [T10355 T].
 destruct T as [T79077 T].
 destruct E as [E76878 E].
 destruct E as [E76307 E].
 destruct E as [E8813 E].
 destruct E as [E8091 E].
 destruct E as [E8092 E].
 destruct E as [E9457 E].
 destruct E as [E9458 E].
 destruct E as [E9865 E].
 destruct E as [E36189 E].
 destruct E as [E36195 E].
 destruct E as [E36200 E].
 destruct E as [E36206 E].
 destruct E as [E36212 E].
 destruct E as [E36243 E].
 destruct E as [E11456 E].
 destruct E as [E21265 E].
 destruct E as [E36215 E].
 destruct E as [E36214 E].
 destruct E as [E36213 E].
 destruct E as [E36207 E].
 destruct E as [E36211 E].
 destruct E as [E36210 E].
 destruct E as [E36209 E].
 destruct E as [E36208 E].
 destruct E as [E36201 E].
 destruct E as [E36205 E].
 destruct E as [E36204 E].
 destruct E as [E36203 E].
 destruct E as [E36202 E].
 destruct E as [E36196 E].
 destruct E as [E36199 E].
 destruct E as [E36198 E].
 destruct E as [E36197 E].
 destruct E as [E36190 E].
 destruct E as [E36194 E].
 destruct E as [E36193 E].
 destruct E as [E36192 E].
 destruct E as [E36191 E].
 destruct E as [E36184 E].
 destruct E as [E36188 E].
 destruct E as [E36187 E].
 destruct E as [E36186 E].
 destruct E as [E36185 E].
 destruct E as [E36183 E].
 destruct E as [E36182 E].
 destruct E as [E13731 E].
 destruct E as [E12532 E].
 destruct E as [E10472 E].
 destruct E as [E9964 E].
 destruct E as [E13420 E].
 destruct E as [E13419 E].
 destruct E as [E12005 E].
 destruct E as [E10355 E].
 destruct E as [E12004 E].
 destruct E as [E79077 E].
 destruct E as [E76662 E].
 have H76878 := alias choices phase te s (76890%num) (76556%num) _ E76878 H76544.
 have H76307 := connect choices phase te s (76319%num) (76890%num) _ E76307 T76307 H76878.
 have H8813 := connect choices phase te s (8813%num) (76319%num) _ E8813 T8813 H76307.
 have H8091 := alias choices phase te s (8091%num) (8813%num) _ E8091 H8813.
 have H8092 := connect choices phase te s (8092%num) (8091%num) _ E8092 T8092 H8091.
 have H9457 := alias choices phase te s (9457%num) (8092%num) _ E9457 H8092.
 have H9458 := connect choices phase te s (9458%num) (9457%num) _ E9458 T9458 H9457.
 have H9865 := connect choices phase te s (9865%num) (9458%num) _ E9865 T9865 H9458.
 have H36189 := leaf choices phase te s (36189%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36237%num)) (@Eref VarOrder.T (36236%num))) E36189 T36189.
 have H36195 := leaf choices phase te s (36195%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36232%num)) (@Eref VarOrder.T (36231%num))) E36195 T36195.
 have H36200 := leaf choices phase te s (36200%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36227%num)) (@Eref VarOrder.T (36226%num))) E36200 T36200.
 have H36206 := leaf choices phase te s (36206%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36222%num)) (@Eref VarOrder.T (36221%num))) E36206 T36206.
 have H36212 := leaf choices phase te s (36212%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36217%num)) (@Eref VarOrder.T (36216%num))) E36212 T36212.
 have H36243 := leaf choices phase te s (36243%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36245%num)) (@Eref VarOrder.T (36244%num))) E36243 T36243.
 have H11456 := connect choices phase te s (11456%num) (11455%num) _ E11456 T11456 H11455.
 have H21265 := alias choices phase te s (21265%num) (11456%num) _ E21265 H11456.
 pose e36215 := choose s (36181%num) (Some (Store.acc (36243%num) s)) None.
 have H36215 := branch choices phase te s (36215%num) (36181%num) (36243%num) (21265%num) (Some (Store.acc (36243%num) s)) None old E36215 H36243 H21265.
 pose e36214 := choose s (30706%num) e36215 None.
 have H36214 := branch choices phase te s (36214%num) (30706%num) (36215%num) (21265%num) e36215 None old E36214 H36215 H21265.
 pose e36213 := choose s (30666%num) e36214 None.
 have H36213 := branch choices phase te s (36213%num) (30666%num) (36214%num) (21265%num) e36214 None old E36213 H36214 H21265.
 pose e36207 := choose s (30588%num) e36213 None.
 have H36207 := branch choices phase te s (36207%num) (30588%num) (36213%num) (21265%num) e36213 None old E36207 H36213 H21265.
 pose e36211 := choose s (28954%num) (Some (Store.acc (36212%num) s)) e36207.
 have H36211 := branch choices phase te s (36211%num) (28954%num) (36212%num) (36207%num) (Some (Store.acc (36212%num) s)) e36207 old E36211 H36212 H36207.
 pose e36210 := choose s (28545%num) e36211 e36207.
 have H36210 := branch choices phase te s (36210%num) (28545%num) (36211%num) (36207%num) e36211 e36207 old E36210 H36211 H36207.
 pose e36209 := choose s (28538%num) e36210 e36207.
 have H36209 := branch choices phase te s (36209%num) (28538%num) (36210%num) (36207%num) e36210 e36207 old E36209 H36210 H36207.
 pose e36208 := choose s (28500%num) e36209 e36207.
 have H36208 := branch choices phase te s (36208%num) (28500%num) (36209%num) (36207%num) e36209 e36207 old E36208 H36209 H36207.
 pose e36201 := choose s (28418%num) e36208 e36207.
 have H36201 := branch choices phase te s (36201%num) (28418%num) (36208%num) (36207%num) e36208 e36207 old E36201 H36208 H36207.
 pose e36205 := choose s (26784%num) (Some (Store.acc (36206%num) s)) e36201.
 have H36205 := branch choices phase te s (36205%num) (26784%num) (36206%num) (36201%num) (Some (Store.acc (36206%num) s)) e36201 old E36205 H36206 H36201.
 pose e36204 := choose s (26375%num) e36205 e36201.
 have H36204 := branch choices phase te s (36204%num) (26375%num) (36205%num) (36201%num) e36205 e36201 old E36204 H36205 H36201.
 pose e36203 := choose s (26368%num) e36204 e36201.
 have H36203 := branch choices phase te s (36203%num) (26368%num) (36204%num) (36201%num) e36204 e36201 old E36203 H36204 H36201.
 pose e36202 := choose s (26329%num) e36203 e36201.
 have H36202 := branch choices phase te s (36202%num) (26329%num) (36203%num) (36201%num) e36203 e36201 old E36202 H36203 H36201.
 pose e36196 := choose s (26247%num) e36202 e36201.
 have H36196 := branch choices phase te s (36196%num) (26247%num) (36202%num) (36201%num) e36202 e36201 old E36196 H36202 H36201.
 pose e36199 := choose s (24579%num) (Some (Store.acc (36200%num) s)) e36196.
 have H36199 := branch choices phase te s (36199%num) (24579%num) (36200%num) (36196%num) (Some (Store.acc (36200%num) s)) e36196 old E36199 H36200 H36196.
 pose e36198 := choose s (24168%num) e36199 e36196.
 have H36198 := branch choices phase te s (36198%num) (24168%num) (36199%num) (36196%num) e36199 e36196 old E36198 H36199 H36196.
 pose e36197 := choose s (24129%num) e36198 e36196.
 have H36197 := branch choices phase te s (36197%num) (24129%num) (36198%num) (36196%num) e36198 e36196 old E36197 H36198 H36196.
 pose e36190 := choose s (24051%num) e36197 e36196.
 have H36190 := branch choices phase te s (36190%num) (24051%num) (36197%num) (36196%num) e36197 e36196 old E36190 H36197 H36196.
 pose e36194 := choose s (22417%num) (Some (Store.acc (36195%num) s)) e36190.
 have H36194 := branch choices phase te s (36194%num) (22417%num) (36195%num) (36190%num) (Some (Store.acc (36195%num) s)) e36190 old E36194 H36195 H36190.
 pose e36193 := choose s (22008%num) e36194 e36190.
 have H36193 := branch choices phase te s (36193%num) (22008%num) (36194%num) (36190%num) e36194 e36190 old E36193 H36194 H36190.
 pose e36192 := choose s (22003%num) e36193 e36190.
 have H36192 := branch choices phase te s (36192%num) (22003%num) (36193%num) (36190%num) e36193 e36190 old E36192 H36193 H36190.
 pose e36191 := choose s (21965%num) e36192 e36190.
 have H36191 := branch choices phase te s (36191%num) (21965%num) (36192%num) (36190%num) e36192 e36190 old E36191 H36192 H36190.
 pose e36184 := choose s (21887%num) e36191 e36190.
 have H36184 := branch choices phase te s (36184%num) (21887%num) (36191%num) (36190%num) e36191 e36190 old E36184 H36191 H36190.
 pose e36188 := choose s (20085%num) (Some (Store.acc (36189%num) s)) e36184.
 have H36188 := branch choices phase te s (36188%num) (20085%num) (36189%num) (36184%num) (Some (Store.acc (36189%num) s)) e36184 old E36188 H36189 H36184.
 pose e36187 := choose s (19676%num) e36188 e36184.
 have H36187 := branch choices phase te s (36187%num) (19676%num) (36188%num) (36184%num) e36188 e36184 old E36187 H36188 H36184.
 pose e36186 := choose s (19670%num) e36187 e36184.
 have H36186 := branch choices phase te s (36186%num) (19670%num) (36187%num) (36184%num) e36187 e36184 old E36186 H36187 H36184.
 pose e36185 := choose s (19631%num) e36186 e36184.
 have H36185 := branch choices phase te s (36185%num) (19631%num) (36186%num) (36184%num) e36186 e36184 old E36185 H36186 H36184.
 pose e36183 := choose s (19553%num) e36185 e36184.
 have H36183 := branch choices phase te s (36183%num) (19553%num) (36185%num) (36184%num) e36185 e36184 old E36183 H36185 H36184.
 pose e36182 := choose s (11610%num) e36183 None.
 have H36182 := branch choices phase te s (36182%num) (11610%num) (36183%num) (21265%num) e36183 None old E36182 H36183 H21265.
 change (wire te s (36182%num) (resolve (pmpaddr0_write s) old)) in H36182.
 have H13731 := alias choices phase te s (13731%num) (36182%num) _ E13731 H36182.
 have H12532 := connect choices phase te s (12532%num) (13731%num) _ E12532 T12532 H13731.
 have H10472 := connect choices phase te s (10472%num) (12532%num) _ E10472 T10472 H12532.
 have H13420 : wire te s (13420%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13420%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13420 Logic.eq_refl.
 have H13419 := alias choices phase te s (13419%num) (13420%num) _ E13419 H13420.
 have H12005 := alias choices phase te s (12005%num) (13419%num) _ E12005 H13419.
 have H10355 := connect choices phase te s (10355%num) (9865%num) _ E10355 T10355 H9865.
 have H12004 := select choices phase te s (12004%num) (10430%num) (10355%num) (12532%num) _ _ E12004 H10355 H12532.
 have H79077 := leaf choices phase te s (79089%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79092%num)) (@Eref VarOrder.T (79091%num))) E79077 T79077.
 have H76662 := select choices phase te s (76674%num) (79090%num) (79089%num) (76555%num) _ _ E76662 H79077 H76543.
 split;first exact (Logic.eq_trans (proj2 H9865) (Logic.eq_sym D)).
 split;first exact (proj2 H10472).
 split;first exact H12005. split;last exact H76662.
 destruct H12004 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
End EventReplayPlainAddressPaths.
Module EventReplayPlainConfigPaths.
Import CSRPortData.CSRPortData CSRPortConfigWriteCones CSRPortConfigEdges.GroupWrites.
Lemma pmpcfg3_output choices phase te s :
 equations choices phase te s pmpcfg3_slice -> widths te pmpcfg3_widths ->
 TE.vtyp (76557%num) te = Fuint 64 -> TE.vtyp (76558%num) te = Fuint 64 ->
 TE.vtyp (11481%num) te = Fuint 64 ->
 Store.acc 76557%num s=norm (Store.acc 76557%num s) ->
 Store.acc 76558%num s=norm (Store.acc 76558%num s) ->
 Store.acc 11481%num s=norm (Store.acc 11481%num s) ->
 active s 10430%num=false ->
 Store.acc 9878%num s=Store.acc 76558%num s /\
 Store.acc 10475%num s=norm (resolve (pmpcfg3_write s) (Store.acc (11481%num) s)) /\
 wire te s 12031%num (zeros 64) /\
 wire te s 12030%num (resolve (pmpcfg3_write s) (Store.acc (11481%num) s)) /\
 wire te s 76675%num (choose s 79076%num (Store.acc 79075%num s) (Store.acc 76557%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76545:wire te s 76557%num (Store.acc 76557%num s):=conj Tv V.
 have H76546:wire te s 76558%num (Store.acc 76558%num s):=conj Td D.
 have H11481:wire te s 11481%num (Store.acc 11481%num s):=conj Tr R.
 pose old:=Store.acc 11481%num s.
 destruct T as [T9878 T].
 destruct T as [T9484 T].
 destruct T as [T8118 T].
 destruct T as [T8826 T].
 destruct T as [T76320 T].
 destruct T as [T10475 T].
 destruct T as [T12557 T].
 destruct T as [T37112 T].
 destruct T as [T37118 T].
 destruct T as [T37123 T].
 destruct T as [T37129 T].
 destruct T as [T37135 T].
 destruct T as [T37166 T].
 destruct T as [T11482 T].
 destruct T as [T10368 T].
 destruct T as [T79063 T].
 destruct E as [E76891 E].
 destruct E as [E76320 E].
 destruct E as [E8826 E].
 destruct E as [E8117 E].
 destruct E as [E8118 E].
 destruct E as [E9483 E].
 destruct E as [E9484 E].
 destruct E as [E9878 E].
 destruct E as [E37112 E].
 destruct E as [E37118 E].
 destruct E as [E37123 E].
 destruct E as [E37129 E].
 destruct E as [E37135 E].
 destruct E as [E37166 E].
 destruct E as [E11482 E].
 destruct E as [E21304 E].
 destruct E as [E37138 E].
 destruct E as [E37137 E].
 destruct E as [E37136 E].
 destruct E as [E37130 E].
 destruct E as [E37134 E].
 destruct E as [E37133 E].
 destruct E as [E37132 E].
 destruct E as [E37131 E].
 destruct E as [E37124 E].
 destruct E as [E37128 E].
 destruct E as [E37127 E].
 destruct E as [E37126 E].
 destruct E as [E37125 E].
 destruct E as [E37119 E].
 destruct E as [E37122 E].
 destruct E as [E37121 E].
 destruct E as [E37120 E].
 destruct E as [E37113 E].
 destruct E as [E37117 E].
 destruct E as [E37116 E].
 destruct E as [E37115 E].
 destruct E as [E37114 E].
 destruct E as [E37107 E].
 destruct E as [E37111 E].
 destruct E as [E37110 E].
 destruct E as [E37109 E].
 destruct E as [E37108 E].
 destruct E as [E37106 E].
 destruct E as [E37105 E].
 destruct E as [E13744 E].
 destruct E as [E12557 E].
 destruct E as [E10475 E].
 destruct E as [E9966 E].
 destruct E as [E13446 E].
 destruct E as [E13445 E].
 destruct E as [E12031 E].
 destruct E as [E10368 E].
 destruct E as [E12030 E].
 destruct E as [E79063 E].
 destruct E as [E76663 E].
 have H76891 := alias choices phase te s (76903%num) (76558%num) _ E76891 H76546.
 have H76320 := connect choices phase te s (76332%num) (76903%num) _ E76320 T76320 H76891.
 have H8826 := connect choices phase te s (8826%num) (76332%num) _ E8826 T8826 H76320.
 have H8117 := alias choices phase te s (8117%num) (8826%num) _ E8117 H8826.
 have H8118 := connect choices phase te s (8118%num) (8117%num) _ E8118 T8118 H8117.
 have H9483 := alias choices phase te s (9483%num) (8118%num) _ E9483 H8118.
 have H9484 := connect choices phase te s (9484%num) (9483%num) _ E9484 T9484 H9483.
 have H9878 := connect choices phase te s (9878%num) (9484%num) _ E9878 T9878 H9484.
 have H37112 := leaf choices phase te s (37112%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37160%num)) (@Eref VarOrder.T (37159%num))) E37112 T37112.
 have H37118 := leaf choices phase te s (37118%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37155%num)) (@Eref VarOrder.T (37154%num))) E37118 T37118.
 have H37123 := leaf choices phase te s (37123%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37150%num)) (@Eref VarOrder.T (37149%num))) E37123 T37123.
 have H37129 := leaf choices phase te s (37129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37145%num)) (@Eref VarOrder.T (37144%num))) E37129 T37129.
 have H37135 := leaf choices phase te s (37135%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37140%num)) (@Eref VarOrder.T (37139%num))) E37135 T37135.
 have H37166 := leaf choices phase te s (37166%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37168%num)) (@Eref VarOrder.T (37167%num))) E37166 T37166.
 have H11482 := connect choices phase te s (11482%num) (11481%num) _ E11482 T11482 H11481.
 have H21304 := alias choices phase te s (21304%num) (11482%num) _ E21304 H11482.
 pose e37138 := choose s (37104%num) (Some (Store.acc (37166%num) s)) None.
 have H37138 := branch choices phase te s (37138%num) (37104%num) (37166%num) (21304%num) (Some (Store.acc (37166%num) s)) None old E37138 H37166 H21304.
 pose e37137 := choose s (30706%num) e37138 None.
 have H37137 := branch choices phase te s (37137%num) (30706%num) (37138%num) (21304%num) e37138 None old E37137 H37138 H21304.
 pose e37136 := choose s (30666%num) e37137 None.
 have H37136 := branch choices phase te s (37136%num) (30666%num) (37137%num) (21304%num) e37137 None old E37136 H37137 H21304.
 pose e37130 := choose s (30588%num) e37136 None.
 have H37130 := branch choices phase te s (37130%num) (30588%num) (37136%num) (21304%num) e37136 None old E37130 H37136 H21304.
 pose e37134 := choose s (29019%num) (Some (Store.acc (37135%num) s)) e37130.
 have H37134 := branch choices phase te s (37134%num) (29019%num) (37135%num) (37130%num) (Some (Store.acc (37135%num) s)) e37130 old E37134 H37135 H37130.
 pose e37133 := choose s (28545%num) e37134 e37130.
 have H37133 := branch choices phase te s (37133%num) (28545%num) (37134%num) (37130%num) e37134 e37130 old E37133 H37134 H37130.
 pose e37132 := choose s (28538%num) e37133 e37130.
 have H37132 := branch choices phase te s (37132%num) (28538%num) (37133%num) (37130%num) e37133 e37130 old E37132 H37133 H37130.
 pose e37131 := choose s (28500%num) e37132 e37130.
 have H37131 := branch choices phase te s (37131%num) (28500%num) (37132%num) (37130%num) e37132 e37130 old E37131 H37132 H37130.
 pose e37124 := choose s (28418%num) e37131 e37130.
 have H37124 := branch choices phase te s (37124%num) (28418%num) (37131%num) (37130%num) e37131 e37130 old E37124 H37131 H37130.
 pose e37128 := choose s (26849%num) (Some (Store.acc (37129%num) s)) e37124.
 have H37128 := branch choices phase te s (37128%num) (26849%num) (37129%num) (37124%num) (Some (Store.acc (37129%num) s)) e37124 old E37128 H37129 H37124.
 pose e37127 := choose s (26375%num) e37128 e37124.
 have H37127 := branch choices phase te s (37127%num) (26375%num) (37128%num) (37124%num) e37128 e37124 old E37127 H37128 H37124.
 pose e37126 := choose s (26368%num) e37127 e37124.
 have H37126 := branch choices phase te s (37126%num) (26368%num) (37127%num) (37124%num) e37127 e37124 old E37126 H37127 H37124.
 pose e37125 := choose s (26329%num) e37126 e37124.
 have H37125 := branch choices phase te s (37125%num) (26329%num) (37126%num) (37124%num) e37126 e37124 old E37125 H37126 H37124.
 pose e37119 := choose s (26247%num) e37125 e37124.
 have H37119 := branch choices phase te s (37119%num) (26247%num) (37125%num) (37124%num) e37125 e37124 old E37119 H37125 H37124.
 pose e37122 := choose s (24644%num) (Some (Store.acc (37123%num) s)) e37119.
 have H37122 := branch choices phase te s (37122%num) (24644%num) (37123%num) (37119%num) (Some (Store.acc (37123%num) s)) e37119 old E37122 H37123 H37119.
 pose e37121 := choose s (24168%num) e37122 e37119.
 have H37121 := branch choices phase te s (37121%num) (24168%num) (37122%num) (37119%num) e37122 e37119 old E37121 H37122 H37119.
 pose e37120 := choose s (24129%num) e37121 e37119.
 have H37120 := branch choices phase te s (37120%num) (24129%num) (37121%num) (37119%num) e37121 e37119 old E37120 H37121 H37119.
 pose e37113 := choose s (24051%num) e37120 e37119.
 have H37113 := branch choices phase te s (37113%num) (24051%num) (37120%num) (37119%num) e37120 e37119 old E37113 H37120 H37119.
 pose e37117 := choose s (22482%num) (Some (Store.acc (37118%num) s)) e37113.
 have H37117 := branch choices phase te s (37117%num) (22482%num) (37118%num) (37113%num) (Some (Store.acc (37118%num) s)) e37113 old E37117 H37118 H37113.
 pose e37116 := choose s (22008%num) e37117 e37113.
 have H37116 := branch choices phase te s (37116%num) (22008%num) (37117%num) (37113%num) e37117 e37113 old E37116 H37117 H37113.
 pose e37115 := choose s (22003%num) e37116 e37113.
 have H37115 := branch choices phase te s (37115%num) (22003%num) (37116%num) (37113%num) e37116 e37113 old E37115 H37116 H37113.
 pose e37114 := choose s (21965%num) e37115 e37113.
 have H37114 := branch choices phase te s (37114%num) (21965%num) (37115%num) (37113%num) e37115 e37113 old E37114 H37115 H37113.
 pose e37107 := choose s (21887%num) e37114 e37113.
 have H37107 := branch choices phase te s (37107%num) (21887%num) (37114%num) (37113%num) e37114 e37113 old E37107 H37114 H37113.
 pose e37111 := choose s (20150%num) (Some (Store.acc (37112%num) s)) e37107.
 have H37111 := branch choices phase te s (37111%num) (20150%num) (37112%num) (37107%num) (Some (Store.acc (37112%num) s)) e37107 old E37111 H37112 H37107.
 pose e37110 := choose s (19676%num) e37111 e37107.
 have H37110 := branch choices phase te s (37110%num) (19676%num) (37111%num) (37107%num) e37111 e37107 old E37110 H37111 H37107.
 pose e37109 := choose s (19670%num) e37110 e37107.
 have H37109 := branch choices phase te s (37109%num) (19670%num) (37110%num) (37107%num) e37110 e37107 old E37109 H37110 H37107.
 pose e37108 := choose s (19631%num) e37109 e37107.
 have H37108 := branch choices phase te s (37108%num) (19631%num) (37109%num) (37107%num) e37109 e37107 old E37108 H37109 H37107.
 pose e37106 := choose s (19553%num) e37108 e37107.
 have H37106 := branch choices phase te s (37106%num) (19553%num) (37108%num) (37107%num) e37108 e37107 old E37106 H37108 H37107.
 pose e37105 := choose s (11610%num) e37106 None.
 have H37105 := branch choices phase te s (37105%num) (11610%num) (37106%num) (21304%num) e37106 None old E37105 H37106 H21304.
 change (wire te s (37105%num) (resolve (pmpcfg3_write s) old)) in H37105.
 have H13744 := alias choices phase te s (13744%num) (37105%num) _ E13744 H37105.
 have H12557 := connect choices phase te s (12557%num) (13744%num) _ E12557 T12557 H13744.
 have H10475 := connect choices phase te s (10475%num) (12557%num) _ E10475 T10475 H12557.
 have H13446 : wire te s (13446%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13446%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13446 Logic.eq_refl.
 have H13445 := alias choices phase te s (13445%num) (13446%num) _ E13445 H13446.
 have H12031 := alias choices phase te s (12031%num) (13445%num) _ E12031 H13445.
 have H10368 := connect choices phase te s (10368%num) (9878%num) _ E10368 T10368 H9878.
 have H12030 := select choices phase te s (12030%num) (10430%num) (10368%num) (12557%num) _ _ E12030 H10368 H12557.
 have H79063 := leaf choices phase te s (79075%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79078%num)) (@Eref VarOrder.T (79077%num))) E79063 T79063.
 have H76663 := select choices phase te s (76675%num) (79076%num) (79075%num) (76557%num) _ _ E76663 H79063 H76545.
 split;first exact (Logic.eq_trans (proj2 H9878) (Logic.eq_sym D)).
 split;first exact (proj2 H10475).
 split;first exact H12031. split;last exact H76663.
 destruct H12030 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma pmpcfg2_output choices phase te s :
 equations choices phase te s pmpcfg2_slice -> widths te pmpcfg2_widths ->
 TE.vtyp (76559%num) te = Fuint 64 -> TE.vtyp (76560%num) te = Fuint 64 ->
 TE.vtyp (11483%num) te = Fuint 64 ->
 Store.acc 76559%num s=norm (Store.acc 76559%num s) ->
 Store.acc 76560%num s=norm (Store.acc 76560%num s) ->
 Store.acc 11483%num s=norm (Store.acc 11483%num s) ->
 active s 10430%num=false ->
 Store.acc 9879%num s=Store.acc 76560%num s /\
 Store.acc 10478%num s=norm (resolve (pmpcfg2_write s) (Store.acc (11483%num) s)) /\
 wire te s 12033%num (zeros 64) /\
 wire te s 12032%num (resolve (pmpcfg2_write s) (Store.acc (11483%num) s)) /\
 wire te s 76676%num (choose s 79221%num (Store.acc 79220%num s) (Store.acc 76559%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76547:wire te s 76559%num (Store.acc 76559%num s):=conj Tv V.
 have H76548:wire te s 76560%num (Store.acc 76560%num s):=conj Td D.
 have H11483:wire te s 11483%num (Store.acc 11483%num s):=conj Tr R.
 pose old:=Store.acc 11483%num s.
 destruct T as [T9879 T].
 destruct T as [T9486 T].
 destruct T as [T8120 T].
 destruct T as [T8827 T].
 destruct T as [T76321 T].
 destruct T as [T10478 T].
 destruct T as [T12558 T].
 destruct T as [T37183 T].
 destruct T as [T37189 T].
 destruct T as [T37194 T].
 destruct T as [T37200 T].
 destruct T as [T37206 T].
 destruct T as [T37237 T].
 destruct T as [T11484 T].
 destruct T as [T10369 T].
 destruct T as [T79208 T].
 destruct E as [E76892 E].
 destruct E as [E76321 E].
 destruct E as [E8827 E].
 destruct E as [E8119 E].
 destruct E as [E8120 E].
 destruct E as [E9485 E].
 destruct E as [E9486 E].
 destruct E as [E9879 E].
 destruct E as [E37183 E].
 destruct E as [E37189 E].
 destruct E as [E37194 E].
 destruct E as [E37200 E].
 destruct E as [E37206 E].
 destruct E as [E37237 E].
 destruct E as [E11484 E].
 destruct E as [E21307 E].
 destruct E as [E37209 E].
 destruct E as [E37208 E].
 destruct E as [E37207 E].
 destruct E as [E37201 E].
 destruct E as [E37205 E].
 destruct E as [E37204 E].
 destruct E as [E37203 E].
 destruct E as [E37202 E].
 destruct E as [E37195 E].
 destruct E as [E37199 E].
 destruct E as [E37198 E].
 destruct E as [E37197 E].
 destruct E as [E37196 E].
 destruct E as [E37190 E].
 destruct E as [E37193 E].
 destruct E as [E37192 E].
 destruct E as [E37191 E].
 destruct E as [E37184 E].
 destruct E as [E37188 E].
 destruct E as [E37187 E].
 destruct E as [E37186 E].
 destruct E as [E37185 E].
 destruct E as [E37178 E].
 destruct E as [E37182 E].
 destruct E as [E37181 E].
 destruct E as [E37180 E].
 destruct E as [E37179 E].
 destruct E as [E37177 E].
 destruct E as [E37176 E].
 destruct E as [E13745 E].
 destruct E as [E12558 E].
 destruct E as [E10478 E].
 destruct E as [E9968 E].
 destruct E as [E13448 E].
 destruct E as [E13447 E].
 destruct E as [E12033 E].
 destruct E as [E10369 E].
 destruct E as [E12032 E].
 destruct E as [E79208 E].
 destruct E as [E76664 E].
 have H76892 := alias choices phase te s (76904%num) (76560%num) _ E76892 H76548.
 have H76321 := connect choices phase te s (76333%num) (76904%num) _ E76321 T76321 H76892.
 have H8827 := connect choices phase te s (8827%num) (76333%num) _ E8827 T8827 H76321.
 have H8119 := alias choices phase te s (8119%num) (8827%num) _ E8119 H8827.
 have H8120 := connect choices phase te s (8120%num) (8119%num) _ E8120 T8120 H8119.
 have H9485 := alias choices phase te s (9485%num) (8120%num) _ E9485 H8120.
 have H9486 := connect choices phase te s (9486%num) (9485%num) _ E9486 T9486 H9485.
 have H9879 := connect choices phase te s (9879%num) (9486%num) _ E9879 T9879 H9486.
 have H37183 := leaf choices phase te s (37183%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37231%num)) (@Eref VarOrder.T (37230%num))) E37183 T37183.
 have H37189 := leaf choices phase te s (37189%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37226%num)) (@Eref VarOrder.T (37225%num))) E37189 T37189.
 have H37194 := leaf choices phase te s (37194%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37221%num)) (@Eref VarOrder.T (37220%num))) E37194 T37194.
 have H37200 := leaf choices phase te s (37200%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37216%num)) (@Eref VarOrder.T (37215%num))) E37200 T37200.
 have H37206 := leaf choices phase te s (37206%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37211%num)) (@Eref VarOrder.T (37210%num))) E37206 T37206.
 have H37237 := leaf choices phase te s (37237%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37239%num)) (@Eref VarOrder.T (37238%num))) E37237 T37237.
 have H11484 := connect choices phase te s (11484%num) (11483%num) _ E11484 T11484 H11483.
 have H21307 := alias choices phase te s (21307%num) (11484%num) _ E21307 H11484.
 pose e37209 := choose s (37175%num) (Some (Store.acc (37237%num) s)) None.
 have H37209 := branch choices phase te s (37209%num) (37175%num) (37237%num) (21307%num) (Some (Store.acc (37237%num) s)) None old E37209 H37237 H21307.
 pose e37208 := choose s (30706%num) e37209 None.
 have H37208 := branch choices phase te s (37208%num) (30706%num) (37209%num) (21307%num) e37209 None old E37208 H37209 H21307.
 pose e37207 := choose s (30666%num) e37208 None.
 have H37207 := branch choices phase te s (37207%num) (30666%num) (37208%num) (21307%num) e37208 None old E37207 H37208 H21307.
 pose e37201 := choose s (30588%num) e37207 None.
 have H37201 := branch choices phase te s (37201%num) (30588%num) (37207%num) (21307%num) e37207 None old E37201 H37207 H21307.
 pose e37205 := choose s (29024%num) (Some (Store.acc (37206%num) s)) e37201.
 have H37205 := branch choices phase te s (37205%num) (29024%num) (37206%num) (37201%num) (Some (Store.acc (37206%num) s)) e37201 old E37205 H37206 H37201.
 pose e37204 := choose s (28545%num) e37205 e37201.
 have H37204 := branch choices phase te s (37204%num) (28545%num) (37205%num) (37201%num) e37205 e37201 old E37204 H37205 H37201.
 pose e37203 := choose s (28538%num) e37204 e37201.
 have H37203 := branch choices phase te s (37203%num) (28538%num) (37204%num) (37201%num) e37204 e37201 old E37203 H37204 H37201.
 pose e37202 := choose s (28500%num) e37203 e37201.
 have H37202 := branch choices phase te s (37202%num) (28500%num) (37203%num) (37201%num) e37203 e37201 old E37202 H37203 H37201.
 pose e37195 := choose s (28418%num) e37202 e37201.
 have H37195 := branch choices phase te s (37195%num) (28418%num) (37202%num) (37201%num) e37202 e37201 old E37195 H37202 H37201.
 pose e37199 := choose s (26854%num) (Some (Store.acc (37200%num) s)) e37195.
 have H37199 := branch choices phase te s (37199%num) (26854%num) (37200%num) (37195%num) (Some (Store.acc (37200%num) s)) e37195 old E37199 H37200 H37195.
 pose e37198 := choose s (26375%num) e37199 e37195.
 have H37198 := branch choices phase te s (37198%num) (26375%num) (37199%num) (37195%num) e37199 e37195 old E37198 H37199 H37195.
 pose e37197 := choose s (26368%num) e37198 e37195.
 have H37197 := branch choices phase te s (37197%num) (26368%num) (37198%num) (37195%num) e37198 e37195 old E37197 H37198 H37195.
 pose e37196 := choose s (26329%num) e37197 e37195.
 have H37196 := branch choices phase te s (37196%num) (26329%num) (37197%num) (37195%num) e37197 e37195 old E37196 H37197 H37195.
 pose e37190 := choose s (26247%num) e37196 e37195.
 have H37190 := branch choices phase te s (37190%num) (26247%num) (37196%num) (37195%num) e37196 e37195 old E37190 H37196 H37195.
 pose e37193 := choose s (24649%num) (Some (Store.acc (37194%num) s)) e37190.
 have H37193 := branch choices phase te s (37193%num) (24649%num) (37194%num) (37190%num) (Some (Store.acc (37194%num) s)) e37190 old E37193 H37194 H37190.
 pose e37192 := choose s (24168%num) e37193 e37190.
 have H37192 := branch choices phase te s (37192%num) (24168%num) (37193%num) (37190%num) e37193 e37190 old E37192 H37193 H37190.
 pose e37191 := choose s (24129%num) e37192 e37190.
 have H37191 := branch choices phase te s (37191%num) (24129%num) (37192%num) (37190%num) e37192 e37190 old E37191 H37192 H37190.
 pose e37184 := choose s (24051%num) e37191 e37190.
 have H37184 := branch choices phase te s (37184%num) (24051%num) (37191%num) (37190%num) e37191 e37190 old E37184 H37191 H37190.
 pose e37188 := choose s (22487%num) (Some (Store.acc (37189%num) s)) e37184.
 have H37188 := branch choices phase te s (37188%num) (22487%num) (37189%num) (37184%num) (Some (Store.acc (37189%num) s)) e37184 old E37188 H37189 H37184.
 pose e37187 := choose s (22008%num) e37188 e37184.
 have H37187 := branch choices phase te s (37187%num) (22008%num) (37188%num) (37184%num) e37188 e37184 old E37187 H37188 H37184.
 pose e37186 := choose s (22003%num) e37187 e37184.
 have H37186 := branch choices phase te s (37186%num) (22003%num) (37187%num) (37184%num) e37187 e37184 old E37186 H37187 H37184.
 pose e37185 := choose s (21965%num) e37186 e37184.
 have H37185 := branch choices phase te s (37185%num) (21965%num) (37186%num) (37184%num) e37186 e37184 old E37185 H37186 H37184.
 pose e37178 := choose s (21887%num) e37185 e37184.
 have H37178 := branch choices phase te s (37178%num) (21887%num) (37185%num) (37184%num) e37185 e37184 old E37178 H37185 H37184.
 pose e37182 := choose s (20155%num) (Some (Store.acc (37183%num) s)) e37178.
 have H37182 := branch choices phase te s (37182%num) (20155%num) (37183%num) (37178%num) (Some (Store.acc (37183%num) s)) e37178 old E37182 H37183 H37178.
 pose e37181 := choose s (19676%num) e37182 e37178.
 have H37181 := branch choices phase te s (37181%num) (19676%num) (37182%num) (37178%num) e37182 e37178 old E37181 H37182 H37178.
 pose e37180 := choose s (19670%num) e37181 e37178.
 have H37180 := branch choices phase te s (37180%num) (19670%num) (37181%num) (37178%num) e37181 e37178 old E37180 H37181 H37178.
 pose e37179 := choose s (19631%num) e37180 e37178.
 have H37179 := branch choices phase te s (37179%num) (19631%num) (37180%num) (37178%num) e37180 e37178 old E37179 H37180 H37178.
 pose e37177 := choose s (19553%num) e37179 e37178.
 have H37177 := branch choices phase te s (37177%num) (19553%num) (37179%num) (37178%num) e37179 e37178 old E37177 H37179 H37178.
 pose e37176 := choose s (11610%num) e37177 None.
 have H37176 := branch choices phase te s (37176%num) (11610%num) (37177%num) (21307%num) e37177 None old E37176 H37177 H21307.
 change (wire te s (37176%num) (resolve (pmpcfg2_write s) old)) in H37176.
 have H13745 := alias choices phase te s (13745%num) (37176%num) _ E13745 H37176.
 have H12558 := connect choices phase te s (12558%num) (13745%num) _ E12558 T12558 H13745.
 have H10478 := connect choices phase te s (10478%num) (12558%num) _ E10478 T10478 H12558.
 have H13448 : wire te s (13448%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13448%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13448 Logic.eq_refl.
 have H13447 := alias choices phase te s (13447%num) (13448%num) _ E13447 H13448.
 have H12033 := alias choices phase te s (12033%num) (13447%num) _ E12033 H13447.
 have H10369 := connect choices phase te s (10369%num) (9879%num) _ E10369 T10369 H9879.
 have H12032 := select choices phase te s (12032%num) (10430%num) (10369%num) (12558%num) _ _ E12032 H10369 H12558.
 have H79208 := leaf choices phase te s (79220%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79223%num)) (@Eref VarOrder.T (79222%num))) E79208 T79208.
 have H76664 := select choices phase te s (76676%num) (79221%num) (79220%num) (76559%num) _ _ E76664 H79208 H76547.
 split;first exact (Logic.eq_trans (proj2 H9879) (Logic.eq_sym D)).
 split;first exact (proj2 H10478).
 split;first exact H12033. split;last exact H76664.
 destruct H12032 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma stvec_output choices phase te s :
 equations choices phase te s stvec_slice -> widths te stvec_widths ->
 TE.vtyp (76573%num) te = Fuint 64 -> TE.vtyp (76574%num) te = Fuint 64 ->
 TE.vtyp (11085%num) te = Fuint 64 ->
 Store.acc 76573%num s=norm (Store.acc 76573%num s) ->
 Store.acc 76574%num s=norm (Store.acc 76574%num s) ->
 Store.acc 11085%num s=norm (Store.acc 11085%num s) ->
 active s 10430%num=false ->
 Store.acc 9680%num s=Store.acc 76574%num s /\
 Store.acc 10508%num s=norm (resolve (stvec_write s) (Store.acc (11085%num) s)) /\
 wire te s 11635%num (zeros 64) /\
 wire te s 11634%num (resolve (stvec_write s) (Store.acc (11085%num) s)) /\
 wire te s 76670%num (choose s 79201%num (Store.acc 79200%num s) (Store.acc 76573%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76561:wire te s 76573%num (Store.acc 76573%num s):=conj Tv V.
 have H76562:wire te s 76574%num (Store.acc 76574%num s):=conj Td D.
 have H11085:wire te s 11085%num (Store.acc 11085%num s):=conj Tr R.
 pose old:=Store.acc 11085%num s.
 destruct T as [T9680 T].
 destruct T as [T9088 T].
 destruct T as [T7722 T].
 destruct T as [T8628 T].
 destruct T as [T76122 T].
 destruct T as [T10508 T].
 destruct T as [T12166 T].
 destruct T as [T31485 T].
 destruct T as [T31491 T].
 destruct T as [T31496 T].
 destruct T as [T31502 T].
 destruct T as [T31508 T].
 destruct T as [T31539 T].
 destruct T as [T11086 T].
 destruct T as [T10170 T].
 destruct T as [T79188 T].
 destruct E as [E76693 E].
 destruct E as [E76122 E].
 destruct E as [E8628 E].
 destruct E as [E7721 E].
 destruct E as [E7722 E].
 destruct E as [E9087 E].
 destruct E as [E9088 E].
 destruct E as [E9680 E].
 destruct E as [E31485 E].
 destruct E as [E31491 E].
 destruct E as [E31496 E].
 destruct E as [E31502 E].
 destruct E as [E31508 E].
 destruct E as [E31539 E].
 destruct E as [E11086 E].
 destruct E as [E19460 E].
 destruct E as [E31511 E].
 destruct E as [E31510 E].
 destruct E as [E31509 E].
 destruct E as [E31503 E].
 destruct E as [E31507 E].
 destruct E as [E31506 E].
 destruct E as [E31505 E].
 destruct E as [E31504 E].
 destruct E as [E31497 E].
 destruct E as [E31501 E].
 destruct E as [E31500 E].
 destruct E as [E31499 E].
 destruct E as [E31498 E].
 destruct E as [E31492 E].
 destruct E as [E31495 E].
 destruct E as [E31494 E].
 destruct E as [E31493 E].
 destruct E as [E31486 E].
 destruct E as [E31490 E].
 destruct E as [E31489 E].
 destruct E as [E31488 E].
 destruct E as [E31487 E].
 destruct E as [E31480 E].
 destruct E as [E31484 E].
 destruct E as [E31483 E].
 destruct E as [E31482 E].
 destruct E as [E31481 E].
 destruct E as [E31479 E].
 destruct E as [E31478 E].
 destruct E as [E13546 E].
 destruct E as [E12166 E].
 destruct E as [E10508 E].
 destruct E as [E9988 E].
 destruct E as [E13050 E].
 destruct E as [E13049 E].
 destruct E as [E11635 E].
 destruct E as [E10170 E].
 destruct E as [E11634 E].
 destruct E as [E79188 E].
 destruct E as [E76658 E].
 have H76693 := alias choices phase te s (76705%num) (76574%num) _ E76693 H76562.
 have H76122 := connect choices phase te s (76134%num) (76705%num) _ E76122 T76122 H76693.
 have H8628 := connect choices phase te s (8628%num) (76134%num) _ E8628 T8628 H76122.
 have H7721 := alias choices phase te s (7721%num) (8628%num) _ E7721 H8628.
 have H7722 := connect choices phase te s (7722%num) (7721%num) _ E7722 T7722 H7721.
 have H9087 := alias choices phase te s (9087%num) (7722%num) _ E9087 H7722.
 have H9088 := connect choices phase te s (9088%num) (9087%num) _ E9088 T9088 H9087.
 have H9680 := connect choices phase te s (9680%num) (9088%num) _ E9680 T9680 H9088.
 have H31485 := leaf choices phase te s (31485%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31533%num)) (@Eref VarOrder.T (31532%num))) E31485 T31485.
 have H31491 := leaf choices phase te s (31491%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31528%num)) (@Eref VarOrder.T (31527%num))) E31491 T31491.
 have H31496 := leaf choices phase te s (31496%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31523%num)) (@Eref VarOrder.T (31522%num))) E31496 T31496.
 have H31502 := leaf choices phase te s (31502%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31518%num)) (@Eref VarOrder.T (31517%num))) E31502 T31502.
 have H31508 := leaf choices phase te s (31508%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31513%num)) (@Eref VarOrder.T (31512%num))) E31508 T31508.
 have H31539 := leaf choices phase te s (31539%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31541%num)) (@Eref VarOrder.T (31540%num))) E31539 T31539.
 have H11086 := connect choices phase te s (11086%num) (11085%num) _ E11086 T11086 H11085.
 have H19460 := alias choices phase te s (19460%num) (11086%num) _ E19460 H11086.
 pose e31511 := choose s (31477%num) (Some (Store.acc (31539%num) s)) None.
 have H31511 := branch choices phase te s (31511%num) (31477%num) (31539%num) (19460%num) (Some (Store.acc (31539%num) s)) None old E31511 H31539 H19460.
 pose e31510 := choose s (30706%num) e31511 None.
 have H31510 := branch choices phase te s (31510%num) (30706%num) (31511%num) (19460%num) e31511 None old E31510 H31511 H19460.
 pose e31509 := choose s (30666%num) e31510 None.
 have H31509 := branch choices phase te s (31509%num) (30666%num) (31510%num) (19460%num) e31510 None old E31509 H31510 H19460.
 pose e31503 := choose s (30588%num) e31509 None.
 have H31503 := branch choices phase te s (31503%num) (30588%num) (31509%num) (19460%num) e31509 None old E31503 H31509 H19460.
 pose e31507 := choose s (28606%num) (Some (Store.acc (31508%num) s)) e31503.
 have H31507 := branch choices phase te s (31507%num) (28606%num) (31508%num) (31503%num) (Some (Store.acc (31508%num) s)) e31503 old E31507 H31508 H31503.
 pose e31506 := choose s (28545%num) e31507 e31503.
 have H31506 := branch choices phase te s (31506%num) (28545%num) (31507%num) (31503%num) e31507 e31503 old E31506 H31507 H31503.
 pose e31505 := choose s (28538%num) e31506 e31503.
 have H31505 := branch choices phase te s (31505%num) (28538%num) (31506%num) (31503%num) e31506 e31503 old E31505 H31506 H31503.
 pose e31504 := choose s (28500%num) e31505 e31503.
 have H31504 := branch choices phase te s (31504%num) (28500%num) (31505%num) (31503%num) e31505 e31503 old E31504 H31505 H31503.
 pose e31497 := choose s (28418%num) e31504 e31503.
 have H31497 := branch choices phase te s (31497%num) (28418%num) (31504%num) (31503%num) e31504 e31503 old E31497 H31504 H31503.
 pose e31501 := choose s (26436%num) (Some (Store.acc (31502%num) s)) e31497.
 have H31501 := branch choices phase te s (31501%num) (26436%num) (31502%num) (31497%num) (Some (Store.acc (31502%num) s)) e31497 old E31501 H31502 H31497.
 pose e31500 := choose s (26375%num) e31501 e31497.
 have H31500 := branch choices phase te s (31500%num) (26375%num) (31501%num) (31497%num) e31501 e31497 old E31500 H31501 H31497.
 pose e31499 := choose s (26368%num) e31500 e31497.
 have H31499 := branch choices phase te s (31499%num) (26368%num) (31500%num) (31497%num) e31500 e31497 old E31499 H31500 H31497.
 pose e31498 := choose s (26329%num) e31499 e31497.
 have H31498 := branch choices phase te s (31498%num) (26329%num) (31499%num) (31497%num) e31499 e31497 old E31498 H31499 H31497.
 pose e31492 := choose s (26247%num) e31498 e31497.
 have H31492 := branch choices phase te s (31492%num) (26247%num) (31498%num) (31497%num) e31498 e31497 old E31492 H31498 H31497.
 pose e31495 := choose s (24231%num) (Some (Store.acc (31496%num) s)) e31492.
 have H31495 := branch choices phase te s (31495%num) (24231%num) (31496%num) (31492%num) (Some (Store.acc (31496%num) s)) e31492 old E31495 H31496 H31492.
 pose e31494 := choose s (24168%num) e31495 e31492.
 have H31494 := branch choices phase te s (31494%num) (24168%num) (31495%num) (31492%num) e31495 e31492 old E31494 H31495 H31492.
 pose e31493 := choose s (24129%num) e31494 e31492.
 have H31493 := branch choices phase te s (31493%num) (24129%num) (31494%num) (31492%num) e31494 e31492 old E31493 H31494 H31492.
 pose e31486 := choose s (24051%num) e31493 e31492.
 have H31486 := branch choices phase te s (31486%num) (24051%num) (31493%num) (31492%num) e31493 e31492 old E31486 H31493 H31492.
 pose e31490 := choose s (22069%num) (Some (Store.acc (31491%num) s)) e31486.
 have H31490 := branch choices phase te s (31490%num) (22069%num) (31491%num) (31486%num) (Some (Store.acc (31491%num) s)) e31486 old E31490 H31491 H31486.
 pose e31489 := choose s (22008%num) e31490 e31486.
 have H31489 := branch choices phase te s (31489%num) (22008%num) (31490%num) (31486%num) e31490 e31486 old E31489 H31490 H31486.
 pose e31488 := choose s (22003%num) e31489 e31486.
 have H31488 := branch choices phase te s (31488%num) (22003%num) (31489%num) (31486%num) e31489 e31486 old E31488 H31489 H31486.
 pose e31487 := choose s (21965%num) e31488 e31486.
 have H31487 := branch choices phase te s (31487%num) (21965%num) (31488%num) (31486%num) e31488 e31486 old E31487 H31488 H31486.
 pose e31480 := choose s (21887%num) e31487 e31486.
 have H31480 := branch choices phase te s (31480%num) (21887%num) (31487%num) (31486%num) e31487 e31486 old E31480 H31487 H31486.
 pose e31484 := choose s (19737%num) (Some (Store.acc (31485%num) s)) e31480.
 have H31484 := branch choices phase te s (31484%num) (19737%num) (31485%num) (31480%num) (Some (Store.acc (31485%num) s)) e31480 old E31484 H31485 H31480.
 pose e31483 := choose s (19676%num) e31484 e31480.
 have H31483 := branch choices phase te s (31483%num) (19676%num) (31484%num) (31480%num) e31484 e31480 old E31483 H31484 H31480.
 pose e31482 := choose s (19670%num) e31483 e31480.
 have H31482 := branch choices phase te s (31482%num) (19670%num) (31483%num) (31480%num) e31483 e31480 old E31482 H31483 H31480.
 pose e31481 := choose s (19631%num) e31482 e31480.
 have H31481 := branch choices phase te s (31481%num) (19631%num) (31482%num) (31480%num) e31482 e31480 old E31481 H31482 H31480.
 pose e31479 := choose s (19553%num) e31481 e31480.
 have H31479 := branch choices phase te s (31479%num) (19553%num) (31481%num) (31480%num) e31481 e31480 old E31479 H31481 H31480.
 pose e31478 := choose s (11610%num) e31479 None.
 have H31478 := branch choices phase te s (31478%num) (11610%num) (31479%num) (19460%num) e31479 None old E31478 H31479 H19460.
 change (wire te s (31478%num) (resolve (stvec_write s) old)) in H31478.
 have H13546 := alias choices phase te s (13546%num) (31478%num) _ E13546 H31478.
 have H12166 := connect choices phase te s (12166%num) (13546%num) _ E12166 T12166 H13546.
 have H10508 := connect choices phase te s (10508%num) (12166%num) _ E10508 T10508 H12166.
 have H13050 : wire te s (13050%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13050%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13050 Logic.eq_refl.
 have H13049 := alias choices phase te s (13049%num) (13050%num) _ E13049 H13050.
 have H11635 := alias choices phase te s (11635%num) (13049%num) _ E11635 H13049.
 have H10170 := connect choices phase te s (10170%num) (9680%num) _ E10170 T10170 H9680.
 have H11634 := select choices phase te s (11634%num) (10430%num) (10170%num) (12166%num) _ _ E11634 H10170 H12166.
 have H79188 := leaf choices phase te s (79200%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79203%num)) (@Eref VarOrder.T (79202%num))) E79188 T79188.
 have H76658 := select choices phase te s (76670%num) (79201%num) (79200%num) (76573%num) _ _ E76658 H79188 H76561.
 split;first exact (Logic.eq_trans (proj2 H9680) (Logic.eq_sym D)).
 split;first exact (proj2 H10508).
 split;first exact H11635. split;last exact H76658.
 destruct H11634 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma scounteren_output choices phase te s :
 equations choices phase te s scounteren_slice -> widths te scounteren_widths ->
 TE.vtyp (76577%num) te = Fuint 64 -> TE.vtyp (76578%num) te = Fuint 64 ->
 TE.vtyp (11083%num) te = Fuint 64 ->
 Store.acc 76577%num s=norm (Store.acc 76577%num s) ->
 Store.acc 76578%num s=norm (Store.acc 76578%num s) ->
 Store.acc 11083%num s=norm (Store.acc 11083%num s) ->
 active s 10430%num=false ->
 Store.acc 9679%num s=Store.acc 76578%num s /\
 Store.acc 10514%num s=norm (resolve (scounteren_write s) (Store.acc (11083%num) s)) /\
 wire te s 11633%num (zeros 64) /\
 wire te s 11632%num (resolve (scounteren_write s) (Store.acc (11083%num) s)) /\
 wire te s 76664%num (choose s 79028%num (Store.acc 79027%num s) (Store.acc 76577%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76565:wire te s 76577%num (Store.acc 76577%num s):=conj Tv V.
 have H76566:wire te s 76578%num (Store.acc 76578%num s):=conj Td D.
 have H11083:wire te s 11083%num (Store.acc 11083%num s):=conj Tr R.
 pose old:=Store.acc 11083%num s.
 destruct T as [T9679 T].
 destruct T as [T9086 T].
 destruct T as [T7720 T].
 destruct T as [T8627 T].
 destruct T as [T76121 T].
 destruct T as [T10514 T].
 destruct T as [T12165 T].
 destruct T as [T31414 T].
 destruct T as [T31420 T].
 destruct T as [T31425 T].
 destruct T as [T31431 T].
 destruct T as [T31437 T].
 destruct T as [T31468 T].
 destruct T as [T11084 T].
 destruct T as [T10169 T].
 destruct T as [T79015 T].
 destruct E as [E76692 E].
 destruct E as [E76121 E].
 destruct E as [E8627 E].
 destruct E as [E7719 E].
 destruct E as [E7720 E].
 destruct E as [E9085 E].
 destruct E as [E9086 E].
 destruct E as [E9679 E].
 destruct E as [E31414 E].
 destruct E as [E31420 E].
 destruct E as [E31425 E].
 destruct E as [E31431 E].
 destruct E as [E31437 E].
 destruct E as [E31468 E].
 destruct E as [E11084 E].
 destruct E as [E21053 E].
 destruct E as [E31440 E].
 destruct E as [E31439 E].
 destruct E as [E31438 E].
 destruct E as [E31432 E].
 destruct E as [E31436 E].
 destruct E as [E31435 E].
 destruct E as [E31434 E].
 destruct E as [E31433 E].
 destruct E as [E31426 E].
 destruct E as [E31430 E].
 destruct E as [E31429 E].
 destruct E as [E31428 E].
 destruct E as [E31427 E].
 destruct E as [E31421 E].
 destruct E as [E31424 E].
 destruct E as [E31423 E].
 destruct E as [E31422 E].
 destruct E as [E31415 E].
 destruct E as [E31419 E].
 destruct E as [E31418 E].
 destruct E as [E31417 E].
 destruct E as [E31416 E].
 destruct E as [E31409 E].
 destruct E as [E31413 E].
 destruct E as [E31412 E].
 destruct E as [E31411 E].
 destruct E as [E31410 E].
 destruct E as [E31408 E].
 destruct E as [E31407 E].
 destruct E as [E13545 E].
 destruct E as [E12165 E].
 destruct E as [E10514 E].
 destruct E as [E9992 E].
 destruct E as [E13048 E].
 destruct E as [E13047 E].
 destruct E as [E11633 E].
 destruct E as [E10169 E].
 destruct E as [E11632 E].
 destruct E as [E79015 E].
 destruct E as [E76652 E].
 have H76692 := alias choices phase te s (76704%num) (76578%num) _ E76692 H76566.
 have H76121 := connect choices phase te s (76133%num) (76704%num) _ E76121 T76121 H76692.
 have H8627 := connect choices phase te s (8627%num) (76133%num) _ E8627 T8627 H76121.
 have H7719 := alias choices phase te s (7719%num) (8627%num) _ E7719 H8627.
 have H7720 := connect choices phase te s (7720%num) (7719%num) _ E7720 T7720 H7719.
 have H9085 := alias choices phase te s (9085%num) (7720%num) _ E9085 H7720.
 have H9086 := connect choices phase te s (9086%num) (9085%num) _ E9086 T9086 H9085.
 have H9679 := connect choices phase te s (9679%num) (9086%num) _ E9679 T9679 H9086.
 have H31414 := leaf choices phase te s (31414%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31462%num)) (@Eref VarOrder.T (31461%num))) E31414 T31414.
 have H31420 := leaf choices phase te s (31420%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31457%num)) (@Eref VarOrder.T (31456%num))) E31420 T31420.
 have H31425 := leaf choices phase te s (31425%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31452%num)) (@Eref VarOrder.T (31451%num))) E31425 T31425.
 have H31431 := leaf choices phase te s (31431%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31447%num)) (@Eref VarOrder.T (31446%num))) E31431 T31431.
 have H31437 := leaf choices phase te s (31437%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) E31437 T31437.
 have H31468 := leaf choices phase te s (31468%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31470%num)) (@Eref VarOrder.T (31469%num))) E31468 T31468.
 have H11084 := connect choices phase te s (11084%num) (11083%num) _ E11084 T11084 H11083.
 have H21053 := alias choices phase te s (21053%num) (11084%num) _ E21053 H11084.
 pose e31440 := choose s (31406%num) (Some (Store.acc (31468%num) s)) None.
 have H31440 := branch choices phase te s (31440%num) (31406%num) (31468%num) (21053%num) (Some (Store.acc (31468%num) s)) None old E31440 H31468 H21053.
 pose e31439 := choose s (30706%num) e31440 None.
 have H31439 := branch choices phase te s (31439%num) (30706%num) (31440%num) (21053%num) e31440 None old E31439 H31440 H21053.
 pose e31438 := choose s (30666%num) e31439 None.
 have H31438 := branch choices phase te s (31438%num) (30666%num) (31439%num) (21053%num) e31439 None old E31438 H31439 H21053.
 pose e31432 := choose s (30588%num) e31438 None.
 have H31432 := branch choices phase te s (31432%num) (30588%num) (31438%num) (21053%num) e31438 None old E31432 H31438 H21053.
 pose e31436 := choose s (28601%num) (Some (Store.acc (31437%num) s)) e31432.
 have H31436 := branch choices phase te s (31436%num) (28601%num) (31437%num) (31432%num) (Some (Store.acc (31437%num) s)) e31432 old E31436 H31437 H31432.
 pose e31435 := choose s (28545%num) e31436 e31432.
 have H31435 := branch choices phase te s (31435%num) (28545%num) (31436%num) (31432%num) e31436 e31432 old E31435 H31436 H31432.
 pose e31434 := choose s (28538%num) e31435 e31432.
 have H31434 := branch choices phase te s (31434%num) (28538%num) (31435%num) (31432%num) e31435 e31432 old E31434 H31435 H31432.
 pose e31433 := choose s (28500%num) e31434 e31432.
 have H31433 := branch choices phase te s (31433%num) (28500%num) (31434%num) (31432%num) e31434 e31432 old E31433 H31434 H31432.
 pose e31426 := choose s (28418%num) e31433 e31432.
 have H31426 := branch choices phase te s (31426%num) (28418%num) (31433%num) (31432%num) e31433 e31432 old E31426 H31433 H31432.
 pose e31430 := choose s (26431%num) (Some (Store.acc (31431%num) s)) e31426.
 have H31430 := branch choices phase te s (31430%num) (26431%num) (31431%num) (31426%num) (Some (Store.acc (31431%num) s)) e31426 old E31430 H31431 H31426.
 pose e31429 := choose s (26375%num) e31430 e31426.
 have H31429 := branch choices phase te s (31429%num) (26375%num) (31430%num) (31426%num) e31430 e31426 old E31429 H31430 H31426.
 pose e31428 := choose s (26368%num) e31429 e31426.
 have H31428 := branch choices phase te s (31428%num) (26368%num) (31429%num) (31426%num) e31429 e31426 old E31428 H31429 H31426.
 pose e31427 := choose s (26329%num) e31428 e31426.
 have H31427 := branch choices phase te s (31427%num) (26329%num) (31428%num) (31426%num) e31428 e31426 old E31427 H31428 H31426.
 pose e31421 := choose s (26247%num) e31427 e31426.
 have H31421 := branch choices phase te s (31421%num) (26247%num) (31427%num) (31426%num) e31427 e31426 old E31421 H31427 H31426.
 pose e31424 := choose s (24226%num) (Some (Store.acc (31425%num) s)) e31421.
 have H31424 := branch choices phase te s (31424%num) (24226%num) (31425%num) (31421%num) (Some (Store.acc (31425%num) s)) e31421 old E31424 H31425 H31421.
 pose e31423 := choose s (24168%num) e31424 e31421.
 have H31423 := branch choices phase te s (31423%num) (24168%num) (31424%num) (31421%num) e31424 e31421 old E31423 H31424 H31421.
 pose e31422 := choose s (24129%num) e31423 e31421.
 have H31422 := branch choices phase te s (31422%num) (24129%num) (31423%num) (31421%num) e31423 e31421 old E31422 H31423 H31421.
 pose e31415 := choose s (24051%num) e31422 e31421.
 have H31415 := branch choices phase te s (31415%num) (24051%num) (31422%num) (31421%num) e31422 e31421 old E31415 H31422 H31421.
 pose e31419 := choose s (22064%num) (Some (Store.acc (31420%num) s)) e31415.
 have H31419 := branch choices phase te s (31419%num) (22064%num) (31420%num) (31415%num) (Some (Store.acc (31420%num) s)) e31415 old E31419 H31420 H31415.
 pose e31418 := choose s (22008%num) e31419 e31415.
 have H31418 := branch choices phase te s (31418%num) (22008%num) (31419%num) (31415%num) e31419 e31415 old E31418 H31419 H31415.
 pose e31417 := choose s (22003%num) e31418 e31415.
 have H31417 := branch choices phase te s (31417%num) (22003%num) (31418%num) (31415%num) e31418 e31415 old E31417 H31418 H31415.
 pose e31416 := choose s (21965%num) e31417 e31415.
 have H31416 := branch choices phase te s (31416%num) (21965%num) (31417%num) (31415%num) e31417 e31415 old E31416 H31417 H31415.
 pose e31409 := choose s (21887%num) e31416 e31415.
 have H31409 := branch choices phase te s (31409%num) (21887%num) (31416%num) (31415%num) e31416 e31415 old E31409 H31416 H31415.
 pose e31413 := choose s (19732%num) (Some (Store.acc (31414%num) s)) e31409.
 have H31413 := branch choices phase te s (31413%num) (19732%num) (31414%num) (31409%num) (Some (Store.acc (31414%num) s)) e31409 old E31413 H31414 H31409.
 pose e31412 := choose s (19676%num) e31413 e31409.
 have H31412 := branch choices phase te s (31412%num) (19676%num) (31413%num) (31409%num) e31413 e31409 old E31412 H31413 H31409.
 pose e31411 := choose s (19670%num) e31412 e31409.
 have H31411 := branch choices phase te s (31411%num) (19670%num) (31412%num) (31409%num) e31412 e31409 old E31411 H31412 H31409.
 pose e31410 := choose s (19631%num) e31411 e31409.
 have H31410 := branch choices phase te s (31410%num) (19631%num) (31411%num) (31409%num) e31411 e31409 old E31410 H31411 H31409.
 pose e31408 := choose s (19553%num) e31410 e31409.
 have H31408 := branch choices phase te s (31408%num) (19553%num) (31410%num) (31409%num) e31410 e31409 old E31408 H31410 H31409.
 pose e31407 := choose s (11610%num) e31408 None.
 have H31407 := branch choices phase te s (31407%num) (11610%num) (31408%num) (21053%num) e31408 None old E31407 H31408 H21053.
 change (wire te s (31407%num) (resolve (scounteren_write s) old)) in H31407.
 have H13545 := alias choices phase te s (13545%num) (31407%num) _ E13545 H31407.
 have H12165 := connect choices phase te s (12165%num) (13545%num) _ E12165 T12165 H13545.
 have H10514 := connect choices phase te s (10514%num) (12165%num) _ E10514 T10514 H12165.
 have H13048 : wire te s (13048%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13048%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13048 Logic.eq_refl.
 have H13047 := alias choices phase te s (13047%num) (13048%num) _ E13047 H13048.
 have H11633 := alias choices phase te s (11633%num) (13047%num) _ E11633 H13047.
 have H10169 := connect choices phase te s (10169%num) (9679%num) _ E10169 T10169 H9679.
 have H11632 := select choices phase te s (11632%num) (10430%num) (10169%num) (12165%num) _ _ E11632 H10169 H12165.
 have H79015 := leaf choices phase te s (79027%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79030%num)) (@Eref VarOrder.T (79029%num))) E79015 T79015.
 have H76652 := select choices phase te s (76664%num) (79028%num) (79027%num) (76577%num) _ _ E76652 H79015 H76565.
 split;first exact (Logic.eq_trans (proj2 H9679) (Logic.eq_sym D)).
 split;first exact (proj2 H10514).
 split;first exact H11633. split;last exact H76652.
 destruct H11632 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
End EventReplayPlainConfigPaths.
Definition event_plain_path_audit:=(@EventReplayPlainBasicPaths.mscratch_output,@EventReplayPlainBasicPaths.sscratch_output,@EventReplayPlainBasicPaths.pmpcfg0_output,@EventReplayPlainBasicPaths.pmpcfg1_output,@EventReplayPlainAddressPaths.pmpaddr3_output,@EventReplayPlainAddressPaths.pmpaddr2_output,@EventReplayPlainAddressPaths.pmpaddr1_output,@EventReplayPlainAddressPaths.pmpaddr0_output,@EventReplayPlainConfigPaths.pmpcfg3_output,@EventReplayPlainConfigPaths.pmpcfg2_output,@EventReplayPlainConfigPaths.stvec_output,@EventReplayPlainConfigPaths.scounteren_output).
Print Assumptions event_plain_path_audit.
