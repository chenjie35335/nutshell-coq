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
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

(* Independent read and update paths taken from the two certified
   physical chains in CSRPortTrapEdges. Do not require the original
   synchronization or priority of effective writes on the two sides. *)
Module RFJointTrapPaths.
Import CSRPortTrapWriteCones GroupWrites CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma sepc_output choices phase te s :
 equations choices phase te s sepc_slice -> widths te sepc_widths ->
 TE.vtyp 76571%num te=Fuint 64 -> TE.vtyp 76572%num te=Fuint 64 ->
 TE.vtyp 11075%num te=Fuint 64 ->
 Store.acc 76571%num s=norm (Store.acc 76571%num s) ->
 Store.acc 76572%num s=norm (Store.acc 76572%num s) ->
 Store.acc 11075%num s=norm (Store.acc 11075%num s) ->
 active s 10430%num=false ->
 Store.acc 9675%num s=Store.acc 76572%num s /\
 Store.acc 10505%num s=norm (resolve (sepc_write s) (Store.acc 11075%num s)) /\

 wire te s 11625%num (zeros 64) /\
 wire te s 11624%num (resolve (sepc_write s) (Store.acc 11075%num s)) /\
 wire te s 76668%num (resolve (priority s 79194%num 79193%num) (Store.acc 76571%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76559:wire te s 76571%num (Store.acc 76571%num s):=conj Tv V.
 have H76560:wire te s 76572%num (Store.acc 76572%num s):=conj Td D.
 have H11075:wire te s 11075%num (Store.acc 11075%num s):=conj Tr R.
 pose old:=Store.acc 11075%num s.
 destruct T as [T9675 T].
 destruct T as [T9078 T].
 destruct T as [T7712 T].
 destruct T as [T8623 T].
 destruct T as [T76117 T].
 destruct T as [T10505 T].
 destruct T as [T12159 T].
 destruct T as [T19147 T].
 destruct T as [T45369 T].
 destruct T as [T45375 T].
 destruct T as [T45380 T].
 destruct T as [T45386 T].
 destruct T as [T45392 T].
 destruct T as [T45396 T].
 destruct T as [T11076 T].
 destruct T as [T10165 T].
 destruct T as [T78009 T].
 destruct T as [T79181 T].
 destruct E as [E76688 E].
 destruct E as [E76117 E].
 destruct E as [E8623 E].
 destruct E as [E7711 E].
 destruct E as [E7712 E].
 destruct E as [E9077 E].
 destruct E as [E9078 E].
 destruct E as [E9675 E].
 destruct E as [E19147 E].
 destruct E as [E45369 E].
 destruct E as [E45375 E].
 destruct E as [E45380 E].
 destruct E as [E45386 E].
 destruct E as [E45392 E].
 destruct E as [E45396 E].
 destruct E as [E11076 E].
 destruct E as [E21041 E].
 destruct E as [E45395 E].
 destruct E as [E45394 E].
 destruct E as [E45393 E].
 destruct E as [E45387 E].
 destruct E as [E45391 E].
 destruct E as [E45390 E].
 destruct E as [E45389 E].
 destruct E as [E45388 E].
 destruct E as [E45381 E].
 destruct E as [E45385 E].
 destruct E as [E45384 E].
 destruct E as [E45383 E].
 destruct E as [E45382 E].
 destruct E as [E45376 E].
 destruct E as [E45379 E].
 destruct E as [E45378 E].
 destruct E as [E45377 E].
 destruct E as [E45370 E].
 destruct E as [E45374 E].
 destruct E as [E45373 E].
 destruct E as [E45372 E].
 destruct E as [E45371 E].
 destruct E as [E45364 E].
 destruct E as [E45368 E].
 destruct E as [E45367 E].
 destruct E as [E45366 E].
 destruct E as [E45365 E].
 destruct E as [E45360 E].
 destruct E as [E45363 E].
 destruct E as [E45362 E].
 destruct E as [E45361 E].
 destruct E as [E45359 E].
 destruct E as [E45358 E].
 destruct E as [E13541 E].
 destruct E as [E12159 E].
 destruct E as [E10505 E].
 destruct E as [E9986 E].
 destruct E as [E13040 E].
 destruct E as [E13039 E].
 destruct E as [E11625 E].
 destruct E as [E10165 E].
 destruct E as [E11624 E].
 destruct E as [E78009 E].
 destruct E as [E79181 E].
 destruct E as [E77894 E].
 destruct E as [E77895 E].
 destruct E as [E76656 E].
 have H76688 := alias choices phase te s (76700%num) (76572%num) _ E76688 H76560.
 have H76117 := connect choices phase te s (76129%num) (76700%num) _ E76117 T76117 H76688.
 have H8623 := connect choices phase te s (8623%num) (76129%num) _ E8623 T8623 H76117.
 have H7711 := alias choices phase te s (7711%num) (8623%num) _ E7711 H8623.
 have H7712 := connect choices phase te s (7712%num) (7711%num) _ E7712 T7712 H7711.
 have H9077 := alias choices phase te s (9077%num) (7712%num) _ E9077 H7712.
 have H9078 := connect choices phase te s (9078%num) (9077%num) _ E9078 T9078 H9077.
 have H9675 := connect choices phase te s (9675%num) (9078%num) _ E9675 T9675 H9078.
 have H19147 := leaf choices phase te s (19147%num) (@Eref VarOrder.T (11602%num)) E19147 T19147.
 have H45369 := leaf choices phase te s (45369%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (49025%num)) (@Eref VarOrder.T (49024%num))) E45369 T45369.
 have H45375 := leaf choices phase te s (45375%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (47820%num)) (@Eref VarOrder.T (47819%num))) E45375 T45375.
 have H45380 := leaf choices phase te s (45380%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (47815%num)) (@Eref VarOrder.T (47814%num))) E45380 T45380.
 have H45386 := leaf choices phase te s (45386%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46609%num)) (@Eref VarOrder.T (46608%num))) E45386 T45386.
 have H45392 := leaf choices phase te s (45392%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45404%num)) (@Eref VarOrder.T (45403%num))) E45392 T45392.
 have H45396 := leaf choices phase te s (45396%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45398%num)) (@Eref VarOrder.T (45397%num))) E45396 T45396.
 have H11076 := connect choices phase te s (11076%num) (11075%num) _ E11076 T11076 H11075.
 have H21041 := alias choices phase te s (21041%num) (11076%num) _ E21041 H11076.
 pose e45395 := choose s (31188%num) (Some (Store.acc (45396%num) s)) None.
 have H45395 := branch choices phase te s (45395%num) (31188%num) (45396%num) (21041%num) (Some (Store.acc (45396%num) s)) None old E45395 H45396 H21041.
 pose e45394 := choose s (30706%num) e45395 None.
 have H45394 := branch choices phase te s (45394%num) (30706%num) (45395%num) (21041%num) e45395 None old E45394 H45395 H21041.
 pose e45393 := choose s (30666%num) e45394 None.
 have H45393 := branch choices phase te s (45393%num) (30666%num) (45394%num) (21041%num) e45394 None old E45393 H45394 H21041.
 pose e45387 := choose s (30588%num) e45393 None.
 have H45387 := branch choices phase te s (45387%num) (30588%num) (45393%num) (21041%num) e45393 None old E45387 H45393 H21041.
 pose e45391 := choose s (28581%num) (Some (Store.acc (45392%num) s)) e45387.
 have H45391 := branch choices phase te s (45391%num) (28581%num) (45392%num) (45387%num) (Some (Store.acc (45392%num) s)) e45387 old E45391 H45392 H45387.
 pose e45390 := choose s (28545%num) e45391 e45387.
 have H45390 := branch choices phase te s (45390%num) (28545%num) (45391%num) (45387%num) e45391 e45387 old E45390 H45391 H45387.
 pose e45389 := choose s (28538%num) e45390 e45387.
 have H45389 := branch choices phase te s (45389%num) (28538%num) (45390%num) (45387%num) e45390 e45387 old E45389 H45390 H45387.
 pose e45388 := choose s (28500%num) e45389 e45387.
 have H45388 := branch choices phase te s (45388%num) (28500%num) (45389%num) (45387%num) e45389 e45387 old E45388 H45389 H45387.
 pose e45381 := choose s (28418%num) e45388 e45387.
 have H45381 := branch choices phase te s (45381%num) (28418%num) (45388%num) (45387%num) e45388 e45387 old E45381 H45388 H45387.
 pose e45385 := choose s (26411%num) (Some (Store.acc (45386%num) s)) e45381.
 have H45385 := branch choices phase te s (45385%num) (26411%num) (45386%num) (45381%num) (Some (Store.acc (45386%num) s)) e45381 old E45385 H45386 H45381.
 pose e45384 := choose s (26375%num) e45385 e45381.
 have H45384 := branch choices phase te s (45384%num) (26375%num) (45385%num) (45381%num) e45385 e45381 old E45384 H45385 H45381.
 pose e45383 := choose s (26368%num) e45384 e45381.
 have H45383 := branch choices phase te s (45383%num) (26368%num) (45384%num) (45381%num) e45384 e45381 old E45383 H45384 H45381.
 pose e45382 := choose s (26329%num) e45383 e45381.
 have H45382 := branch choices phase te s (45382%num) (26329%num) (45383%num) (45381%num) e45383 e45381 old E45382 H45383 H45381.
 pose e45376 := choose s (26247%num) e45382 e45381.
 have H45376 := branch choices phase te s (45376%num) (26247%num) (45382%num) (45381%num) e45382 e45381 old E45376 H45382 H45381.
 pose e45379 := choose s (24206%num) (Some (Store.acc (45380%num) s)) e45376.
 have H45379 := branch choices phase te s (45379%num) (24206%num) (45380%num) (45376%num) (Some (Store.acc (45380%num) s)) e45376 old E45379 H45380 H45376.
 pose e45378 := choose s (24168%num) e45379 e45376.
 have H45378 := branch choices phase te s (45378%num) (24168%num) (45379%num) (45376%num) e45379 e45376 old E45378 H45379 H45376.
 pose e45377 := choose s (24129%num) e45378 e45376.
 have H45377 := branch choices phase te s (45377%num) (24129%num) (45378%num) (45376%num) e45378 e45376 old E45377 H45378 H45376.
 pose e45370 := choose s (24051%num) e45377 e45376.
 have H45370 := branch choices phase te s (45370%num) (24051%num) (45377%num) (45376%num) e45377 e45376 old E45370 H45377 H45376.
 pose e45374 := choose s (22044%num) (Some (Store.acc (45375%num) s)) e45370.
 have H45374 := branch choices phase te s (45374%num) (22044%num) (45375%num) (45370%num) (Some (Store.acc (45375%num) s)) e45370 old E45374 H45375 H45370.
 pose e45373 := choose s (22008%num) e45374 e45370.
 have H45373 := branch choices phase te s (45373%num) (22008%num) (45374%num) (45370%num) e45374 e45370 old E45373 H45374 H45370.
 pose e45372 := choose s (22003%num) e45373 e45370.
 have H45372 := branch choices phase te s (45372%num) (22003%num) (45373%num) (45370%num) e45373 e45370 old E45372 H45373 H45370.
 pose e45371 := choose s (21965%num) e45372 e45370.
 have H45371 := branch choices phase te s (45371%num) (21965%num) (45372%num) (45370%num) e45372 e45370 old E45371 H45372 H45370.
 pose e45364 := choose s (21887%num) e45371 e45370.
 have H45364 := branch choices phase te s (45364%num) (21887%num) (45371%num) (45370%num) e45371 e45370 old E45364 H45371 H45370.
 pose e45368 := choose s (19712%num) (Some (Store.acc (45369%num) s)) e45364.
 have H45368 := branch choices phase te s (45368%num) (19712%num) (45369%num) (45364%num) (Some (Store.acc (45369%num) s)) e45364 old E45368 H45369 H45364.
 pose e45367 := choose s (19676%num) e45368 e45364.
 have H45367 := branch choices phase te s (45367%num) (19676%num) (45368%num) (45364%num) e45368 e45364 old E45367 H45368 H45364.
 pose e45366 := choose s (19670%num) e45367 e45364.
 have H45366 := branch choices phase te s (45366%num) (19670%num) (45367%num) (45364%num) e45367 e45364 old E45366 H45367 H45364.
 pose e45365 := choose s (19631%num) e45366 e45364.
 have H45365 := branch choices phase te s (45365%num) (19631%num) (45366%num) (45364%num) e45366 e45364 old E45365 H45366 H45364.
 pose e45360 := choose s (19553%num) e45365 e45364.
 have H45360 := branch choices phase te s (45360%num) (19553%num) (45365%num) (45364%num) e45365 e45364 old E45360 H45365 H45364.
 pose e45363 := choose s (19455%num) (Some (Store.acc (19147%num) s)) e45360.
 have H45363 := branch choices phase te s (45363%num) (19455%num) (19147%num) (45360%num) (Some (Store.acc (19147%num) s)) e45360 old E45363 H19147 H45360.
 pose e45362 := choose s (19449%num) (Some (Store.acc (19147%num) s)) e45363.
 have H45362 := branch choices phase te s (45362%num) (19449%num) (19147%num) (45363%num) (Some (Store.acc (19147%num) s)) e45363 old E45362 H19147 H45363.
 pose e45361 := choose s (19320%num) e45362 e45360.
 have H45361 := branch choices phase te s (45361%num) (19320%num) (45362%num) (45360%num) e45362 e45360 old E45361 H45362 H45360.
 pose e45359 := choose s (19315%num) e45361 e45360.
 have H45359 := branch choices phase te s (45359%num) (19315%num) (45361%num) (45360%num) e45361 e45360 old E45359 H45361 H45360.
 pose e45358 := choose s (11610%num) e45359 None.
 have H45358 := branch choices phase te s (45358%num) (11610%num) (45359%num) (21041%num) e45359 None old E45358 H45359 H21041.
 change (wire te s (45358%num) (resolve (sepc_write s) old)) in H45358.
 have H13541 := alias choices phase te s (13541%num) (45358%num) _ E13541 H45358.
 have H12159 := connect choices phase te s (12159%num) (13541%num) _ E12159 T12159 H13541.
 have H10505 := connect choices phase te s (10505%num) (12159%num) _ E10505 T10505 H12159.
 have H13040 : wire te s (13040%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13040%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13040 Logic.eq_refl.
 have H13039 := alias choices phase te s (13039%num) (13040%num) _ E13039 H13040.
 have H11625 := alias choices phase te s (11625%num) (13039%num) _ E11625 H13039.
 have H10165 := connect choices phase te s (10165%num) (9675%num) _ E10165 T10165 H9675.
 have H11624 := select choices phase te s (11624%num) (10430%num) (10165%num) (12159%num) _ _ E11624 H10165 H12159.
 have H78009 := leaf choices phase te s (78021%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78026%num)) (@Eref VarOrder.T (76034%num))) E78009 T78009.
 have H79181 := leaf choices phase te s (79193%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79196%num)) (@Eref VarOrder.T (79195%num))) E79181 T79181.
 have H77894 := select choices phase te s (77906%num) (79194%num) (79193%num) (76571%num) _ _ E77894 H79181 H76559.
 have H77895 := select choices phase te s (77907%num) (77999%num) (78021%num) (77906%num) _ _ E77895 H78009 H77894.
 have H76656 := select choices phase te s (76668%num) (77895%num) (77907%num) (77906%num) _ _ E76656 H77895 H77894.
 split;first exact (Logic.eq_trans (proj2 H9675) (Logic.eq_sym D)).
 split;first exact (proj2 H10505).
 split;first exact H11625. split.
 - destruct H11624 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 { change (wire te s (76668%num) (resolve (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78021%num) s)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None)) (Store.acc (76571%num) s))).
   rewrite !distribute.
   exact H76656. }


Qed.
Lemma scause_output choices phase te s :
 equations choices phase te s scause_slice -> widths te scause_widths ->
 TE.vtyp 76575%num te=Fuint 64 -> TE.vtyp 76576%num te=Fuint 64 ->
 TE.vtyp 11073%num te=Fuint 64 ->
 Store.acc 76575%num s=norm (Store.acc 76575%num s) ->
 Store.acc 76576%num s=norm (Store.acc 76576%num s) ->
 Store.acc 11073%num s=norm (Store.acc 11073%num s) ->
 active s 10430%num=false ->
 Store.acc 9674%num s=Store.acc 76576%num s /\
 Store.acc 10511%num s=norm (resolve (scause_write s) (Store.acc 11073%num s)) /\

 wire te s 11623%num (zeros 64) /\
 wire te s 11622%num (resolve (scause_write s) (Store.acc 11073%num s)) /\
 wire te s 76667%num (resolve (priority s 79013%num 79012%num) (Store.acc 76575%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76563:wire te s 76575%num (Store.acc 76575%num s):=conj Tv V.
 have H76564:wire te s 76576%num (Store.acc 76576%num s):=conj Td D.
 have H11073:wire te s 11073%num (Store.acc 11073%num s):=conj Tr R.
 pose old:=Store.acc 11073%num s.
 destruct T as [T9674 T].
 destruct T as [T9076 T].
 destruct T as [T7710 T].
 destruct T as [T8622 T].
 destruct T as [T76116 T].
 destruct T as [T10511 T].
 destruct T as [T12158 T].
 destruct T as [T31116 T].
 destruct T as [T31117 T].
 destruct T as [T31123 T].
 destruct T as [T31129 T].
 destruct T as [T31134 T].
 destruct T as [T31140 T].
 destruct T as [T31146 T].
 destruct T as [T31179 T].
 destruct T as [T11074 T].
 destruct T as [T10164 T].
 destruct T as [T77998 T].
 destruct T as [T79000 T].
 destruct E as [E76687 E].
 destruct E as [E76116 E].
 destruct E as [E8622 E].
 destruct E as [E7709 E].
 destruct E as [E7710 E].
 destruct E as [E9075 E].
 destruct E as [E9076 E].
 destruct E as [E9674 E].
 destruct E as [E31116 E].
 destruct E as [E31117 E].
 destruct E as [E31123 E].
 destruct E as [E31129 E].
 destruct E as [E31134 E].
 destruct E as [E31140 E].
 destruct E as [E31146 E].
 destruct E as [E31179 E].
 destruct E as [E11074 E].
 destruct E as [E21038 E].
 destruct E as [E31149 E].
 destruct E as [E31148 E].
 destruct E as [E31147 E].
 destruct E as [E31141 E].
 destruct E as [E31145 E].
 destruct E as [E31144 E].
 destruct E as [E31143 E].
 destruct E as [E31142 E].
 destruct E as [E31135 E].
 destruct E as [E31139 E].
 destruct E as [E31138 E].
 destruct E as [E31137 E].
 destruct E as [E31136 E].
 destruct E as [E31130 E].
 destruct E as [E31133 E].
 destruct E as [E31132 E].
 destruct E as [E31131 E].
 destruct E as [E31124 E].
 destruct E as [E31128 E].
 destruct E as [E31127 E].
 destruct E as [E31126 E].
 destruct E as [E31125 E].
 destruct E as [E31118 E].
 destruct E as [E31122 E].
 destruct E as [E31121 E].
 destruct E as [E31120 E].
 destruct E as [E31119 E].
 destruct E as [E31112 E].
 destruct E as [E31115 E].
 destruct E as [E31114 E].
 destruct E as [E31113 E].
 destruct E as [E31111 E].
 destruct E as [E31110 E].
 destruct E as [E13540 E].
 destruct E as [E12158 E].
 destruct E as [E10511 E].
 destruct E as [E9990 E].
 destruct E as [E13038 E].
 destruct E as [E13037 E].
 destruct E as [E11623 E].
 destruct E as [E10164 E].
 destruct E as [E11622 E].
 destruct E as [E77998 E].
 destruct E as [E79000 E].
 destruct E as [E77896 E].
 destruct E as [E77897 E].
 destruct E as [E76655 E].
 have H76687 := alias choices phase te s (76699%num) (76576%num) _ E76687 H76564.
 have H76116 := connect choices phase te s (76128%num) (76699%num) _ E76116 T76116 H76687.
 have H8622 := connect choices phase te s (8622%num) (76128%num) _ E8622 T8622 H76116.
 have H7709 := alias choices phase te s (7709%num) (8622%num) _ E7709 H8622.
 have H7710 := connect choices phase te s (7710%num) (7709%num) _ E7710 T7710 H7709.
 have H9075 := alias choices phase te s (9075%num) (7710%num) _ E9075 H7710.
 have H9076 := connect choices phase te s (9076%num) (9075%num) _ E9076 T9076 H9075.
 have H9674 := connect choices phase te s (9674%num) (9076%num) _ E9674 T9674 H9076.
 have H31117 := leaf choices phase te s (31117%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (31175%num))) E31117 T31117.
 have H31123 := leaf choices phase te s (31123%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31171%num)) (@Eref VarOrder.T (31170%num))) E31123 T31123.
 have H31129 := leaf choices phase te s (31129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31166%num)) (@Eref VarOrder.T (31165%num))) E31129 T31129.
 have H31134 := leaf choices phase te s (31134%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31161%num)) (@Eref VarOrder.T (31160%num))) E31134 T31134.
 have H31140 := leaf choices phase te s (31140%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31156%num)) (@Eref VarOrder.T (31155%num))) E31140 T31140.
 have H31146 := leaf choices phase te s (31146%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31151%num)) (@Eref VarOrder.T (31150%num))) E31146 T31146.
 have H31179 := leaf choices phase te s (31179%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31180%num))) E31179 T31179.
 have H11074 := connect choices phase te s (11074%num) (11073%num) _ E11074 T11074 H11073.
 have H21038 := alias choices phase te s (21038%num) (11074%num) _ E21038 H11074.
 pose e31149 := choose s (31109%num) (Some (Store.acc (31179%num) s)) None.
 have H31149 := branch choices phase te s (31149%num) (31109%num) (31179%num) (21038%num) (Some (Store.acc (31179%num) s)) None old E31149 H31179 H21038.
 pose e31148 := choose s (30706%num) e31149 None.
 have H31148 := branch choices phase te s (31148%num) (30706%num) (31149%num) (21038%num) e31149 None old E31148 H31149 H21038.
 pose e31147 := choose s (30666%num) e31148 None.
 have H31147 := branch choices phase te s (31147%num) (30666%num) (31148%num) (21038%num) e31148 None old E31147 H31148 H21038.
 pose e31141 := choose s (30588%num) e31147 None.
 have H31141 := branch choices phase te s (31141%num) (30588%num) (31147%num) (21038%num) e31147 None old E31141 H31147 H21038.
 pose e31145 := choose s (28576%num) (Some (Store.acc (31146%num) s)) e31141.
 have H31145 := branch choices phase te s (31145%num) (28576%num) (31146%num) (31141%num) (Some (Store.acc (31146%num) s)) e31141 old E31145 H31146 H31141.
 pose e31144 := choose s (28545%num) e31145 e31141.
 have H31144 := branch choices phase te s (31144%num) (28545%num) (31145%num) (31141%num) e31145 e31141 old E31144 H31145 H31141.
 pose e31143 := choose s (28538%num) e31144 e31141.
 have H31143 := branch choices phase te s (31143%num) (28538%num) (31144%num) (31141%num) e31144 e31141 old E31143 H31144 H31141.
 pose e31142 := choose s (28500%num) e31143 e31141.
 have H31142 := branch choices phase te s (31142%num) (28500%num) (31143%num) (31141%num) e31143 e31141 old E31142 H31143 H31141.
 pose e31135 := choose s (28418%num) e31142 e31141.
 have H31135 := branch choices phase te s (31135%num) (28418%num) (31142%num) (31141%num) e31142 e31141 old E31135 H31142 H31141.
 pose e31139 := choose s (26406%num) (Some (Store.acc (31140%num) s)) e31135.
 have H31139 := branch choices phase te s (31139%num) (26406%num) (31140%num) (31135%num) (Some (Store.acc (31140%num) s)) e31135 old E31139 H31140 H31135.
 pose e31138 := choose s (26375%num) e31139 e31135.
 have H31138 := branch choices phase te s (31138%num) (26375%num) (31139%num) (31135%num) e31139 e31135 old E31138 H31139 H31135.
 pose e31137 := choose s (26368%num) e31138 e31135.
 have H31137 := branch choices phase te s (31137%num) (26368%num) (31138%num) (31135%num) e31138 e31135 old E31137 H31138 H31135.
 pose e31136 := choose s (26329%num) e31137 e31135.
 have H31136 := branch choices phase te s (31136%num) (26329%num) (31137%num) (31135%num) e31137 e31135 old E31136 H31137 H31135.
 pose e31130 := choose s (26247%num) e31136 e31135.
 have H31130 := branch choices phase te s (31130%num) (26247%num) (31136%num) (31135%num) e31136 e31135 old E31130 H31136 H31135.
 pose e31133 := choose s (24201%num) (Some (Store.acc (31134%num) s)) e31130.
 have H31133 := branch choices phase te s (31133%num) (24201%num) (31134%num) (31130%num) (Some (Store.acc (31134%num) s)) e31130 old E31133 H31134 H31130.
 pose e31132 := choose s (24168%num) e31133 e31130.
 have H31132 := branch choices phase te s (31132%num) (24168%num) (31133%num) (31130%num) e31133 e31130 old E31132 H31133 H31130.
 pose e31131 := choose s (24129%num) e31132 e31130.
 have H31131 := branch choices phase te s (31131%num) (24129%num) (31132%num) (31130%num) e31132 e31130 old E31131 H31132 H31130.
 pose e31124 := choose s (24051%num) e31131 e31130.
 have H31124 := branch choices phase te s (31124%num) (24051%num) (31131%num) (31130%num) e31131 e31130 old E31124 H31131 H31130.
 pose e31128 := choose s (22039%num) (Some (Store.acc (31129%num) s)) e31124.
 have H31128 := branch choices phase te s (31128%num) (22039%num) (31129%num) (31124%num) (Some (Store.acc (31129%num) s)) e31124 old E31128 H31129 H31124.
 pose e31127 := choose s (22008%num) e31128 e31124.
 have H31127 := branch choices phase te s (31127%num) (22008%num) (31128%num) (31124%num) e31128 e31124 old E31127 H31128 H31124.
 pose e31126 := choose s (22003%num) e31127 e31124.
 have H31126 := branch choices phase te s (31126%num) (22003%num) (31127%num) (31124%num) e31127 e31124 old E31126 H31127 H31124.
 pose e31125 := choose s (21965%num) e31126 e31124.
 have H31125 := branch choices phase te s (31125%num) (21965%num) (31126%num) (31124%num) e31126 e31124 old E31125 H31126 H31124.
 pose e31118 := choose s (21887%num) e31125 e31124.
 have H31118 := branch choices phase te s (31118%num) (21887%num) (31125%num) (31124%num) e31125 e31124 old E31118 H31125 H31124.
 pose e31122 := choose s (19707%num) (Some (Store.acc (31123%num) s)) e31118.
 have H31122 := branch choices phase te s (31122%num) (19707%num) (31123%num) (31118%num) (Some (Store.acc (31123%num) s)) e31118 old E31122 H31123 H31118.
 pose e31121 := choose s (19676%num) e31122 e31118.
 have H31121 := branch choices phase te s (31121%num) (19676%num) (31122%num) (31118%num) e31122 e31118 old E31121 H31122 H31118.
 pose e31120 := choose s (19670%num) e31121 e31118.
 have H31120 := branch choices phase te s (31120%num) (19670%num) (31121%num) (31118%num) e31121 e31118 old E31120 H31121 H31118.
 pose e31119 := choose s (19631%num) e31120 e31118.
 have H31119 := branch choices phase te s (31119%num) (19631%num) (31120%num) (31118%num) e31120 e31118 old E31119 H31120 H31118.
 pose e31112 := choose s (19553%num) e31119 e31118.
 have H31112 := branch choices phase te s (31112%num) (19553%num) (31119%num) (31118%num) e31119 e31118 old E31112 H31119 H31118.
 pose e31115 := choose s (19455%num) (Some (Store.acc (31117%num) s)) e31112.
 have H31115 := branch choices phase te s (31115%num) (19455%num) (31117%num) (31112%num) (Some (Store.acc (31117%num) s)) e31112 old E31115 H31117 H31112.
 pose e31114 := choose s (19449%num) (Some (zext 32 (Store.acc (31116%num) s))) e31115.
 have H31114 := branch32 choices phase te s (31114%num) (19449%num) (31116%num) (31115%num) e31115 old E31114 T31116 H31115.
 pose e31113 := choose s (19320%num) e31114 e31112.
 have H31113 := branch choices phase te s (31113%num) (19320%num) (31114%num) (31112%num) e31114 e31112 old E31113 H31114 H31112.
 pose e31111 := choose s (19315%num) e31113 e31112.
 have H31111 := branch choices phase te s (31111%num) (19315%num) (31113%num) (31112%num) e31113 e31112 old E31111 H31113 H31112.
 pose e31110 := choose s (11610%num) e31111 None.
 have H31110 := branch choices phase te s (31110%num) (11610%num) (31111%num) (21038%num) e31111 None old E31110 H31111 H21038.
 change (wire te s (31110%num) (resolve (scause_write s) old)) in H31110.
 have H13540 := alias choices phase te s (13540%num) (31110%num) _ E13540 H31110.
 have H12158 := connect choices phase te s (12158%num) (13540%num) _ E12158 T12158 H13540.
 have H10511 := connect choices phase te s (10511%num) (12158%num) _ E10511 T10511 H12158.
 have H13038 : wire te s (13038%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13038%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13038 Logic.eq_refl.
 have H13037 := alias choices phase te s (13037%num) (13038%num) _ E13037 H13038.
 have H11623 := alias choices phase te s (11623%num) (13037%num) _ E11623 H13037.
 have H10164 := connect choices phase te s (10164%num) (9674%num) _ E10164 T10164 H9674.
 have H11622 := select choices phase te s (11622%num) (10430%num) (10164%num) (12158%num) _ _ E11622 H10164 H12158.
 have H77998 := leaf choices phase te s (78010%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78463%num)) (@Eref VarOrder.T (78462%num))) E77998 T77998.
 have H79000 := leaf choices phase te s (79012%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79015%num)) (@Eref VarOrder.T (79014%num))) E79000 T79000.
 have H77896 := select choices phase te s (77908%num) (79013%num) (79012%num) (76575%num) _ _ E77896 H79000 H76563.
 have H77897 := select choices phase te s (77909%num) (77999%num) (78010%num) (77908%num) _ _ E77897 H77998 H77896.
 have H76655 := select choices phase te s (76667%num) (77895%num) (77909%num) (77908%num) _ _ E76655 H77897 H77896.
 split;first exact (Logic.eq_trans (proj2 H9674) (Logic.eq_sym D)).
 split;first exact (proj2 H10511).
 split;first exact H11623. split.
 - destruct H11622 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 { change (wire te s (76667%num) (resolve (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78010%num) s)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None)) (Store.acc (76575%num) s))).
   rewrite !distribute.
   exact H76655. }


Qed.
Lemma mcause_output choices phase te s :
 equations choices phase te s mcause_slice -> widths te mcause_widths ->
 TE.vtyp 76581%num te=Fuint 64 -> TE.vtyp 76582%num te=Fuint 64 ->
 TE.vtyp 11501%num te=Fuint 64 ->
 Store.acc 76581%num s=norm (Store.acc 76581%num s) ->
 Store.acc 76582%num s=norm (Store.acc 76582%num s) ->
 Store.acc 11501%num s=norm (Store.acc 11501%num s) ->
 active s 10430%num=false ->
 Store.acc 9888%num s=Store.acc 76582%num s /\
 Store.acc 10526%num s=norm (resolve (mcause_write s) (Store.acc 11501%num s)) /\

 wire te s 12051%num (zeros 64) /\
 wire te s 12050%num (resolve (mcause_write s) (Store.acc 11501%num s)) /\
 wire te s 76690%num (resolve (priority s 79187%num 79186%num) (Store.acc 76581%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76569:wire te s 76581%num (Store.acc 76581%num s):=conj Tv V.
 have H76570:wire te s 76582%num (Store.acc 76582%num s):=conj Td D.
 have H11501:wire te s 11501%num (Store.acc 11501%num s):=conj Tr R.
 pose old:=Store.acc 11501%num s.
 destruct T as [T9888 T].
 destruct T as [T9504 T].
 destruct T as [T8138 T].
 destruct T as [T8836 T].
 destruct T as [T76330 T].
 destruct T as [T10526 T].
 destruct T as [T12571 T].
 destruct T as [T41352 T].
 destruct T as [T41358 T].
 destruct T as [T41363 T].
 destruct T as [T41369 T].
 destruct T as [T41375 T].
 destruct T as [T41406 T].
 destruct T as [T11502 T].
 destruct T as [T41343 T].
 destruct T as [T41344 T].
 destruct T as [T10378 T].
 destruct T as [T79174 T].
 destruct T as [T77998 T].
 destruct E as [E76901 E].
 destruct E as [E76330 E].
 destruct E as [E8836 E].
 destruct E as [E8137 E].
 destruct E as [E8138 E].
 destruct E as [E9503 E].
 destruct E as [E9504 E].
 destruct E as [E9888 E].
 destruct E as [E41352 E].
 destruct E as [E41358 E].
 destruct E as [E41363 E].
 destruct E as [E41369 E].
 destruct E as [E41375 E].
 destruct E as [E41406 E].
 destruct E as [E11502 E].
 destruct E as [E21505 E].
 destruct E as [E41378 E].
 destruct E as [E41377 E].
 destruct E as [E41376 E].
 destruct E as [E41370 E].
 destruct E as [E41374 E].
 destruct E as [E41373 E].
 destruct E as [E41372 E].
 destruct E as [E41371 E].
 destruct E as [E41364 E].
 destruct E as [E41368 E].
 destruct E as [E41367 E].
 destruct E as [E41366 E].
 destruct E as [E41365 E].
 destruct E as [E41359 E].
 destruct E as [E41362 E].
 destruct E as [E41361 E].
 destruct E as [E41360 E].
 destruct E as [E41353 E].
 destruct E as [E41357 E].
 destruct E as [E41356 E].
 destruct E as [E41355 E].
 destruct E as [E41354 E].
 destruct E as [E41347 E].
 destruct E as [E41351 E].
 destruct E as [E41350 E].
 destruct E as [E41349 E].
 destruct E as [E41348 E].
 destruct E as [E41339 E].
 destruct E as [E41343 E].
 destruct E as [E41344 E].
 destruct E as [E41342 E].
 destruct E as [E41341 E].
 destruct E as [E41340 E].
 destruct E as [E41338 E].
 destruct E as [E41337 E].
 destruct E as [E13754 E].
 destruct E as [E12571 E].
 destruct E as [E10526 E].
 destruct E as [E10000 E].
 destruct E as [E13466 E].
 destruct E as [E13465 E].
 destruct E as [E12051 E].
 destruct E as [E10378 E].
 destruct E as [E12050 E].
 destruct E as [E79174 E].
 destruct E as [E77888 E].
 destruct E as [E77998 E].
 destruct E as [E77889 E].
 destruct E as [E76678 E].
 have H76901 := alias choices phase te s (76913%num) (76582%num) _ E76901 H76570.
 have H76330 := connect choices phase te s (76342%num) (76913%num) _ E76330 T76330 H76901.
 have H8836 := connect choices phase te s (8836%num) (76342%num) _ E8836 T8836 H76330.
 have H8137 := alias choices phase te s (8137%num) (8836%num) _ E8137 H8836.
 have H8138 := connect choices phase te s (8138%num) (8137%num) _ E8138 T8138 H8137.
 have H9503 := alias choices phase te s (9503%num) (8138%num) _ E9503 H8138.
 have H9504 := connect choices phase te s (9504%num) (9503%num) _ E9504 T9504 H9503.
 have H9888 := connect choices phase te s (9888%num) (9504%num) _ E9888 T9888 H9504.
 have H41352 := leaf choices phase te s (41352%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41400%num)) (@Eref VarOrder.T (41399%num))) E41352 T41352.
 have H41358 := leaf choices phase te s (41358%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41395%num)) (@Eref VarOrder.T (41394%num))) E41358 T41358.
 have H41363 := leaf choices phase te s (41363%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41390%num)) (@Eref VarOrder.T (41389%num))) E41363 T41363.
 have H41369 := leaf choices phase te s (41369%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41385%num)) (@Eref VarOrder.T (41384%num))) E41369 T41369.
 have H41375 := leaf choices phase te s (41375%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41380%num)) (@Eref VarOrder.T (41379%num))) E41375 T41375.
 have H41406 := leaf choices phase te s (41406%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41408%num)) (@Eref VarOrder.T (41407%num))) E41406 T41406.
 have H11502 := connect choices phase te s (11502%num) (11501%num) _ E11502 T11502 H11501.
 have H21505 := alias choices phase te s (21505%num) (11502%num) _ E21505 H11502.
 pose e41378 := choose s (41336%num) (Some (Store.acc (41406%num) s)) None.
 have H41378 := branch choices phase te s (41378%num) (41336%num) (41406%num) (21505%num) (Some (Store.acc (41406%num) s)) None old E41378 H41406 H21505.
 pose e41377 := choose s (30706%num) e41378 None.
 have H41377 := branch choices phase te s (41377%num) (30706%num) (41378%num) (21505%num) e41378 None old E41377 H41378 H21505.
 pose e41376 := choose s (30666%num) e41377 None.
 have H41376 := branch choices phase te s (41376%num) (30666%num) (41377%num) (21505%num) e41377 None old E41376 H41377 H21505.
 pose e41370 := choose s (30588%num) e41376 None.
 have H41370 := branch choices phase te s (41370%num) (30588%num) (41376%num) (21505%num) e41376 None old E41370 H41376 H21505.
 pose e41374 := choose s (29301%num) (Some (Store.acc (41375%num) s)) e41370.
 have H41374 := branch choices phase te s (41374%num) (29301%num) (41375%num) (41370%num) (Some (Store.acc (41375%num) s)) e41370 old E41374 H41375 H41370.
 pose e41373 := choose s (28545%num) e41374 e41370.
 have H41373 := branch choices phase te s (41373%num) (28545%num) (41374%num) (41370%num) e41374 e41370 old E41373 H41374 H41370.
 pose e41372 := choose s (28538%num) e41373 e41370.
 have H41372 := branch choices phase te s (41372%num) (28538%num) (41373%num) (41370%num) e41373 e41370 old E41372 H41373 H41370.
 pose e41371 := choose s (28500%num) e41372 e41370.
 have H41371 := branch choices phase te s (41371%num) (28500%num) (41372%num) (41370%num) e41372 e41370 old E41371 H41372 H41370.
 pose e41364 := choose s (28418%num) e41371 e41370.
 have H41364 := branch choices phase te s (41364%num) (28418%num) (41371%num) (41370%num) e41371 e41370 old E41364 H41371 H41370.
 pose e41368 := choose s (27131%num) (Some (Store.acc (41369%num) s)) e41364.
 have H41368 := branch choices phase te s (41368%num) (27131%num) (41369%num) (41364%num) (Some (Store.acc (41369%num) s)) e41364 old E41368 H41369 H41364.
 pose e41367 := choose s (26375%num) e41368 e41364.
 have H41367 := branch choices phase te s (41367%num) (26375%num) (41368%num) (41364%num) e41368 e41364 old E41367 H41368 H41364.
 pose e41366 := choose s (26368%num) e41367 e41364.
 have H41366 := branch choices phase te s (41366%num) (26368%num) (41367%num) (41364%num) e41367 e41364 old E41366 H41367 H41364.
 pose e41365 := choose s (26329%num) e41366 e41364.
 have H41365 := branch choices phase te s (41365%num) (26329%num) (41366%num) (41364%num) e41366 e41364 old E41365 H41366 H41364.
 pose e41359 := choose s (26247%num) e41365 e41364.
 have H41359 := branch choices phase te s (41359%num) (26247%num) (41365%num) (41364%num) e41365 e41364 old E41359 H41365 H41364.
 pose e41362 := choose s (24926%num) (Some (Store.acc (41363%num) s)) e41359.
 have H41362 := branch choices phase te s (41362%num) (24926%num) (41363%num) (41359%num) (Some (Store.acc (41363%num) s)) e41359 old E41362 H41363 H41359.
 pose e41361 := choose s (24168%num) e41362 e41359.
 have H41361 := branch choices phase te s (41361%num) (24168%num) (41362%num) (41359%num) e41362 e41359 old E41361 H41362 H41359.
 pose e41360 := choose s (24129%num) e41361 e41359.
 have H41360 := branch choices phase te s (41360%num) (24129%num) (41361%num) (41359%num) e41361 e41359 old E41360 H41361 H41359.
 pose e41353 := choose s (24051%num) e41360 e41359.
 have H41353 := branch choices phase te s (41353%num) (24051%num) (41360%num) (41359%num) e41360 e41359 old E41353 H41360 H41359.
 pose e41357 := choose s (22764%num) (Some (Store.acc (41358%num) s)) e41353.
 have H41357 := branch choices phase te s (41357%num) (22764%num) (41358%num) (41353%num) (Some (Store.acc (41358%num) s)) e41353 old E41357 H41358 H41353.
 pose e41356 := choose s (22008%num) e41357 e41353.
 have H41356 := branch choices phase te s (41356%num) (22008%num) (41357%num) (41353%num) e41357 e41353 old E41356 H41357 H41353.
 pose e41355 := choose s (22003%num) e41356 e41353.
 have H41355 := branch choices phase te s (41355%num) (22003%num) (41356%num) (41353%num) e41356 e41353 old E41355 H41356 H41353.
 pose e41354 := choose s (21965%num) e41355 e41353.
 have H41354 := branch choices phase te s (41354%num) (21965%num) (41355%num) (41353%num) e41355 e41353 old E41354 H41355 H41353.
 pose e41347 := choose s (21887%num) e41354 e41353.
 have H41347 := branch choices phase te s (41347%num) (21887%num) (41354%num) (41353%num) e41354 e41353 old E41347 H41354 H41353.
 pose e41351 := choose s (20432%num) (Some (Store.acc (41352%num) s)) e41347.
 have H41351 := branch choices phase te s (41351%num) (20432%num) (41352%num) (41347%num) (Some (Store.acc (41352%num) s)) e41347 old E41351 H41352 H41347.
 pose e41350 := choose s (19676%num) e41351 e41347.
 have H41350 := branch choices phase te s (41350%num) (19676%num) (41351%num) (41347%num) e41351 e41347 old E41350 H41351 H41347.
 pose e41349 := choose s (19670%num) e41350 e41347.
 have H41349 := branch choices phase te s (41349%num) (19670%num) (41350%num) (41347%num) e41350 e41347 old E41349 H41350 H41347.
 pose e41348 := choose s (19631%num) e41349 e41347.
 have H41348 := branch choices phase te s (41348%num) (19631%num) (41349%num) (41347%num) e41349 e41347 old E41348 H41349 H41347.
 pose e41339 := choose s (19553%num) e41348 e41347.
 have H41339 := branch choices phase te s (41339%num) (19553%num) (41348%num) (41347%num) e41348 e41347 old E41339 H41348 H41347.
 have H41344 := leaf choices phase te s (41344%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41345%num))) E41344 T41344.
 pose e41342 := choose s (19334%num) (Some (Store.acc (41344%num) s)) e41339.
 have H41342 := branch choices phase te s (41342%num) (19334%num) (41344%num) (41339%num) (Some (Store.acc (41344%num) s)) e41339 old E41342 H41344 H41339.
 pose e41341 := choose s (19328%num) (Some (zext 32 (Store.acc (41343%num) s))) e41342.
 have H41341 := branch32 choices phase te s (41341%num) (19328%num) (41343%num) (41342%num) e41342 old E41341 T41343 H41342.
 pose e41340 := choose s (19320%num) e41339 e41341.
 have H41340 := branch choices phase te s (41340%num) (19320%num) (41339%num) (41341%num) e41339 e41341 old E41340 H41339 H41341.
 pose e41338 := choose s (19315%num) e41340 e41339.
 have H41338 := branch choices phase te s (41338%num) (19315%num) (41340%num) (41339%num) e41340 e41339 old E41338 H41340 H41339.
 pose e41337 := choose s (11610%num) e41338 None.
 have H41337 := branch choices phase te s (41337%num) (11610%num) (41338%num) (21505%num) e41338 None old E41337 H41338 H21505.
 change (wire te s (41337%num) (resolve (mcause_write s) old)) in H41337.
 have H13754 := alias choices phase te s (13754%num) (41337%num) _ E13754 H41337.
 have H12571 := connect choices phase te s (12571%num) (13754%num) _ E12571 T12571 H13754.
 have H10526 := connect choices phase te s (10526%num) (12571%num) _ E10526 T10526 H12571.
 have H13466 : wire te s (13466%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13466%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13466 Logic.eq_refl.
 have H13465 := alias choices phase te s (13465%num) (13466%num) _ E13465 H13466.
 have H12051 := alias choices phase te s (12051%num) (13465%num) _ E12051 H13465.
 have H10378 := connect choices phase te s (10378%num) (9888%num) _ E10378 T10378 H9888.
 have H12050 := select choices phase te s (12050%num) (10430%num) (10378%num) (12571%num) _ _ E12050 H10378 H12571.
 have H79174 := leaf choices phase te s (79186%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79189%num)) (@Eref VarOrder.T (79188%num))) E79174 T79174.
 have H77888 := select choices phase te s (77900%num) (79187%num) (79186%num) (76581%num) _ _ E77888 H79174 H76569.
 have H77998 := leaf choices phase te s (78010%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78463%num)) (@Eref VarOrder.T (78462%num))) E77998 T77998.
 have H77889 := select choices phase te s (77901%num) (77999%num) (77900%num) (78010%num) _ _ E77889 H77888 H77998.
 have H76678 := select choices phase te s (76690%num) (77895%num) (77901%num) (77900%num) _ _ E76678 H77889 H77888.
 split;first exact (Logic.eq_trans (proj2 H9888) (Logic.eq_sym D)).
 split;first exact (proj2 H10526).
 split;first exact H12051. split.
 - destruct H12050 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 { change (wire te s (76690%num) (resolve (choose s (77895%num) (choose s (77999%num) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None) (Some (Store.acc (78010%num) s))) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None)) (Store.acc (76581%num) s))).
   rewrite !distribute.
   exact H76678. }


Qed.
End RFJointTrapPaths.
Module RFJointTrapLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortTrapBindings GroupWrites CSRPortTrapSilentHistory
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData
 CSRPortTrapLogic.CSRPortTrapLogic CSRPortTrapIntent.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Inductive cell:=SEPC|SCAUSE|MCAUSE.
Definition dut b:=match b with |SEPC=>76571%num |SCAUSE=>76575%num |MCAUSE=>76581%num end.
Definition delay b:=match b with |SEPC=>76572%num |SCAUSE=>76576%num |MCAUSE=>76582%num end.
Definition physical b:=match b with |SEPC=>11075%num |SCAUSE=>11073%num |MCAUSE=>11501%num end.
Definition left_wire b:=match b with |SEPC=>9675%num |SCAUSE=>9674%num |MCAUSE=>9888%num end.
Definition right_wire b:=match b with |SEPC=>10505%num |SCAUSE=>10511%num |MCAUSE=>10526%num end.
Definition issued b:=match b with |SEPC=>sepc_issue |SCAUSE=>scause_issue |MCAUSE=>mcause_issue end.
Definition reported b:=match b with |SEPC=>sepc_reference |SCAUSE=>scause_reference |MCAUSE=>mcause_reference end.
Section Replay.
Variable b:cell.
Definition run_op op prior :=
 norm (resolve (option_map result_of op) prior).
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
 CSRPortTrapWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortTrapWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma sepc_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76571%num x=Store.acc 76571%num (C.next_registers old) /\
 Store.acc 76572%num x=Store.acc 76572%num (C.next_registers old) /\
 Store.acc 11075%num x=Store.acc 11075%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76571%num ltac:(by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sepc_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76572%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sepc_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11075%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sepc_spec_binding Curr)).
Qed.
Lemma sepc_step old past :
 C.state_at [::] prev=Some old -> held SEPC past old ->
 held SEPC (x::past) (view_state v) /\ ports SEPC (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=sepc_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76571%num x=norm (Store.acc 76571%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76572%num x=norm (Store.acc 76572%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11075%num x=norm (Store.acc 11075%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortTrapWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortTrapWriteCones.sepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortTrapWriteCones.scause_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortTrapWriteCones.mcause_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   RFJointTrapPaths.sepc_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortTrapLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=sepc_projection x Ops A0.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sepc_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sepc_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sepc_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76668%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11625%num 11624%num _ _ Boot RefPort).
 change (Store.acc 76572%num (C.next_registers (view_state v))=norm (Store.acc 76571%num x)) in NextL.
 have Read:Store.acc 10505%num x=report SEPC x (spec SEPC past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76571%num (C.next_registers (view_state v))=execute SEPC x (core SEPC past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset. by case:(active x 76042%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11075%num (C.next_registers (view_state v))=retire SEPC x (spec SEPC past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma scause_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76575%num x=Store.acc 76575%num (C.next_registers old) /\
 Store.acc 76576%num x=Store.acc 76576%num (C.next_registers old) /\
 Store.acc 11073%num x=Store.acc 11073%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76575%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scause_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76576%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scause_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11073%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scause_spec_binding Curr)).
Qed.
Lemma scause_step old past :
 C.state_at [::] prev=Some old -> held SCAUSE past old ->
 held SCAUSE (x::past) (view_state v) /\ ports SCAUSE (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=scause_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76575%num x=norm (Store.acc 76575%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76576%num x=norm (Store.acc 76576%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11073%num x=norm (Store.acc 11073%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortTrapWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortTrapWriteCones.sepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortTrapWriteCones.scause_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortTrapWriteCones.mcause_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   RFJointTrapPaths.scause_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))) DW LW RW No.
 have Good:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortTrapLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=scause_projection x Ops A1.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    scause_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    scause_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    scause_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76667%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11623%num 11622%num _ _ Boot RefPort).
 change (Store.acc 76576%num (C.next_registers (view_state v))=norm (Store.acc 76575%num x)) in NextL.
 have Read:Store.acc 10511%num x=report SCAUSE x (spec SCAUSE past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76575%num (C.next_registers (view_state v))=execute SCAUSE x (core SCAUSE past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset. by case:(active x 76042%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11073%num (C.next_registers (view_state v))=retire SCAUSE x (spec SCAUSE past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma mcause_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76581%num x=Store.acc 76581%num (C.next_registers old) /\
 Store.acc 76582%num x=Store.acc 76582%num (C.next_registers old) /\
 Store.acc 11501%num x=Store.acc 11501%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76581%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcause_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76582%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcause_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11501%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcause_spec_binding Curr)).
Qed.
Lemma mcause_step old past :
 C.state_at [::] prev=Some old -> held MCAUSE past old ->
 held MCAUSE (x::past) (view_state v) /\ ports MCAUSE (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mcause_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76581%num x=norm (Store.acc 76581%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76582%num x=norm (Store.acc 76582%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11501%num x=norm (Store.acc 11501%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortTrapWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortTrapWriteCones.sepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortTrapWriteCones.scause_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortTrapWriteCones.mcause_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   RFJointTrapPaths.mcause_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortTrapLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=mcause_projection x Ops A2.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcause_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcause_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcause_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76690%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12051%num 12050%num _ _ Boot RefPort).
 change (Store.acc 76582%num (C.next_registers (view_state v))=norm (Store.acc 76581%num x)) in NextL.
 have Read:Store.acc 10526%num x=report MCAUSE x (spec MCAUSE past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76581%num (C.next_registers (view_state v))=execute MCAUSE x (core MCAUSE past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset. by case:(active x 76042%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11501%num (C.next_registers (view_state v))=retire MCAUSE x (spec MCAUSE past)).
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
   - exact (proj2 (CSRPortTrapStep.sepc_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortTrapStep.scause_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortTrapStep.mcause_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (sepc_step v Eval old prior Before).
   - exact (scause_step v Eval old prior Before).
   exact (mcause_step v Eval old prior Before). }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.

Definition update_bit (op:option bool) old:=if op is Some b then b else old.
Definition pulse i (cmd:option command) :=
 option_map (fun c=>nth false (norm (result_of c)) i) cmd.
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


Definition line b:=match b with SEPC=>CSR_sepc|SCAUSE=>CSR_scause|MCAUSE=>CSR_mcause end.
Lemma observed b: List.In (line b) rows.
Proof. case:b;[do 19 right|do 21 right|do 26 right]; by left. Qed.
Lemma selectors b:
 enable (line b)=CSRPortResetFacts.CSRPortResetFacts.common_enable
 (match b with SEPC=>9987%num|SCAUSE=>9991%num|MCAUSE=>10001%num end) /\
 lhs (line b)=left_wire b /\ rhs (line b)=right_wire b /\ CheckerRows.CheckerRows.width (line b)=64.
Proof. case:b;by repeat split. Qed.
Section Terminal.
Context {choices:F.invalid_choices} {inputs:seq (VarOrder.T*seq bits)} {result:C.execution}.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Variable b:cell.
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


Theorem sepc_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_62_25 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope SEPC choices inputs result).
Proof. exact (run_iff SEPC choices inputs result). Qed.

Theorem scause_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_60_27 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope SCAUSE choices inputs result).
Proof. exact (run_iff SCAUSE choices inputs result). Qed.

Theorem mcause_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_55_32 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope MCAUSE choices inputs result).
Proof. exact (run_iff MCAUSE choices inputs result). Qed.

(* Isolate the last trap on each side only when no newer effective
   command or reset has hidden it. Earlier events need not correspond. *)
Definition last_d b stores x:=
 exists newer older, behead (behead stores) = List.app newer (x::older) /\
 List.Forall (fun t=>reset t=false /\ issued b t=None) newer.
Definition last_r b stores y:=
 exists newer older (clocked:bool), samples_at_output stores=List.app newer ((clocked,y)::older) /\
 List.Forall (fun t:bool*Store.t=>(t.1 && active t.2 10444%num)=false /\ reported b t.2=None) newer /\
 (clocked && active y 10444%num)=false.
Lemma last_bit_d b stores x word i : last_d b stores x -> reset x=false -> issued b x=Some (Trap word) ->
 LatestBoolSources.LatestBoolSources.last_source (dport b i) (behead (behead stores))
 (nth false (norm word) i).
Proof.
 move=> [newer [older [Cut Quiet]]] R0 W.
 exists newer,x,older. split;first exact Cut.
 split.
 - unfold LatestBoolSources.LatestBoolSources.quiet.
   apply List.Forall_forall. move=>t InT.
   have [F0 N]:=proj1 (List.Forall_forall _ _) Quiet t InT.
   by rewrite /dport F0 N.
 by rewrite /dport R0 W.
Qed.
Lemma last_bit_r b stores y word i : last_r b stores y -> reported b y=Some (Trap word) ->
 LatestBoolSources.LatestBoolSources.last_source (rport b i) (samples_at_output stores)
 (nth false (norm word) i).
Proof.
 move=> [newer [older [tag [Cut [Quiet R0]]]]] W.
 exists newer,(tag,y),older. split;first exact Cut.
 split.
 - unfold LatestBoolSources.LatestBoolSources.quiet.
   apply List.Forall_forall. move=>t InT.
   have [F0 N]:=proj1 (List.Forall_forall _ _) Quiet t InT.
   by rewrite /rport F0 N.
 rewrite /rport. cbn [fst snd]. by rewrite R0 W.
Qed.
Theorem trap_sources b stores x y u v:
 last_d b stores x -> reset x=false -> issued b x=Some (Trap u) ->
 last_r b stores y -> reported b y=Some (Trap v) ->
 (preserved b stores <-> norm u=norm v).
Proof.
 move=> H Reset D K Ref.
 have Dt:core b (behead (behead stores))=norm u.
 { apply (@eq_from_nth _ false);first by rewrite core_size /norm fit_uint_low size_low.
   move=>i. rewrite core_size=>Bound.
   rewrite (dut_bit _ _ _ Bound).
   exact (LatestBoolSources.LatestBoolSources.latest_source _ _ _ _ (last_bit_d _ _ _ _ i H Reset D)). }
 have Rt:visible b stores=norm v.
 { apply (@eq_from_nth _ false);first by rewrite visible_size /norm fit_uint_low size_low.
   move=>i. rewrite visible_size=>Bound.
   rewrite (ref_output _ _ _ Bound).
   exact (LatestBoolSources.LatestBoolSources.latest_source _ _ _ _ (last_bit_r _ _ _ _ i K Ref)). }
 rewrite -Dt -Rt. exact (whole _ _).
Qed.

Theorem terminal b choices inputs result initial stores st x y u v :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some st ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) st ->
 last_d b stores x -> reset x=false -> issued b x=Some (Trap u) ->
 last_r b stores y -> reported b y=Some (Trap v) ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result)
  <-> norm u=norm v).
Proof.
 move=> Run Init Log Root On H R0 D0 K R1.
 have [t [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have T:=local_iff initial Init t te Snap b stores Log.
 have B:=trap_sources b stores x y u v H R0 D0 K R1.
 split;first exact (fun Check => proj1 B (proj1 T Check On)).
 exact (fun Match => proj2 T (fun _=>proj2 B Match)).
Qed.
End RFJointTrapLedger.

Module RFJointTrapCause.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortDecode.CSRPortDecode CSRPortTrapIntent RFJointTrapLedger EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition slot (supervisor:bool):=if supervisor then SCAUSE else MCAUSE.
Definition interrupt_or_code s:=run_binop Bor 64 4 (Store.acc 78463%num s) (Store.acc 78462%num s).
Definition exception_code s:=run_binop Bcat 1 63 (literal 1 (zeros 1))
  (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc 19341%num s)).
Definition origin (sup:bool) s:=reset s=false /\ active s 77895%num=true /\ active s 77999%num=sup.
Definition target (sup:bool) s:=active s 11610%num=true /\ active s 19315%num=true /\
 active s 19320%num=sup /\ (if sup then active s 19449%num=false /\ active s 19455%num=true
 else active s 19328%num=false /\ active s 19334%num=true).
Lemma writes sup x: origin sup x -> issued (slot sup) x=Some (Trap (interrupt_or_code x)).
Proof.
 case:sup=>[[R0 [E A]]|[R0 [E A]]].
 - by rewrite /issued /slot /scause_issue /choose R0 E A.
 by rewrite /issued /slot /mcause_issue /choose R0 E A.
Qed.
Import CSRPortALU.CSRPortALU.
Definition scause_software (s:Store.t) : option command :=
 let e31149 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op0 s))) None in
 let e31148 := branch (active s (30706%num)) e31149 None in
 let e31147 := branch (active s (30666%num)) e31148 None in
 let e31141 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31147 None in
 let e31145 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op1 s))) e31141 in
 let e31144 := branch (active s (28545%num)) e31145 e31141 in
 let e31143 := branch (active s (28538%num)) e31144 e31141 in
 let e31142 := branch (active s (28500%num)) e31143 e31141 in
 let e31135 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31142 e31141 in
 let e31139 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op2 s))) e31135 in
 let e31138 := branch (active s (26375%num)) e31139 e31135 in
 let e31137 := branch (active s (26368%num)) e31138 e31135 in
 let e31136 := branch (active s (26329%num)) e31137 e31135 in
 let e31130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31136 e31135 in
 let e31133 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op3 s))) e31130 in
 let e31132 := branch (active s (24168%num)) e31133 e31130 in
 let e31131 := branch (active s (24129%num)) e31132 e31130 in
 let e31124 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31131 e31130 in
 let e31128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op4 s))) e31124 in
 let e31127 := branch (active s (22008%num)) e31128 e31124 in
 let e31126 := branch (active s (22003%num)) e31127 e31124 in
 let e31125 := branch (active s (21965%num)) e31126 e31124 in
 let e31118 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31125 e31124 in
 let e31122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322)))) (Some (Software (op5 s))) e31118 in
 let e31121 := branch (active s (19676%num)) e31122 e31118 in
 let e31120 := branch (active s (19670%num)) e31121 e31118 in
 let e31119 := branch (active s (19631%num)) e31120 e31118 in
 let e31112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31119 e31118 in
 e31112.
Lemma scause_take (s:Store.t) (ordinary:option command):
 target true s ->
 ( let e31115 := branch (active s (19455%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) ordinary in
 let e31114 := branch (active s (19449%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e31115 in
 let e31113 := branch (active s (19320%num)) e31114 ordinary in
 let e31111 := branch (active s (19315%num)) e31113 ordinary in
 let e31110 := branch (active s (11610%num)) e31111 None in
 e31110) = Some (Trap (exception_code s)).
Proof.
 move=> [L [E [D [N Y]]]].
 by rewrite /branch L E D N Y.
Qed.
Definition mcause_software (s:Store.t) : option command :=
 let e41378 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op0 s))) None in
 let e41377 := branch (active s (30706%num)) e41378 None in
 let e41376 := branch (active s (30666%num)) e41377 None in
 let e41370 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41376 None in
 let e41374 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op1 s))) e41370 in
 let e41373 := branch (active s (28545%num)) e41374 e41370 in
 let e41372 := branch (active s (28538%num)) e41373 e41370 in
 let e41371 := branch (active s (28500%num)) e41372 e41370 in
 let e41364 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41371 e41370 in
 let e41368 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op2 s))) e41364 in
 let e41367 := branch (active s (26375%num)) e41368 e41364 in
 let e41366 := branch (active s (26368%num)) e41367 e41364 in
 let e41365 := branch (active s (26329%num)) e41366 e41364 in
 let e41359 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41365 e41364 in
 let e41362 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op3 s))) e41359 in
 let e41361 := branch (active s (24168%num)) e41362 e41359 in
 let e41360 := branch (active s (24129%num)) e41361 e41359 in
 let e41353 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41360 e41359 in
 let e41357 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op4 s))) e41353 in
 let e41356 := branch (active s (22008%num)) e41357 e41353 in
 let e41355 := branch (active s (22003%num)) e41356 e41353 in
 let e41354 := branch (active s (21965%num)) e41355 e41353 in
 let e41347 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41354 e41353 in
 let e41351 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834)))) (Some (Software (op5 s))) e41347 in
 let e41350 := branch (active s (19676%num)) e41351 e41347 in
 let e41349 := branch (active s (19670%num)) e41350 e41347 in
 let e41348 := branch (active s (19631%num)) e41349 e41347 in
 let e41339 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41348 e41347 in
 e41339.
Lemma mcause_take (s:Store.t) (ordinary:option command):
 target false s ->
 ( let e41342 := branch (active s (19334%num)) (Some (Trap (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))))) ordinary in
 let e41341 := branch (active s (19328%num)) (Some (Trap (zext 32 (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s)))))) e41342 in
 let e41340 := branch (active s (19320%num)) ordinary e41341 in
 let e41338 := branch (active s (19315%num)) e41340 ordinary in
 let e41337 := branch (active s (11610%num)) e41338 None in
 e41337) = Some (Trap (exception_code s)).
Proof.
 move=> [L [E [D [N Y]]]].
 by rewrite /branch L E D N Y.
Qed.

Lemma captures sup x: target sup x -> reported (slot sup) x=Some (Trap (exception_code x)).
Proof.
 case:sup=>T.
 - exact (scause_take x (scause_software x) T).
 exact (mcause_take x (mcause_software x) T).
Qed.
Definition code n:=run_binop Bcat 1 63 (literal 1 (zeros 1))
  (run_binop Bcat 57 6 (literal 57 (zeros 57)) (from_nat 6 n)).
Lemma extends m:run_binop Bor 64 4 (zeros 64) (from_nat 4 (cause m))=code (cause m).
Proof. unfold cause. split_priority m. Qed.
Lemma recovers m:to_nat (norm (code (cause m)))=cause m.
Proof. unfold cause. split_priority m. Qed.
(* The two last events can be from different cycles. Synchronous cause
   equality compares the selected priority codes, not their full masks. *)
Theorem priorities {choices ph0 state0 st0 env0 ph1 state1 st1 env1}
 (v:S.snapshot choices ph0 state0 st0 env0) (w:S.snapshot choices ph1 state1 st1 env1)
 sup inputs result initial stores st m n:
 let x:=C.current_values st0 in let y:=C.current_values st1 in
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some st ->
 CheckerRows.CheckerRows.enabled (line (slot sup)) choices (R.observation_phase inputs) st ->
 last_d (slot sup) stores x -> origin sup x ->
 last_r (slot sup) stores y -> target sup y ->
 Store.acc 78466%num x=vector m -> Store.acc 77856%num x=[::false] ->
 EventPortReferenceVector.EventPortReferenceVector.flags n y ->
 (CheckerRows.CheckerRows.property (line (slot sup)) choices (R.observation_phase inputs) (C.final_state result)
  <-> cause m=cause n).
Proof.
 move=>x y Run Init Log Root On HD D HR Ref Bits Sync Flags.
 have T:=terminal (slot sup) choices inputs result initial stores st x y _ _
    Run Init Log Root On HD (proj1 D) (writes _ _ D) HR (captures _ _ Ref).
 have [I K]:=CSRPortCauseInput.CSRPortCauseInput.actual v m Bits Sync.
 have [_ W]:=EventPortReferenceVector.EventPortReferenceVector.priority w n Flags.
 unfold interrupt_or_code,exception_code,x,y in T.
 rewrite I K W (extends m) in T.
 split.
 - move=>Check. have E:=proj1 T Check.
   exact (Logic.eq_trans (Logic.eq_sym (recovers m)) (Logic.eq_trans (f_equal to_nat E) (recovers n))).
 move=> Eq. apply (proj2 T). by rewrite Eq.
Qed.
End RFJointTrapCause.

Definition trap_visible_audit :=
 (@RFJointTrapPaths.sepc_output,
  @RFJointTrapPaths.scause_output,
  @RFJointTrapPaths.mcause_output,
  @RFJointTrapLedger.sepc_carry,
  @RFJointTrapLedger.sepc_step,
  @RFJointTrapLedger.scause_carry,
  @RFJointTrapLedger.scause_step,
  @RFJointTrapLedger.mcause_carry,
  @RFJointTrapLedger.mcause_step,
  @RFJointTrapLedger.history,
  @RFJointTrapLedger.dut_bit,
  @RFJointTrapLedger.ref_bit,
  @RFJointTrapLedger.ref_output,
  @RFJointTrapLedger.whole,
  @RFJointTrapLedger.ready,
  @RFJointTrapLedger.local_iff,
  @RFJointTrapLedger.run_iff,
  @RFJointTrapLedger.sepc_iff,
  @RFJointTrapLedger.scause_iff,
  @RFJointTrapLedger.mcause_iff,
  @RFJointTrapLedger.last_bit_d,
  @RFJointTrapLedger.last_bit_r,
  @RFJointTrapLedger.trap_sources,
  @RFJointTrapLedger.terminal,
  @RFJointTrapCause.writes,
  @RFJointTrapCause.captures,
  @RFJointTrapCause.extends,
  @RFJointTrapCause.recovers,
  @RFJointTrapCause.priorities).
Print Assumptions trap_visible_audit.
