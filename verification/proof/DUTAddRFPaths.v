From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPath.
Definition dut_add_rf2_edges : seq selected_edge := [::RefNode (46145%num) (46147%num);
MuxNode (46147%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; true; true]) (@Eref VarOrder.T (8099%num))) (45873%num) (46148%num) false;
MuxNode (46148%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; true; true]) (@Eref VarOrder.T (8099%num))) (45876%num) (46149%num) false;
MuxNode (46149%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; true; true]) (@Eref VarOrder.T (8099%num))) (45879%num) (46150%num) false;
MuxNode (46150%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; true; true]) (@Eref VarOrder.T (8099%num))) (45882%num) (46151%num) false;
MuxNode (46151%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; true; true]) (@Eref VarOrder.T (8099%num))) (45885%num) (46152%num) false;
MuxNode (46152%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; true; true]) (@Eref VarOrder.T (8099%num))) (45888%num) (46153%num) false;
MuxNode (46153%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; true; true]) (@Eref VarOrder.T (8099%num))) (45891%num) (46154%num) false;
MuxNode (46154%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; true; true]) (@Eref VarOrder.T (8099%num))) (45894%num) (46155%num) false;
MuxNode (46155%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; false; true]) (@Eref VarOrder.T (8099%num))) (45897%num) (46156%num) false;
MuxNode (46156%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; false; true]) (@Eref VarOrder.T (8099%num))) (45900%num) (46157%num) false;
MuxNode (46157%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; false; true]) (@Eref VarOrder.T (8099%num))) (45903%num) (46158%num) false;
MuxNode (46158%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; false; true]) (@Eref VarOrder.T (8099%num))) (45906%num) (46159%num) false;
MuxNode (46159%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; false; true]) (@Eref VarOrder.T (8099%num))) (45909%num) (46160%num) false;
MuxNode (46160%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; false; true]) (@Eref VarOrder.T (8099%num))) (45912%num) (46161%num) false;
MuxNode (46161%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; false; true]) (@Eref VarOrder.T (8099%num))) (45915%num) (46162%num) false;
MuxNode (46162%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (8099%num))) (45918%num) (46163%num) false;
MuxNode (46163%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (8099%num))) (45921%num) (46164%num) false;
MuxNode (46164%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (8099%num))) (45924%num) (46165%num) false;
MuxNode (46165%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (8099%num))) (45927%num) (46166%num) false;
MuxNode (46166%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (8099%num))) (45930%num) (46167%num) false;
MuxNode (46167%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (8099%num))) (45933%num) (46168%num) false;
MuxNode (46168%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (8099%num))) (45936%num) (46169%num) false;
MuxNode (46169%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (8099%num))) (45939%num) (46170%num) false;
MuxNode (46170%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (8099%num))) (45942%num) (46171%num) false;
MuxNode (46171%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (8099%num))) (45945%num) (46172%num) false;
MuxNode (46172%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (8099%num))) (45948%num) (46173%num) false;
MuxNode (46173%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (8099%num))) (45951%num) (46174%num) false;
MuxNode (46174%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (8099%num))) (45954%num) (46175%num) false;
MuxNode (46175%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (8099%num))) (45957%num) (46176%num) false;
MuxNode (46176%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (8099%num))) (45960%num) (46177%num) true].
Definition dut_add_rf2_positions : seq nat := [::16343;16342;16341;16340;16339;16338;16337;16336;16335;16334;16333;16332;16331;16330;16329;16328;16327;16326;16325;16324;16323;16322;16321;16320;16319;16318;16317;16316;16315;16314;16313].
Lemma dut_add_rf2_actual_ast : map edge_statement dut_add_rf2_edges = map (nth (@Sskip VarOrder.T) lo_module_0_stmts) dut_add_rf2_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_add_rf2_connected : path_connected (46145%num) (45960%num) dut_add_rf2_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem dut_add_rf2_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) dut_add_rf2_edges ->
 Store.acc (46145%num) store = DAC.fit (Fuint 64) (Store.acc (45960%num) store).
Proof. move=> Ready. exact (selected_path_value choices phase path te store _ _ (45960%num) Ready dut_add_rf2_connected). Qed.
Print Assumptions dut_add_rf2_path_value.
Definition dut_add_rf3_edges : seq selected_edge := [::RefNode (46094%num) (46096%num);
MuxNode (46096%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; true; true]) (@Eref VarOrder.T (8098%num))) (45873%num) (46097%num) false;
MuxNode (46097%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; true; true]) (@Eref VarOrder.T (8098%num))) (45876%num) (46098%num) false;
MuxNode (46098%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; true; true]) (@Eref VarOrder.T (8098%num))) (45879%num) (46099%num) false;
MuxNode (46099%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; true; true]) (@Eref VarOrder.T (8098%num))) (45882%num) (46100%num) false;
MuxNode (46100%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; true; true]) (@Eref VarOrder.T (8098%num))) (45885%num) (46101%num) false;
MuxNode (46101%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; true; true]) (@Eref VarOrder.T (8098%num))) (45888%num) (46102%num) false;
MuxNode (46102%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; true; true]) (@Eref VarOrder.T (8098%num))) (45891%num) (46103%num) false;
MuxNode (46103%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; true; true]) (@Eref VarOrder.T (8098%num))) (45894%num) (46104%num) false;
MuxNode (46104%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; false; true]) (@Eref VarOrder.T (8098%num))) (45897%num) (46105%num) false;
MuxNode (46105%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; false; true]) (@Eref VarOrder.T (8098%num))) (45900%num) (46106%num) false;
MuxNode (46106%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; false; true]) (@Eref VarOrder.T (8098%num))) (45903%num) (46107%num) false;
MuxNode (46107%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; false; true]) (@Eref VarOrder.T (8098%num))) (45906%num) (46108%num) false;
MuxNode (46108%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; false; true]) (@Eref VarOrder.T (8098%num))) (45909%num) (46109%num) false;
MuxNode (46109%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; false; true]) (@Eref VarOrder.T (8098%num))) (45912%num) (46110%num) false;
MuxNode (46110%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; false; true]) (@Eref VarOrder.T (8098%num))) (45915%num) (46111%num) false;
MuxNode (46111%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (8098%num))) (45918%num) (46112%num) false;
MuxNode (46112%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (8098%num))) (45921%num) (46113%num) false;
MuxNode (46113%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (8098%num))) (45924%num) (46114%num) false;
MuxNode (46114%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (8098%num))) (45927%num) (46115%num) false;
MuxNode (46115%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (8098%num))) (45930%num) (46116%num) false;
MuxNode (46116%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (8098%num))) (45933%num) (46117%num) false;
MuxNode (46117%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (8098%num))) (45936%num) (46118%num) false;
MuxNode (46118%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (8098%num))) (45939%num) (46119%num) false;
MuxNode (46119%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (8098%num))) (45942%num) (46120%num) false;
MuxNode (46120%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (8098%num))) (45945%num) (46121%num) false;
MuxNode (46121%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (8098%num))) (45948%num) (46122%num) false;
MuxNode (46122%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (8098%num))) (45951%num) (46123%num) false;
MuxNode (46123%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (8098%num))) (45954%num) (46124%num) false;
MuxNode (46124%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (8098%num))) (45957%num) (46125%num) true].
Definition dut_add_rf3_positions : seq nat := [::16393;16392;16391;16390;16389;16388;16387;16386;16385;16384;16383;16382;16381;16380;16379;16378;16377;16376;16375;16374;16373;16372;16371;16370;16369;16368;16367;16366;16365;16364].
Lemma dut_add_rf3_actual_ast : map edge_statement dut_add_rf3_edges = map (nth (@Sskip VarOrder.T) lo_module_0_stmts) dut_add_rf3_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_add_rf3_connected : path_connected (46094%num) (45957%num) dut_add_rf3_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem dut_add_rf3_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) dut_add_rf3_edges ->
 Store.acc (46094%num) store = DAC.fit (Fuint 64) (Store.acc (45957%num) store).
Proof. move=> Ready. exact (selected_path_value choices phase path te store _ _ (45957%num) Ready dut_add_rf3_connected). Qed.
Print Assumptions dut_add_rf3_path_value.
