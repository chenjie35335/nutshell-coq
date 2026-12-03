From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates.
(* Exact model SHA256 63a3b29b066b1facaec134996ccefec3150922de3913c5265893710b3f41f3b4. This is a type constraint certificate. Every
   dependency/readiness/type operation below is re-evaluated in Coq; Python
   node order and frontier selection are not trusted premises. *)
Definition dut_isu_operand_type_frontier : seq (VarOrder.T * fgtyp) := [::(8015%num,Fuint 3);(8017%num,Fuint 64);(8019%num,Fuint 5);(8021%num,Fuint 1);(8023%num,Fuint 1);(8025%num,Fuint 64);(8027%num,Fuint 5);(8029%num,Fuint 1);(8088%num,Fuint 64);(8098%num,Fuint 5);(8099%num,Fuint 5);(8102%num,Fuint 1);(8103%num,Fuint 1);(8141%num,Fuint 39);(45873%num,Fuint 64);(45876%num,Fuint 64);(45879%num,Fuint 64);(45882%num,Fuint 64);(45885%num,Fuint 64);(45888%num,Fuint 64);(45891%num,Fuint 64);(45894%num,Fuint 64);(45897%num,Fuint 64);(45900%num,Fuint 64);(45903%num,Fuint 64);(45906%num,Fuint 64);(45909%num,Fuint 64);(45912%num,Fuint 64);(45915%num,Fuint 64);(45918%num,Fuint 64);(45921%num,Fuint 64);(45924%num,Fuint 64);(45927%num,Fuint 64);(45930%num,Fuint 64);(45933%num,Fuint 64);(45936%num,Fuint 64);(45939%num,Fuint 64);(45942%num,Fuint 64);(45945%num,Fuint 64);(45948%num,Fuint 64);(45951%num,Fuint 64);(45954%num,Fuint 64);(45957%num,Fuint 64);(45960%num,Fuint 64);(45963%num,Fuint 64);(45966%num,Fuint 64)].
Definition dut_isu_operand_type_nodes : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_16298;lo_module_0_stmt_16299;lo_module_0_stmt_16300;lo_module_0_stmt_16301;lo_module_0_stmt_16302;lo_module_0_stmt_16345;lo_module_0_stmt_16227;lo_module_0_stmt_16228;lo_module_0_stmt_16229;lo_module_0_stmt_16223;lo_module_0_stmt_16230;lo_module_0_stmt_16224;lo_module_0_stmt_16225;lo_module_0_stmt_16226;lo_module_0_stmt_16243;lo_module_0_stmt_16244;lo_module_0_stmt_16346;lo_module_0_stmt_16349;lo_module_0_stmt_16235;lo_module_0_stmt_16236;lo_module_0_stmt_16237;lo_module_0_stmt_16238;lo_module_0_stmt_16247;lo_module_0_stmt_16248;lo_module_0_stmt_16249;lo_module_0_stmt_16303;lo_module_0_stmt_16304;lo_module_0_stmt_16347;lo_module_0_stmt_16350;lo_module_0_stmt_16305;lo_module_0_stmt_16306;lo_module_0_stmt_16307;lo_module_0_stmt_16308;lo_module_0_stmt_16309;lo_module_0_stmt_16310;lo_module_0_stmt_16311;lo_module_0_stmt_16312;lo_module_0_stmt_16313;lo_module_0_stmt_16314;lo_module_0_stmt_16315;lo_module_0_stmt_16316;lo_module_0_stmt_16317;lo_module_0_stmt_16318;lo_module_0_stmt_16319;lo_module_0_stmt_16320;lo_module_0_stmt_16321;lo_module_0_stmt_16322;lo_module_0_stmt_16323;lo_module_0_stmt_16324;lo_module_0_stmt_16325;lo_module_0_stmt_16326;lo_module_0_stmt_16327;lo_module_0_stmt_16328;lo_module_0_stmt_16329;lo_module_0_stmt_16330;lo_module_0_stmt_16331;lo_module_0_stmt_16332;lo_module_0_stmt_16333;lo_module_0_stmt_16334;lo_module_0_stmt_16335;lo_module_0_stmt_16336;lo_module_0_stmt_16337;lo_module_0_stmt_16338;lo_module_0_stmt_16339;lo_module_0_stmt_16340;lo_module_0_stmt_16341;lo_module_0_stmt_16342;lo_module_0_stmt_16343;lo_module_0_stmt_16344;lo_module_0_stmt_16348;lo_module_0_stmt_16351;lo_module_0_stmt_16576;lo_module_0_stmt_16352;lo_module_0_stmt_16395;lo_module_0_stmt_16231;lo_module_0_stmt_16232;lo_module_0_stmt_16233;lo_module_0_stmt_16234;lo_module_0_stmt_16245;lo_module_0_stmt_16246;lo_module_0_stmt_16396;lo_module_0_stmt_16399;lo_module_0_stmt_16239;lo_module_0_stmt_16240;lo_module_0_stmt_16241;lo_module_0_stmt_16242;lo_module_0_stmt_16250;lo_module_0_stmt_16251;lo_module_0_stmt_16252;lo_module_0_stmt_16353;lo_module_0_stmt_16354;lo_module_0_stmt_16397;lo_module_0_stmt_16400;lo_module_0_stmt_16355;lo_module_0_stmt_16356;lo_module_0_stmt_16357;lo_module_0_stmt_16358;lo_module_0_stmt_16359;lo_module_0_stmt_16360;lo_module_0_stmt_16361;lo_module_0_stmt_16362;lo_module_0_stmt_16363;lo_module_0_stmt_16364;lo_module_0_stmt_16365;lo_module_0_stmt_16366;lo_module_0_stmt_16367;lo_module_0_stmt_16368;lo_module_0_stmt_16369;lo_module_0_stmt_16370;lo_module_0_stmt_16371;lo_module_0_stmt_16372;lo_module_0_stmt_16373;lo_module_0_stmt_16374;lo_module_0_stmt_16375;lo_module_0_stmt_16376;lo_module_0_stmt_16377;lo_module_0_stmt_16378;lo_module_0_stmt_16379;lo_module_0_stmt_16380;lo_module_0_stmt_16381;lo_module_0_stmt_16382;lo_module_0_stmt_16383;lo_module_0_stmt_16384;lo_module_0_stmt_16385;lo_module_0_stmt_16386;lo_module_0_stmt_16387;lo_module_0_stmt_16388;lo_module_0_stmt_16389;lo_module_0_stmt_16390;lo_module_0_stmt_16391;lo_module_0_stmt_16392;lo_module_0_stmt_16393;lo_module_0_stmt_16394;lo_module_0_stmt_16398;lo_module_0_stmt_16401;lo_module_0_stmt_16577].
Definition dut_isu_operand_type_targets : seq VarOrder.T := [::45873%num;45876%num;45879%num;45882%num;45885%num;45888%num;45891%num;45894%num;45897%num;45900%num;45903%num;45906%num;45909%num;45912%num;45915%num;45918%num;45921%num;45924%num;45927%num;45930%num;45933%num;45936%num;45939%num;45942%num;45945%num;45948%num;45951%num;45954%num;45957%num;45960%num;46094%num;46096%num;46097%num;46098%num;46099%num;46100%num;46101%num;46102%num;46103%num;46104%num;46105%num;46106%num;46107%num;46108%num;46109%num;46110%num;46111%num;46112%num;46113%num;46114%num;46115%num;46116%num;46117%num;46118%num;46119%num;46120%num;46121%num;46122%num;46123%num;46124%num;46125%num;46145%num;46147%num;46148%num;46149%num;46150%num;46151%num;46152%num;46153%num;46154%num;46155%num;46156%num;46157%num;46158%num;46159%num;46160%num;46161%num;46162%num;46163%num;46164%num;46165%num;46166%num;46167%num;46168%num;46169%num;46170%num;46171%num;46172%num;46173%num;46174%num;46175%num;46176%num;46177%num].
Lemma dut_isu_operand_type_flow_certificate :
 check_type_targets dut_isu_operand_type_targets (Fuint 64)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem dut_isu_operand_types_from_type_equations actual :
 frontier_type_facts actual dut_isu_operand_type_frontier ->
 List.Forall (type_node_equation actual) dut_isu_operand_type_nodes ->
 forall identifier, List.In identifier dut_isu_operand_type_targets -> TE.vtyp identifier actual = Fuint 64.
Proof.
 move=> Frontiers Equations identifier Member.
 exact (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes
 dut_isu_operand_type_targets (Fuint 64) actual Frontiers Equations dut_isu_operand_type_flow_certificate identifier Member).
Qed.
Theorem dut_isu_operand_types_from_formal_node_equations choices phase path actual store :
 frontier_type_facts actual dut_isu_operand_type_frontier ->
 List.Forall (fun statement => match statement with
 | Snode sink body => TFN.final_node_equation choices phase path actual store sink body | _ => False end)
 dut_isu_operand_type_nodes ->
 forall identifier, List.In identifier dut_isu_operand_type_targets -> TE.vtyp identifier actual = Fuint 64.
Proof.
 move=> Frontiers Equations.
 apply dut_isu_operand_types_from_type_equations; [exact Frontiers|].
 exact (formal_node_equations_give_type_equations choices phase path actual store dut_isu_operand_type_nodes Equations).
Qed.
Print Assumptions dut_isu_operand_types_from_formal_node_equations.
