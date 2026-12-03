From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_slot0_push_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_62062;lo_module_0_stmt_62063;lo_module_0_stmt_62064;lo_module_0_stmt_62057;lo_module_0_stmt_62058;lo_module_0_stmt_62059;lo_module_0_stmt_62061;lo_module_0_stmt_62617;lo_module_0_stmt_62618;lo_module_0_stmt_62829;lo_module_0_stmt_62060;lo_module_0_stmt_62065;lo_module_0_stmt_62066;lo_module_0_stmt_62109;lo_module_0_stmt_62332;lo_module_0_stmt_62333;lo_module_0_stmt_62565;lo_module_0_stmt_62830;lo_module_0_stmt_63062;lo_module_0_stmt_63284;lo_module_0_stmt_62824;lo_module_0_stmt_62108;lo_module_0_stmt_62327;lo_module_0_stmt_62328;lo_module_0_stmt_62561;lo_module_0_stmt_62825;lo_module_0_stmt_63058;lo_module_0_stmt_63280;lo_module_0_stmt_62849;lo_module_0_stmt_62113;lo_module_0_stmt_62352;lo_module_0_stmt_62353;lo_module_0_stmt_62581;lo_module_0_stmt_62850;lo_module_0_stmt_63078;lo_module_0_stmt_63300;lo_module_0_stmt_62844;lo_module_0_stmt_62112;lo_module_0_stmt_62347;lo_module_0_stmt_62348;lo_module_0_stmt_62577;lo_module_0_stmt_62845;lo_module_0_stmt_63074;lo_module_0_stmt_63296;lo_module_0_stmt_62619;lo_module_0_stmt_62067;lo_module_0_stmt_62122;lo_module_0_stmt_62123;lo_module_0_stmt_62397;lo_module_0_stmt_62620;lo_module_0_stmt_62894;lo_module_0_stmt_63116;lo_module_0_stmt_63992;lo_module_0_stmt_64212;lo_module_0_stmt_63991;lo_module_0_stmt_64211;lo_module_0_stmt_63996;lo_module_0_stmt_64216;lo_module_0_stmt_63995;lo_module_0_stmt_64215;lo_module_0_stmt_63950;lo_module_0_stmt_64170].
Definition queue_slot0_push_frontier (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) := [::(314%num,(Fuint 2,from_nat 2 0));(836%num,(Fuint 5,w836));(839%num,(Fuint 1,w839));(848%num,(Fuint 7,w848));(851%num,(Fuint 3,w851));(974%num,(Fuint 64,w974));(1330%num,(Fuint 1,from_nat 1 1));(1332%num,(Fuint 1,from_nat 1 1));(2221%num,(Fuint 1,from_nat 1 0));(2223%num,(Fuint 1,from_nat 1 1));(2907%num,(Fuint 5,w2907));(2909%num,(Fuint 1,w2909));(2915%num,(Fuint 7,w2915));(2917%num,(Fuint 3,w2917));(2999%num,(Fuint 64,w2999));(3342%num,(Fuint 5,from_nat 5 1));(3343%num,(Fuint 1,from_nat 1 1));(3346%num,(Fuint 7,from_nat 7 64));(3347%num,(Fuint 3,from_nat 3 0));(3388%num,(Fuint 64,from_nat 64 3211443))].
Definition queue_slot0_push_targets := [::(846%num,(Fuint 7,from_nat 7 64));(849%num,(Fuint 3,from_nat 3 0));(834%num,(Fuint 5,from_nat 5 1));(837%num,(Fuint 1,from_nat 1 1));(972%num,(Fuint 64,from_nat 64 3211443));(847%num,(Fuint 7,from_nat 7 0));(850%num,(Fuint 3,from_nat 3 0));(835%num,(Fuint 5,from_nat 5 0));(838%num,(Fuint 1,from_nat 1 0));(973%num,(Fuint 64,from_nat 64 0))].
Lemma queue_slot0_push_certificate (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 all(fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999) queue_slot0_push_nodes)) queue_slot0_push_targets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem queue_slot0_push_from_frontiers choices phase path te store (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 QVF.frontier_facts te store (queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999) ->
 List.Forall(QVF.actual_node_equation choices phase path te store) queue_slot0_push_nodes ->
 forall identifier typ word,List.In(identifier,(typ,word)) queue_slot0_push_targets ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply(QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (queue_slot0_push_certificate w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999) Member).
Qed.
Print Assumptions queue_slot0_push_certificate.
Print Assumptions queue_slot0_push_from_frontiers.
Definition queue_slot0_pop_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63390;lo_module_0_stmt_63391;lo_module_0_stmt_63392;lo_module_0_stmt_64402;lo_module_0_stmt_63394;lo_module_0_stmt_63395;lo_module_0_stmt_63396;lo_module_0_stmt_64403;lo_module_0_stmt_63374;lo_module_0_stmt_63375;lo_module_0_stmt_63376;lo_module_0_stmt_64398;lo_module_0_stmt_63378;lo_module_0_stmt_63379;lo_module_0_stmt_63380;lo_module_0_stmt_64399;lo_module_0_stmt_63558;lo_module_0_stmt_63559;lo_module_0_stmt_63560;lo_module_0_stmt_64444].
Definition queue_slot0_pop_frontier (w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809:bits) := [::(312%num,(Fuint 2,from_nat 2 0));(341%num,(Fuint 5,w341));(344%num,(Fuint 1,w344));(353%num,(Fuint 7,w353));(356%num,(Fuint 3,w356));(479%num,(Fuint 64,w479));(506%num,(Fuint 5,w506));(509%num,(Fuint 1,w509));(518%num,(Fuint 7,w518));(521%num,(Fuint 3,w521));(644%num,(Fuint 64,w644));(671%num,(Fuint 5,w671));(674%num,(Fuint 1,w674));(683%num,(Fuint 7,w683));(686%num,(Fuint 3,w686));(809%num,(Fuint 64,w809));(2056%num,(Fuint 64,from_nat 64 3211443));(2179%num,(Fuint 3,from_nat 3 0));(2182%num,(Fuint 7,from_nat 7 64));(2191%num,(Fuint 1,from_nat 1 1));(2194%num,(Fuint 5,from_nat 5 1))].
Definition queue_slot0_pop_targets := [::(1209%num,(Fuint 7,from_nat 7 64));(1211%num,(Fuint 3,from_nat 3 0));(1201%num,(Fuint 5,from_nat 5 1));(1203%num,(Fuint 1,from_nat 1 1));(1293%num,(Fuint 64,from_nat 64 3211443))].
Lemma queue_slot0_pop_certificate (w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809:bits) :
 all(fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_slot0_pop_frontier w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809) queue_slot0_pop_nodes)) queue_slot0_pop_targets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem queue_slot0_pop_from_frontiers choices phase path te store (w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809:bits) :
 QVF.frontier_facts te store (queue_slot0_pop_frontier w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809) ->
 List.Forall(QVF.actual_node_equation choices phase path te store) queue_slot0_pop_nodes ->
 forall identifier typ word,List.In(identifier,(typ,word)) queue_slot0_pop_targets ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply(QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (queue_slot0_pop_certificate w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809) Member).
Qed.
Print Assumptions queue_slot0_pop_certificate.
Print Assumptions queue_slot0_pop_from_frontiers.
