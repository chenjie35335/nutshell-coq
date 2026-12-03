From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_operand_slot0_push_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_62062;lo_module_0_stmt_62063;lo_module_0_stmt_62064;lo_module_0_stmt_62057;lo_module_0_stmt_62058;lo_module_0_stmt_62059;lo_module_0_stmt_62061;lo_module_0_stmt_62617;lo_module_0_stmt_62618;lo_module_0_stmt_62814;lo_module_0_stmt_62060;lo_module_0_stmt_62065;lo_module_0_stmt_62066;lo_module_0_stmt_62106;lo_module_0_stmt_62317;lo_module_0_stmt_62318;lo_module_0_stmt_62553;lo_module_0_stmt_62815;lo_module_0_stmt_63050;lo_module_0_stmt_63272;lo_module_0_stmt_62819;lo_module_0_stmt_62107;lo_module_0_stmt_62322;lo_module_0_stmt_62323;lo_module_0_stmt_62557;lo_module_0_stmt_62820;lo_module_0_stmt_63054;lo_module_0_stmt_63276;lo_module_0_stmt_62834;lo_module_0_stmt_62110;lo_module_0_stmt_62337;lo_module_0_stmt_62338;lo_module_0_stmt_62569;lo_module_0_stmt_62835;lo_module_0_stmt_63066;lo_module_0_stmt_63288;lo_module_0_stmt_62839;lo_module_0_stmt_62111;lo_module_0_stmt_62342;lo_module_0_stmt_62343;lo_module_0_stmt_62573;lo_module_0_stmt_62840;lo_module_0_stmt_63070;lo_module_0_stmt_63292;lo_module_0_stmt_63989;lo_module_0_stmt_64209;lo_module_0_stmt_63990;lo_module_0_stmt_64210;lo_module_0_stmt_63993;lo_module_0_stmt_64213;lo_module_0_stmt_63994;lo_module_0_stmt_64214].
Definition queue_operand_slot0_push_frontier (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) := [::(314%num,(Fuint 2,from_nat 2 0));(842%num,(Fuint 5,w842));(845%num,(Fuint 5,w845));(854%num,(Fuint 1,w854));(857%num,(Fuint 1,w857));(1330%num,(Fuint 1,from_nat 1 1));(1332%num,(Fuint 1,from_nat 1 1));(2221%num,(Fuint 1,from_nat 1 0));(2223%num,(Fuint 1,from_nat 1 1));(2911%num,(Fuint 5,w2911));(2913%num,(Fuint 5,w2913));(2919%num,(Fuint 1,w2919));(2921%num,(Fuint 1,w2921));(3344%num,(Fuint 5,from_nat 5 3));(3345%num,(Fuint 5,from_nat 5 2));(3348%num,(Fuint 1,from_nat 1 0));(3349%num,(Fuint 1,from_nat 1 0))].
Definition queue_operand_slot0_push_targets := [::(855%num,(Fuint 1,from_nat 1 0));(852%num,(Fuint 1,from_nat 1 0));(843%num,(Fuint 5,from_nat 5 2));(840%num,(Fuint 5,from_nat 5 3));(856%num,(Fuint 1,from_nat 1 0));(853%num,(Fuint 1,from_nat 1 0));(844%num,(Fuint 5,from_nat 5 0));(841%num,(Fuint 5,from_nat 5 0))].
Lemma queue_operand_slot0_push_certificate (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 all(fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) queue_operand_slot0_push_nodes)) queue_operand_slot0_push_targets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem queue_operand_slot0_push_from_frontiers choices phase path te store (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 QVF.frontier_facts te store (queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921) ->
 List.Forall(QVF.actual_node_equation choices phase path te store) queue_operand_slot0_push_nodes ->
 forall identifier typ word,List.In(identifier,(typ,word)) queue_operand_slot0_push_targets ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply(QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (queue_operand_slot0_push_certificate w842 w845 w854 w857 w2911 w2913 w2919 w2921) Member).
Qed.
Print Assumptions queue_operand_slot0_push_certificate.
Print Assumptions queue_operand_slot0_push_from_frontiers.
