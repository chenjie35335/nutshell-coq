From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition queue_operand_slot0_pop_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63402;lo_module_0_stmt_63403;lo_module_0_stmt_63404;lo_module_0_stmt_64405;lo_module_0_stmt_63398;lo_module_0_stmt_63399;lo_module_0_stmt_63400;lo_module_0_stmt_64404;lo_module_0_stmt_63386;lo_module_0_stmt_63387;lo_module_0_stmt_63388;lo_module_0_stmt_64401;lo_module_0_stmt_63382;lo_module_0_stmt_63383;lo_module_0_stmt_63384;lo_module_0_stmt_64400].
Definition queue_operand_slot0_pop_frontier (w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692:bits) := [::(312%num,(Fuint 2,from_nat 2 0));(347%num,(Fuint 5,w347));(350%num,(Fuint 5,w350));(359%num,(Fuint 1,w359));(362%num,(Fuint 1,w362));(512%num,(Fuint 5,w512));(515%num,(Fuint 5,w515));(524%num,(Fuint 1,w524));(527%num,(Fuint 1,w527));(677%num,(Fuint 5,w677));(680%num,(Fuint 5,w680));(689%num,(Fuint 1,w689));(692%num,(Fuint 1,w692));(2173%num,(Fuint 1,from_nat 1 0));(2176%num,(Fuint 1,from_nat 1 0));(2185%num,(Fuint 5,from_nat 5 2));(2188%num,(Fuint 5,from_nat 5 3))].
Definition queue_operand_slot0_pop_targets := [::(1215%num,(Fuint 1,from_nat 1 0));(1213%num,(Fuint 1,from_nat 1 0));(1207%num,(Fuint 5,from_nat 5 2));(1205%num,(Fuint 5,from_nat 5 3))].
Lemma queue_operand_slot0_pop_certificate (w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692:bits) :
 all(fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_operand_slot0_pop_frontier w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692) queue_operand_slot0_pop_nodes)) queue_operand_slot0_pop_targets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem queue_operand_slot0_pop_from_frontiers choices phase path te store (w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692:bits) :
 QVF.frontier_facts te store (queue_operand_slot0_pop_frontier w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692) ->
 List.Forall(QVF.actual_node_equation choices phase path te store) queue_operand_slot0_pop_nodes ->
 forall identifier typ word,List.In(identifier,(typ,word)) queue_operand_slot0_pop_targets ->
 TE.vtyp identifier te=typ /\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply(QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (queue_operand_slot0_pop_certificate w347 w350 w359 w362 w512 w515 w524 w527 w677 w680 w689 w692) Member).
Qed.
Print Assumptions queue_operand_slot0_pop_certificate.
Print Assumptions queue_operand_slot0_pop_from_frontiers.
