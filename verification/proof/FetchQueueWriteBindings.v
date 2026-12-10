From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ActualRegisterLane QueuePacketMux.
From NutProof Require FetchQueueWriteSemantics.
Module FetchQueueWriteBindings.
Definition lanes : seq FetchQueueWriteSemantics.FetchQueueWriteSemantics.lane := [::FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47731%num 64 0 46396%num 48301%num 48259%num 47729%num 47969%num 47730%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47728%num 39 0 46394%num 48300%num 48255%num 47726%num 47968%num 47727%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47614%num 64 1 46396%num 48301%num 48258%num 47612%num 47930%num 47613%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47611%num 39 1 46394%num 48300%num 48254%num 47609%num 47929%num 47610%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47497%num 64 2 46396%num 48301%num 48257%num 47495%num 47891%num 47496%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47494%num 39 2 46394%num 48300%num 48253%num 47492%num 47890%num 47493%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47380%num 64 3 46396%num 48301%num 48256%num 47378%num 47852%num 47379%num;FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 47377%num 39 3 46394%num 48300%num 48252%num 47375%num 47851%num 47376%num].
Definition positions := [::[::13777;13778;13976;14305;14461];[::13782;13783;13980;14306;14462];[::13777;13779;13977;14344;14500];[::13782;13784;13981;14345;14501];[::13777;13780;13978;14383;14539];[::13782;13785;13982;14384;14540];[::13777;13781;13979;14422;14578];[::13782;13786;13983;14423;14579]].
Definition source_at (position:nat) := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Definition source_position_valid (position:nat) :=
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree.
Lemma actual_rows : map FetchQueueWriteSemantics.FetchQueueWriteSemantics.nodes lanes = map (map source_at) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (all source_position_valid) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma rows_in_model : List.Forall (fun row => List.Forall (fun st => List.In st lo_module_0_stmts) row) (map FetchQueueWriteSemantics.FetchQueueWriteSemantics.nodes lanes).
Proof.
 rewrite actual_rows. apply List.Forall_forall. move=> row Member.
 apply List.in_map_iff in Member as [ps [Equal Member]]. subst row.
 have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 apply List.Forall_forall. move=> st Statement.
 apply List.in_map_iff in Statement as [position [Equal Position]]. subst st.
 have Good:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Valid Position.
 move/andP:Good=>[Bound Has]. rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma node_pending lane sink body : List.In lane lanes -> List.In (@Snode VarOrder.T sink body) (FetchQueueWriteSemantics.FetchQueueWriteSemantics.nodes lane) ->
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intros Field Node. apply OriginalALUAssertion.snode_is_pending.
 have Row : List.In (FetchQueueWriteSemantics.FetchQueueWriteSemantics.nodes lane) (map FetchQueueWriteSemantics.FetchQueueWriteSemantics.nodes lanes) by exact (List.in_map _ _ _ Field).
 exact ((proj1 (List.Forall_forall _ _) ((proj1 (List.Forall_forall _ _) rows_in_model) _ Row)) _ Node).
Qed.
Print Assumptions actual_rows.

Print Assumptions node_pending.
End FetchQueueWriteBindings.
