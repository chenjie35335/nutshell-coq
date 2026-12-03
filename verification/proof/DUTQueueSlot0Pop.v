From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ActualFlatEdgeView DUTAddControlView DUTQueueSlot0Types DUTQueueSlot0Flow DUTQueueSlot0View QueueSlot0ValidIf.
Module QueueSlot0Pop.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition validif_fields := [::(2182%num,(Fuint 7,from_nat 7 64));(2179%num,(Fuint 3,from_nat 3 0));(2194%num,(Fuint 5,from_nat 5 1));(2191%num,(Fuint 1,from_nat 1 1));(2056%num,(Fuint 64,from_nat 64 3211443))].
Definition validif_ids : seq VarOrder.T := [::2182%num;2179%num;2194%num;2191%num;2056%num].
Definition slot0_payload_fields := [::(848%num,(Fuint 7,from_nat 7 64));(851%num,(Fuint 3,from_nat 3 0));(836%num,(Fuint 5,from_nat 5 1));(839%num,(Fuint 1,from_nat 1 1));(974%num,(Fuint 64,from_nat 64 3211443))].
Lemma validif_values_in_view choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) :
 Store.acc (312%num)(V.C.current_values(V.view_state view))=[::false;false] ->
 (forall identifier typ word,List.In(identifier,(typ,word))slot0_payload_fields -> Store.acc identifier(V.C.current_values(V.view_state view))=word) ->
 QVF.frontier_facts (V.view_types view)(V.C.current_values(V.view_state view))validif_fields.
Proof.
 move=> Tail Slots.
 constructor.
 - have Member : List.In(@Snode VarOrder.T (2182%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T (848%num))))queue_validif_nodes.
   {cbn[queue_validif_nodes List.In];tauto. }
   have Typed : List.In(848%num,Fuint 7)queue_slot0_type_frontier.
   {cbn[queue_slot0_type_frontier List.In];tauto. }
   have [FieldType Value]:=queue_slot0_validif_in_view view (2182%num) (848%num) 7 Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc (848%num)(V.C.current_values(V.view_state view))=from_nat 7 64.
   {apply(Slots (848%num)(Fuint 7)(from_nat 7 64)). cbn[slot0_payload_fields List.In];tauto. }
   rewrite Payload in Value. exact Value.
 constructor.
 - have Member : List.In(@Snode VarOrder.T (2179%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T (851%num))))queue_validif_nodes.
   {cbn[queue_validif_nodes List.In];tauto. }
   have Typed : List.In(851%num,Fuint 3)queue_slot0_type_frontier.
   {cbn[queue_slot0_type_frontier List.In];tauto. }
   have [FieldType Value]:=queue_slot0_validif_in_view view (2179%num) (851%num) 3 Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc (851%num)(V.C.current_values(V.view_state view))=from_nat 3 0.
   {apply(Slots (851%num)(Fuint 3)(from_nat 3 0)). cbn[slot0_payload_fields List.In];tauto. }
   rewrite Payload in Value. exact Value.
 constructor.
 - have Member : List.In(@Snode VarOrder.T (2194%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T (836%num))))queue_validif_nodes.
   {cbn[queue_validif_nodes List.In];tauto. }
   have Typed : List.In(836%num,Fuint 5)queue_slot0_type_frontier.
   {cbn[queue_slot0_type_frontier List.In];tauto. }
   have [FieldType Value]:=queue_slot0_validif_in_view view (2194%num) (836%num) 5 Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc (836%num)(V.C.current_values(V.view_state view))=from_nat 5 1.
   {apply(Slots (836%num)(Fuint 5)(from_nat 5 1)). cbn[slot0_payload_fields List.In];tauto. }
   rewrite Payload in Value. exact Value.
 constructor.
 - have Member : List.In(@Snode VarOrder.T (2191%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T (839%num))))queue_validif_nodes.
   {cbn[queue_validif_nodes List.In];tauto. }
   have Typed : List.In(839%num,Fuint 1)queue_slot0_type_frontier.
   {cbn[queue_slot0_type_frontier List.In];tauto. }
   have [FieldType Value]:=queue_slot0_validif_in_view view (2191%num) (839%num) 1 Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc (839%num)(V.C.current_values(V.view_state view))=from_nat 1 1.
   {apply(Slots (839%num)(Fuint 1)(from_nat 1 1)). cbn[slot0_payload_fields List.In];tauto. }
   rewrite Payload in Value. exact Value.
 constructor.
 - have Member : List.In(@Snode VarOrder.T (2056%num)(@Evalidif VarOrder.T (QueueSlot0ValidIf.QueueSlot0ValidIf.index_zero (312%num))(@Eref VarOrder.T (974%num))))queue_validif_nodes.
   {cbn[queue_validif_nodes List.In];tauto. }
   have Typed : List.In(974%num,Fuint 64)queue_slot0_type_frontier.
   {cbn[queue_slot0_type_frontier List.In];tauto. }
   have [FieldType Value]:=queue_slot0_validif_in_view view (2056%num) (974%num) 64 Member Typed Tail.
   split;first exact FieldType.
   have Payload : Store.acc (974%num)(V.C.current_values(V.view_state view))=from_nat 64 3211443.
   {apply(Slots (974%num)(Fuint 64)(from_nat 64 3211443)). cbn[slot0_payload_fields List.In];tauto. }
   rewrite Payload in Value. exact Value.
 constructor.
Qed.
Lemma pop_frontier_coverage (w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809:bits) :
 all(fun field=>if field.1 \in validif_ids then field \in validif_fields else (field.1,field.2.1) \in queue_slot0_type_frontier)(queue_slot0_pop_frontier w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809)=true.
Proof. reflexivity. Qed.
Theorem queue_slot0_pop_in_view choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809:bits) :
 QVF.frontier_facts (V.view_types view)(V.C.current_values(V.view_state view))validif_fields ->
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_pop_frontier w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809)-> identifier \notin validif_ids -> Store.acc identifier(V.C.current_values(V.view_state view))=word) ->
 forall identifier typ word,List.In(identifier,(typ,word))queue_slot0_pop_targets ->
 TE.vtyp identifier(V.view_types view)=typ /\ Store.acc identifier(V.C.current_values(V.view_state view))=word.
Proof.
 move=> Special Values. apply(queue_slot0_pop_from_frontiers choices phase [::](V.view_types view)(V.C.current_values(V.view_state view)) w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809).
 - apply List.Forall_forall. move=> [identifier [typ word]] Member.
   have Covered:=TFN.all_list_member _ _ _ _ (pop_frontier_coverage w341 w344 w353 w356 w479 w506 w509 w518 w521 w644 w671 w674 w683 w686 w809) Member.
   cbn[fst snd] in Covered. case Flag:(identifier \in validif_ids) in Covered.
   + exact(proj1(List.Forall_forall _ _) Special (identifier,(typ,word))(control_mem_list _ _ _ Covered)).
   + split.
     * exact(queue_slot0_view_type view _ _ (control_mem_list _ _ _ Covered)).
     * apply(Values _ _ _ Member). by rewrite Flag.
 - exact(queue_pop_nodes_in_view choices phase previous inputs states view).
Qed.
Print Assumptions validif_values_in_view.
Print Assumptions queue_slot0_pop_in_view.
End QueueSlot0Pop.
