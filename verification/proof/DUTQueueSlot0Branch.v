From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ActualFlatEdgeView DUTAddControlView DUTQueueSlot0Flow DUTQueueSlot0Push DUTQueueSlot0Carry DUTQueueSlot0Pop DUTQueueIssueWire DUTQueueSlot0PayloadFacts.
Module QueueSlot0Branch.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module P:=DUTQueueSlot0Push.QueueSlot0Push.
Module K:=DUTQueueSlot0Carry.QueueSlot0Carry.
Module O:=DUTQueueSlot0Pop.QueueSlot0Pop.
Module I:=DUTQueueIssueWire.QueueIssueWire.
Definition port0_add_values := [::(314%num,(Fuint 2,from_nat 2 0));(1332%num,(Fuint 1,from_nat 1 1));(1330%num,(Fuint 1,from_nat 1 1));(2221%num,(Fuint 1,from_nat 1 0));(2223%num,(Fuint 1,from_nat 1 1));(3342%num,(Fuint 5,from_nat 5 1));(3343%num,(Fuint 1,from_nat 1 1));(3346%num,(Fuint 7,from_nat 7 64));(3347%num,(Fuint 3,from_nat 3 0));(3388%num,(Fuint 64,from_nat 64 3211443))].
Definition port0_add_event store := forall identifier typ word,List.In(identifier,(typ,word))port0_add_values -> Store.acc identifier store=word.
Definition actual_push_frontier store := queue_slot0_push_frontier (Store.acc (836%num) store) (Store.acc (839%num) store) (Store.acc (848%num) store) (Store.acc (851%num) store) (Store.acc (974%num) store) (Store.acc (2907%num) store) (Store.acc (2909%num) store) (Store.acc (2915%num) store) (Store.acc (2917%num) store) (Store.acc (2999%num) store).
Definition actual_pop_frontier store := queue_slot0_pop_frontier (Store.acc (341%num) store) (Store.acc (344%num) store) (Store.acc (353%num) store) (Store.acc (356%num) store) (Store.acc (479%num) store) (Store.acc (506%num) store) (Store.acc (509%num) store) (Store.acc (518%num) store) (Store.acc (521%num) store) (Store.acc (644%num) store) (Store.acc (671%num) store) (Store.acc (674%num) store) (Store.acc (683%num) store) (Store.acc (686%num) store) (Store.acc (809%num) store).
Lemma actual_push_coverage store : all(fun field=>(field \in port0_add_values) || (Store.acc field.1 store==field.2.2))(actual_push_frontier store)=true.
Proof. cbn[actual_push_frontier queue_slot0_push_frontier port0_add_values all]. rewrite !eqxx. reflexivity. Qed.
Lemma actual_push_values store : port0_add_event store -> forall identifier typ word,List.In(identifier,(typ,word))(actual_push_frontier store)->Store.acc identifier store=word.
Proof.
 move=> Event identifier typ word Member.
 have Covered:=TFN.all_list_member _ _ _ _ (actual_push_coverage store) Member.
 move/orP:Covered=>[Chosen|/eqP Equal].
 - exact(Event _ _ _ (control_mem_list _ _ _ Chosen)).
 - exact Equal.
Qed.
Lemma actual_pop_other_values store : Store.acc (312%num)store=[::false;false] ->
 forall identifier typ word,List.In(identifier,(typ,word))(actual_pop_frontier store)->identifier \notin O.validif_ids -> Store.acc identifier store=word.
Proof.
 move=> Tail.
 have Check:all(fun field=>if field.1 \in O.validif_ids then true else Store.acc field.1 store==field.2.2)(actual_pop_frontier store)=true.
 {cbn[actual_pop_frontier queue_slot0_pop_frontier O.validif_ids all]. rewrite Tail !eqxx. reflexivity. }
 move=> identifier typ word Member Outside.
 have Covered:=TFN.all_list_member _ _ _ _ Check Member.
 cbn[fst snd] in Covered. have Absent: (identifier \in O.validif_ids)=false by exact(negbTE Outside).
 rewrite Absent in Covered. exact(eqP Covered).
Qed.
Lemma payload_values_from_fields store :
 Store.acc (848%num)store=from_nat 7 64 -> Store.acc (851%num)store=from_nat 3 0 ->
 Store.acc (836%num)store=from_nat 5 1 -> Store.acc (839%num)store=from_nat 1 1 ->
 Store.acc (974%num)store=from_nat 64 3211443 ->
 forall identifier typ word,List.In(identifier,(typ,word))O.slot0_payload_fields -> Store.acc identifier store=word.
Proof.
 exact (queue_slot0_payload_values store).
Qed.
Theorem port0_push_then_isu_view choices first_phase phase older first_inputs middle inputs states
 (before:V.edge_view choices first_phase older first_inputs middle)(after:V.edge_view choices phase middle inputs states) :
 port0_add_event(C.current_values(V.view_state before)) ->
 Store.acc (2%num)(C.current_values(V.view_state before))=[::false] ->
 Store.acc (312%num)(C.current_values(V.view_state after))=[::false;false] ->
 Store.acc (8336%num)(C.current_values(V.view_state after))=from_nat 7 64 /\
 Store.acc (8337%num)(C.current_values(V.view_state after))=from_nat 3 0 /\
 Store.acc (8332%num)(C.current_values(V.view_state after))=from_nat 5 1 /\
 Store.acc (8333%num)(C.current_values(V.view_state after))=from_nat 1 1 /\
 Store.acc (8378%num)(C.current_values(V.view_state after))=from_nat 64 3211443.
Proof.
 move=> Event Reset Tail.
 have Values:=actual_push_values _ Event.
 have Next_func:=P.next_func choices first_phase older first_inputs middle before (Store.acc (836%num)(C.current_values(V.view_state before))) (Store.acc (839%num)(C.current_values(V.view_state before))) (Store.acc (848%num)(C.current_values(V.view_state before))) (Store.acc (851%num)(C.current_values(V.view_state before))) (Store.acc (974%num)(C.current_values(V.view_state before))) (Store.acc (2907%num)(C.current_values(V.view_state before))) (Store.acc (2909%num)(C.current_values(V.view_state before))) (Store.acc (2915%num)(C.current_values(V.view_state before))) (Store.acc (2917%num)(C.current_values(V.view_state before))) (Store.acc (2999%num)(C.current_values(V.view_state before))) Values Reset.
 have Carry_func:=K.current_func choices first_phase phase older first_inputs middle inputs states before after.
 have Current_func:Store.acc (848%num)(C.current_values(V.view_state after))=from_nat 7 64 by rewrite Carry_func Next_func.
 have Next_fu:=P.next_fu choices first_phase older first_inputs middle before (Store.acc (836%num)(C.current_values(V.view_state before))) (Store.acc (839%num)(C.current_values(V.view_state before))) (Store.acc (848%num)(C.current_values(V.view_state before))) (Store.acc (851%num)(C.current_values(V.view_state before))) (Store.acc (974%num)(C.current_values(V.view_state before))) (Store.acc (2907%num)(C.current_values(V.view_state before))) (Store.acc (2909%num)(C.current_values(V.view_state before))) (Store.acc (2915%num)(C.current_values(V.view_state before))) (Store.acc (2917%num)(C.current_values(V.view_state before))) (Store.acc (2999%num)(C.current_values(V.view_state before))) Values Reset.
 have Carry_fu:=K.current_fu choices first_phase phase older first_inputs middle inputs states before after.
 have Current_fu:Store.acc (851%num)(C.current_values(V.view_state after))=from_nat 3 0 by rewrite Carry_fu Next_fu.
 have Next_dest:=P.next_dest choices first_phase older first_inputs middle before (Store.acc (836%num)(C.current_values(V.view_state before))) (Store.acc (839%num)(C.current_values(V.view_state before))) (Store.acc (848%num)(C.current_values(V.view_state before))) (Store.acc (851%num)(C.current_values(V.view_state before))) (Store.acc (974%num)(C.current_values(V.view_state before))) (Store.acc (2907%num)(C.current_values(V.view_state before))) (Store.acc (2909%num)(C.current_values(V.view_state before))) (Store.acc (2915%num)(C.current_values(V.view_state before))) (Store.acc (2917%num)(C.current_values(V.view_state before))) (Store.acc (2999%num)(C.current_values(V.view_state before))) Values Reset.
 have Carry_dest:=K.current_dest choices first_phase phase older first_inputs middle inputs states before after.
 have Current_dest:Store.acc (836%num)(C.current_values(V.view_state after))=from_nat 5 1 by rewrite Carry_dest Next_dest.
 have Next_wen:=P.next_wen choices first_phase older first_inputs middle before (Store.acc (836%num)(C.current_values(V.view_state before))) (Store.acc (839%num)(C.current_values(V.view_state before))) (Store.acc (848%num)(C.current_values(V.view_state before))) (Store.acc (851%num)(C.current_values(V.view_state before))) (Store.acc (974%num)(C.current_values(V.view_state before))) (Store.acc (2907%num)(C.current_values(V.view_state before))) (Store.acc (2909%num)(C.current_values(V.view_state before))) (Store.acc (2915%num)(C.current_values(V.view_state before))) (Store.acc (2917%num)(C.current_values(V.view_state before))) (Store.acc (2999%num)(C.current_values(V.view_state before))) Values Reset.
 have Carry_wen:=K.current_wen choices first_phase phase older first_inputs middle inputs states before after.
 have Current_wen:Store.acc (839%num)(C.current_values(V.view_state after))=from_nat 1 1 by rewrite Carry_wen Next_wen.
 have Next_instr:=P.next_instr choices first_phase older first_inputs middle before (Store.acc (836%num)(C.current_values(V.view_state before))) (Store.acc (839%num)(C.current_values(V.view_state before))) (Store.acc (848%num)(C.current_values(V.view_state before))) (Store.acc (851%num)(C.current_values(V.view_state before))) (Store.acc (974%num)(C.current_values(V.view_state before))) (Store.acc (2907%num)(C.current_values(V.view_state before))) (Store.acc (2909%num)(C.current_values(V.view_state before))) (Store.acc (2915%num)(C.current_values(V.view_state before))) (Store.acc (2917%num)(C.current_values(V.view_state before))) (Store.acc (2999%num)(C.current_values(V.view_state before))) Values Reset.
 have Carry_instr:=K.current_instr choices first_phase phase older first_inputs middle inputs states before after.
 have Current_instr:Store.acc (974%num)(C.current_values(V.view_state after))=from_nat 64 3211443 by rewrite Carry_instr Next_instr.
 have Slots:=payload_values_from_fields _ Current_func Current_fu Current_dest Current_wen Current_instr.
 have Special:=O.validif_values_in_view choices phase middle inputs states after Tail Slots.
 have Pop:=O.queue_slot0_pop_in_view choices phase middle inputs states after (Store.acc (341%num)(C.current_values(V.view_state after))) (Store.acc (344%num)(C.current_values(V.view_state after))) (Store.acc (353%num)(C.current_values(V.view_state after))) (Store.acc (356%num)(C.current_values(V.view_state after))) (Store.acc (479%num)(C.current_values(V.view_state after))) (Store.acc (506%num)(C.current_values(V.view_state after))) (Store.acc (509%num)(C.current_values(V.view_state after))) (Store.acc (518%num)(C.current_values(V.view_state after))) (Store.acc (521%num)(C.current_values(V.view_state after))) (Store.acc (644%num)(C.current_values(V.view_state after))) (Store.acc (671%num)(C.current_values(V.view_state after))) (Store.acc (674%num)(C.current_values(V.view_state after))) (Store.acc (683%num)(C.current_values(V.view_state after))) (Store.acc (686%num)(C.current_values(V.view_state after))) (Store.acc (809%num)(C.current_values(V.view_state after))) Special (actual_pop_other_values _ Tail).
 have Member_func:List.In((1209%num),(Fuint 7,from_nat 7 64))queue_slot0_pop_targets.
 {cbn[queue_slot0_pop_targets List.In];tauto. }
 have Selected_func:=proj2(Pop (1209%num)(Fuint 7)(from_nat 7 64) Member_func).
 have Member_fu:List.In((1211%num),(Fuint 3,from_nat 3 0))queue_slot0_pop_targets.
 {cbn[queue_slot0_pop_targets List.In];tauto. }
 have Selected_fu:=proj2(Pop (1211%num)(Fuint 3)(from_nat 3 0) Member_fu).
 have Member_dest:List.In((1201%num),(Fuint 5,from_nat 5 1))queue_slot0_pop_targets.
 {cbn[queue_slot0_pop_targets List.In];tauto. }
 have Selected_dest:=proj2(Pop (1201%num)(Fuint 5)(from_nat 5 1) Member_dest).
 have Member_wen:List.In((1203%num),(Fuint 1,from_nat 1 1))queue_slot0_pop_targets.
 {cbn[queue_slot0_pop_targets List.In];tauto. }
 have Selected_wen:=proj2(Pop (1203%num)(Fuint 1)(from_nat 1 1) Member_wen).
 have Member_instr:List.In((1293%num),(Fuint 64,from_nat 64 3211443))queue_slot0_pop_targets.
 {cbn[queue_slot0_pop_targets List.In];tauto. }
 have Selected_instr:=proj2(Pop (1293%num)(Fuint 64)(from_nat 64 3211443) Member_instr).
 repeat split.
- exact(I.isu_func_from_queue after Selected_func).
- exact(I.isu_fu_from_queue after Selected_fu).
- exact(I.isu_dest_from_queue after Selected_dest).
- exact(I.isu_wen_from_queue after Selected_wen).
- exact(I.isu_instr_from_queue after Selected_instr).
Qed.
Print Assumptions port0_push_then_isu_view.
End QueueSlot0Branch.
