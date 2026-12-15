From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths TypeFlowCertificates CSRReplayMemoryControlTypes CSRReplayMemoryEdgeTypes CSRReplayMemoryEdgeReadiness.
Module CSRReplayMemoryEdgeWidths.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma one_bit_width types known store (id : VarOrder.T) :
 CSRReplayMemoryEdgeTypes.CSRReplayMemoryEdgeTypes.one_bit id = true ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store -> (id \in known) = true -> size (Store.acc id store) = 1.
Proof.
 intros Check Initial Typed Known.
 unfold CSRReplayMemoryEdgeTypes.CSRReplayMemoryEdgeTypes.one_bit in Check. move/eqP:Check=>Width.
 unfold TE.vtyp in Width.
 case Found:(TE.find id CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types)=>[typ|] in Width; last discriminate.
 have Value:=Initial id typ Found.
 have Actual:=Typed id (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known).
 rewrite Value in Actual. exact (eq_trans Actual Width).
Qed.
Theorem writer_widths mem port types known store :
 List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> List.In port (writer mem) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.writer_fields port) known = true ->
 size (Store.acc (en0 port) store) = 1 /\ size (Store.acc (mask port) store) = 1 /\ size (Store.acc (addr0 port) store) = 1.
Proof.
 intros Member Port Initial Typed Known.
 have Shape:=CSRReplayMemoryEdgeTypes.CSRReplayMemoryEdgeTypes.actual_memory_edge_shape mem Member.
 move/andP:Shape=>[/andP[_ Writers] _].
 have Fields:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Writers Port.
 unfold LoCircuit.LoCircuit.all_known, CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.writer_fields in Known.
 split.
 - exact (one_bit_width types known store (en0 port)
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields (or_intror (or_introl Logic.eq_refl))) Initial Typed
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Known (or_intror (or_intror (or_introl Logic.eq_refl))))).
 - split.
   + exact (one_bit_width types known store (mask port)
      (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields (or_intror (or_intror (or_introl Logic.eq_refl)))) Initial Typed
      (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Known (or_intror (or_intror (or_intror (or_intror (or_introl Logic.eq_refl))))))).
   + exact (one_bit_width types known store (addr0 port)
      (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields (or_introl Logic.eq_refl)) Initial Typed
      (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Known (or_introl Logic.eq_refl))).
Qed.
Theorem reader_widths mem port types known store :
 List.In (@Smem VarOrder.T mem) NutCoreModel.lo_module_0_stmts -> List.In port (reader mem) ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 LoCircuit.LoCircuit.all_known (CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.reader_fields port) known = true ->
 size (Store.acc (en port) store) = 1 /\ size (Store.acc (addr port) store) = 1.
Proof.
 intros Member Port Initial Typed Known.
 have Shape:=CSRReplayMemoryEdgeTypes.CSRReplayMemoryEdgeTypes.actual_memory_edge_shape mem Member.
 move/andP:Shape=>[_ Readers].
 have Fields:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Readers Port.
 unfold LoCircuit.LoCircuit.all_known, CSRReplayMemoryEdgeReadiness.CSRReplayMemoryEdgeReadiness.reader_fields in Known.
 split.
 - exact (one_bit_width types known store (en port)
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields (or_intror (or_introl Logic.eq_refl))) Initial Typed
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Known (or_intror (or_introl Logic.eq_refl)))).
 - exact (one_bit_width types known store (addr port)
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Fields (or_introl Logic.eq_refl)) Initial Typed
    (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Known (or_introl Logic.eq_refl))).
Qed.
Print Assumptions writer_widths.
Print Assumptions reader_widths.
End CSRReplayMemoryEdgeWidths.
