From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport SettlementActionTransport KnownStoreWidths CSRReplayStaticMemoryAction.
Module CSRReplayStaticAction.
Local Opaque NutCoreModel.lo_module_0_stmts.
Definition checked_action (st : fstmt VarOrder.T) types : option (TE.env * seq VarOrder.T) :=
 match st with
 | Snode sink body => if LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types then
   Some (TE.add sink (LoFirrtl.type_of_fexpr body types) types,[::sink]) else None
 | Sfcnct sink body => match TE.find sink types with
   | Some _ => if LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types then Some (types,[::sink]) else None
   | None => None end
 | Sinvalid sink => match TE.find sink types with
   | Some typ => if LoCircuit.LoCircuit.explicit typ then Some (types,[::sink]) else None
   | None => None end
 | Smem mem => if CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types mem types then
   Some (types,LoCircuit.LoCircuit.read_ids mem) else None
 | _ => None end.
Definition memories_typed memories := forall mem,
 List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 forall address, size (LoCircuit.LoCircuit.get_memory (mid mem) memories address) = sizeof_fgtyp (data_type mem).
Theorem checked_action_success choices phase path modules memories reads child st types known store children next_types produced :
 List.In st NutCoreModel.lo_module_0_stmts ->
 checked_action st types = Some (next_types,produced) ->
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 LoCircuit.LoCircuit.action_ready st known = true ->
 KnownStoreWidths.KnownStoreWidths.typed_known types known store -> memories_typed memories ->
 exists next_store,
 LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child st store types children =
 Some (next_store,next_types,produced,children) /\
 KnownStoreWidths.KnownStoreWidths.typed_known next_types (produced ++ known) next_store.
Proof.
 move=>Member Check Well Ready Typed Memories.
 destruct st as [|id typ|reg|mem|inst|sink body|sink body|sink|condition a b|clock condition code];
  cbn [checked_action] in Check; try discriminate.
 - case Checked:(CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.checked_reader_types mem types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have Memory : List.In (@Smem VarOrder.T mem) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
   { rewrite <- NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.all_actual_memories.
     apply List.filter_In. split; first exact Member. reflexivity. }
   exact (CSRReplayStaticMemoryAction.CSRReplayStaticMemoryAction.actual_memory_action_success
    choices phase path modules memories reads child mem types known store children Memory Checked Ready Typed (Memories mem Memory)).
 - case Explicit:(LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have [next Step] := SettlementActionTransport.SettlementActionTransport.node_total
    choices phase path modules memories reads child sink body types store children Well Explicit.
   exists next. split; first exact Step.
   exact (KnownStoreWidths.KnownStoreWidths.node_preserves choices phase path modules memories reads child
    sink body types known store children next (TE.add sink (LoFirrtl.type_of_fexpr body types) types) [::sink] children Typed Step).
 - case Found:(TE.find sink types)=>[typ|] in Check; last discriminate.
   case Explicit:(LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have [word Value] := SettlementActionTransport.SettlementActionTransport.expression_total choices phase path
    (LoFormalExpr.LoFormalExpr.ConnectionBody sink) body types store Well Explicit.
   have Step : LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child
    (@Sfcnct VarOrder.T sink body) store types children =
    Some (Store.upd sink (LoCircuit.LoCircuit.fit typ word) store,types,[::sink],children).
   { cbn [LoFormalCircuit.LoFormalCircuit.settle_action]. rewrite Found Value. reflexivity. }
   eexists. split; first exact Step.
   eapply KnownStoreWidths.KnownStoreWidths.connection_preserves; [exact Typed|exact Step].
 - case Found:(TE.find sink types)=>[typ|] in Check; last discriminate.
   case Explicit:(LoCircuit.LoCircuit.explicit typ) in Check; last discriminate.
   injection Check as Types Produced. subst next_types produced.
   have Value := LoFormalExpr.LoFormalExpr.well_formed_choose_value choices phase path
    (LoFormalExpr.LoFormalExpr.SinkSite sink) typ Well Explicit.
   have Step : LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child
    (@Sinvalid VarOrder.T sink) store types children =
    Some (Store.upd sink (choices phase path (LoFormalExpr.LoFormalExpr.SinkSite sink) typ) store,types,[::sink],children).
   { cbn [LoFormalCircuit.LoFormalCircuit.settle_action]. rewrite Found Value. reflexivity. }
   eexists. split; first exact Step.
   eapply KnownStoreWidths.KnownStoreWidths.invalid_preserves; [exact Typed|exact Step].
Qed.
Print Assumptions checked_action_success.
End CSRReplayStaticAction.
