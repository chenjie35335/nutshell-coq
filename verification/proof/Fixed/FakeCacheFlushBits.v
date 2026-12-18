From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 FakeCacheTypes FakeCacheFlushRegister.
Module FakeCacheFlushBits.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem prefix choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old b, C.state_at [::] previous = Some old /\
 Store.acc 3432%num (C.next_registers old) = [::b].
Proof.
 move=> Init previous Trace. case: xs /lastP Trace => [|xs sample] Trace.
 - have [old [Root [_ Zero]]] := FakeCacheFlushRegister.FakeCacheFlushRegister.initialized choices init start Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists old,false. exact (conj Root Zero).
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample previous Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have Typ := FakeCacheTypes.FakeCacheTypes.typed
    (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 3431%num (Fuint 1)
    ltac:(unfold FakeCacheTypes.FakeCacheTypes.targets; cbn [List.In]; tauto).
   have Next := FakeCacheFlushRegister.FakeCacheFlushRegister.next_value view Typ.
   exists (view_state view). case Reset:(is_zero (Store.acc 59%num (lane_store view))) in Next.
   + have [b Word] := ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 3431%num (lane_store view)).
     exists b. split; first exact (view_root view). by rewrite Next Word.
   + exists false. exact (conj (view_root view) Next).
Qed.
Theorem current choices init start xs
 phase previous sample states (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists b, Store.acc 3432%num (lane_store view) = [::b].
Proof.
 move=> Init Trace. have [old [b [Root Word]]] := prefix choices init start xs Init previous Trace.
 exists b. by rewrite (FakeCacheFlushRegister.FakeCacheFlushRegister.current_carry view old Root) Word.
Qed.
Print Assumptions prefix.
Print Assumptions current.
End FakeCacheFlushBits.
