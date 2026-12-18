From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheTypes CSRPortIFUCacheStateRegister.
Module CSRPortIFUCacheStateBits.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma fit_three word : exists a b c, C.fit (Fuint 3) word = [::a;b;c].
Proof.
 destruct word as [|a tail]; first (exists false,false,false; reflexivity).
 destruct tail as [|b tail]; first (exists a,false,false; reflexivity).
 destruct tail as [|c rest]; [exists a,b,false|exists a,b,c];
 unfold C.fit,zext; simpl; rewrite ?take0; reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem prefix choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old a b c, C.state_at [::] previous = Some old /\
 Store.acc 5591%num (C.next_registers old) = [::a;b;c].
Proof.
 move=> Init previous Trace. case: xs /lastP Trace => [|xs sample] Trace.
 - have [old [Root [_ Zero]]] := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.initialized choices init start Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists old,false,false,false. exact (conj Root Zero).
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample previous Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have Typ := CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.typed
    (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 5590%num (Fuint 3)
    ltac:(unfold CSRPortIFUCacheTypes.CSRPortIFUCacheTypes.targets; cbn [List.In]; tauto).
   have Next := CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.next_value view Typ.
   exists (view_state view). case Reset:(is_zero (Store.acc 157%num (lane_store view))) in Next.
   + have [a [b [c Word]]] := fit_three (Store.acc 5590%num (lane_store view)).
     exists a,b,c. split; first exact (view_root view). by rewrite Next Word.
   + exists false,false,false. exact (conj (view_root view) Next).
Qed.
Theorem current choices init start xs
 phase previous sample states (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists a b c, Store.acc 5591%num (lane_store view) = [::a;b;c].
Proof.
 move=> Init Trace. have [old [a [b [c [Root Word]]]]] := prefix choices init start xs Init previous Trace.
 exists a,b,c. by rewrite (CSRPortIFUCacheStateRegister.CSRPortIFUCacheStateRegister.current_carry view old Root) Word.
Qed.
Print Assumptions prefix.
Print Assumptions current.
End CSRPortIFUCacheStateBits.
