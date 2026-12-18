From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 LSUResponseStateTypes LSUResponseRegister.
Module LSUResponseStateBits.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma fit_pair word : exists a b, C.fit (Fuint 2) word = [::a;b].
Proof.
 destruct word as [|a tail]; first (exists false,false; reflexivity).
 destruct tail as [|b rest]; [exists a,false|exists a,b];
 unfold C.fit,zext; simpl; rewrite ?take0; reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem prefix choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old a b, C.state_at [::] previous = Some old /\
 Store.acc 80458%num (C.next_registers old) = [::a;b].
Proof.
 move=> Init previous Trace. case: xs /lastP Trace => [|xs sample] Trace.
 - have [old [Root [_ Zero]]] := LSUResponseRegister.LSUResponseRegister.initialized choices init start Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists old,false,false. exact (conj Root Zero).
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample previous Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have Typ := LSUResponseStateTypes.LSUResponseStateTypes.typed
    (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 80457%num (Fuint 2)
    ltac:(unfold LSUResponseStateTypes.LSUResponseStateTypes.targets; cbn [List.In]; tauto).
   have Next := LSUResponseRegister.LSUResponseRegister.next_value view Typ.
   exists (view_state view). case Reset:(is_zero (Store.acc 80175%num (lane_store view))) in Next.
   + have [a [b Word]] := fit_pair (Store.acc 80457%num (lane_store view)).
     exists a,b. split; first exact (view_root view). by rewrite Next Word.
   + exists false,false. exact (conj (view_root view) Next).
Qed.
Theorem current choices init start xs
 phase previous sample states (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists a b, Store.acc 80458%num (lane_store view) = [::a;b].
Proof.
 move=> Init Trace. have [old [a [b [Root Word]]]] := prefix choices init start xs Init previous Trace.
 exists a,b. by rewrite (LSUResponseRegister.LSUResponseRegister.current_carry view old Root) Word.
Qed.
Print Assumptions prefix.
Print Assumptions current.
End LSUResponseStateBits.
