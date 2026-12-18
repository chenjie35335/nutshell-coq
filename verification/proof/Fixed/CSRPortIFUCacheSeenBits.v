From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CSRPortIFUCacheMarks.
From NutProof Require Import ParameterizedRFTransitionCone.
Module CSRPortIFUCacheSeenBits.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Import CSRPortIFUCacheMarks.CSRPortIFUCacheMarks ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem saved {choices phase previous sample states}
 (v:edge_view choices phase previous sample states) :
 TE.vtyp 5584%num (view_types v) = Fuint 1 ->
 Store.acc 5585%num (C.next_registers (view_state v)) =
 if is_zero (Store.acc 157%num (lane_store v))
 then C.fit (Fuint 1) (Store.acc 5584%num (lane_store v)) else zeros 1.
Proof.
 move=> Typ. have N:=next v Second.
 unfold body in N. cbn [reg width mux] in N.
 rewrite value_mux value_literal !value_ref in N.
 cbn [LoFirrtl.type_of_fexpr] in N. rewrite Typ in N.
 rewrite N. case:(is_zero (Store.acc 157%num (lane_store v)));cbn [negb Nat.max subn subn_rec Nat.sub];try rewrite !zext0;reflexivity.
Qed.
Theorem prefix choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists old b, C.state_at [::] previous = Some old /\
 Store.acc 5585%num (C.next_registers old) = [::b].
Proof.
 move=> Init previous Trace. case: xs /lastP Trace => [|xs sample] Trace.
 - have [old [Root Zero]] := initial choices init start Second Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists old,false. exact (conj Root Zero).
 - have [before [Earlier Eval]] := ProtocolRun.split_last choices start xs sample previous Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have Next:=next view Second.
   have [b Word] := ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (C.value (body Second) (lane_store view) (view_types view)).
   exists (view_state view),b. split;first exact (view_root view).
   exact (Logic.eq_trans Next Word).
Qed.
Theorem current choices init start xs
 phase previous sample states (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists b, Store.acc 5585%num (lane_store view) = [::b].
Proof.
 move=> Init Trace. have [old [b [Root Word]]] := prefix choices init start xs Init previous Trace.
 exists b. exact (Logic.eq_trans (carry view Second old Root) Word).
Qed.
Print Assumptions prefix.
Print Assumptions current.
End CSRPortIFUCacheSeenBits.
