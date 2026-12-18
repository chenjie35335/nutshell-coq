From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseFields LSUResponseStateTypes LSUResponseSilent.
Module LSUWaitStable.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module K := LSUResponseStateCone.LSUResponseStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma keep_two finish enable valid reqready reqvalid pf partial :
 C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready true reqvalid pf partial false true)) = [::false;true] -> valid = false.
Proof. destruct valid,partial; vm_compute; intros E; try discriminate; reflexivity. Qed.
Lemma ready_member : List.In lo_module_0_stmt_18222 LSUResponseFields.LSUResponseFields.statements.
Proof. unfold LSUResponseFields.LSUResponseFields.statements; do 3 right; left; reflexivity. Qed.
Lemma ready_type : List.In (80190%num,Fuint 1) LSUResponseStateTypes.LSUResponseStateTypes.targets.
Proof. unfold LSUResponseStateTypes.LSUResponseStateTypes.targets; do 4 right; left; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma ready_value {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) : Store.acc 80190%num (lane_store view) = [::true].
Proof.
 have Typ := LSUResponseStateTypes.LSUResponseStateTypes.typed
 (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 80190%num (Fuint 1) ready_type.
 have [word [Value Saved]] := view_connections view 80190%num (@Econst VarOrder.T (Fuint 1) [::true])
 (LSUResponseFields.LSUResponseFields.member _ ready_member).
 change (Some [::true] = Some word) in Value. injection Value as Eq.
 rewrite Typ -Eq in Saved. exact Saved.
Qed.
Theorem no_response choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80458%num (lane_store view) = [::false;true] ->
 Store.acc 80458%num (C.next_registers (view_state view)) = [::false;true] ->
 is_zero (Store.acc 1808%num (lane_store view)) = true.
Proof.
 move=> Init Trace State NextState.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Next]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have StateWord := LSUResponsePredecessor.LSUResponsePredecessor.frontier_value
 _ _ _ 80458%num (Fuint 2) [::a;b] Front
 ltac:(unfold K.frontier; do 8 right; left; reflexivity).
 have Pair := Logic.eq_trans (Logic.eq_sym StateWord) State.
 injection Pair as EqA EqB. subst a b.
 have ReadyWord := LSUResponsePredecessor.LSUResponsePredecessor.frontier_value
 _ _ _ 80190%num (Fuint 1) [::ready] Front
 ltac:(unfold K.frontier; do 4 right; left; reflexivity).
 have Rdy := Logic.eq_trans (Logic.eq_sym ReadyWord) (ready_value view).
 injection Rdy as EqReady. subst ready.
 have Encoded := Logic.eq_trans (Logic.eq_sym Next) NextState.
 case Reset:(is_zero (Store.acc 80175%num (lane_store view))) in Encoded; last discriminate.
 have Silent := keep_two finish enable valid reqready reqvalid pf partial Encoded.
 subst valid.
 have Input := LSUResponsePredecessor.LSUResponsePredecessor.frontier_value
 _ _ _ 80161%num (Fuint 1) [::false] Front
 ltac:(unfold K.frontier; do 2 right; left; reflexivity).
 exact (LSUResponseSilent.LSUResponseSilent.response view Input).
Qed.
Print Assumptions no_response.
End LSUWaitStable.
