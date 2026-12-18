From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerWiring CheckerRows LSUNoRequest LSURequestCone LSUResponseStateBits LSUResponseFields LSUResponseStateTypes.
Module LSURequestQuiet.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module B := LSUNoRequest.LSUNoRequest.
Module K := LSURequestCone.LSURequestCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem inner choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 80458%num (lane_store view)) = false ->
 Store.acc 80470%num (lane_store view) = [::false].
Proof.
 move=> Init Trace Nonzero.
 have [a [b State]] := LSUResponseStateBits.LSUResponseStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [valid Valid] := B.connection_bit view 80174%num (@Eref VarOrder.T 80173%num)
 ltac:(unfold B.statements; cbn [List.In]; tauto) ltac:(unfold B.fields; cbn [List.In]; tauto).
 have [lma Lma] := B.connection_bit view 80187%num (@Eref VarOrder.T 80463%num)
 ltac:(unfold B.statements; cbn [List.In]; tauto) ltac:(unfold B.fields; cbn [List.In]; tauto).
 have [sma Sma] := B.connection_bit view 80186%num (@Eref VarOrder.T 80462%num)
 ltac:(unfold B.statements; cbn [List.In]; tauto) ltac:(unfold B.fields; cbn [List.In]; tauto).
 have Front : V.frontier_facts (view_types view) (lane_store view) (K.frontier valid lma sma a b).
 { unfold V.frontier_facts,K.frontier.
   constructor; first (split; [exact (B.typed view 80458%num 2 ltac:(unfold B.fields; cbn [List.In]; tauto))|exact State]).
   constructor; first (split; [exact (B.typed view 80174%num 1 ltac:(unfold B.fields; cbn [List.In]; tauto))|exact Valid]).
   constructor; first (split; [exact (B.typed view 80187%num 1 ltac:(unfold B.fields; cbn [List.In]; tauto))|exact Lma]).
   constructor; first (split; [exact (B.typed view 80186%num 1 ltac:(unfold B.fields; cbn [List.In]; tauto))|exact Sma]).
   constructor. }
 have [_ Word] := K.control_value view valid lma sma a b 80470%num (Fuint 1)
 [::K.result valid lma sma a b] Front ltac:(unfold K.targets; by left).
 have NonzeroBit : a || b = true.
 { rewrite State in Nonzero. destruct a,b; try reflexivity; discriminate. }
 have Quiet : K.result valid lma sma a b = false.
 { rewrite /K.result NonzeroBit. by destruct valid,lma,sma. }
 rewrite Quiet in Word. exact Word.
Qed.
Print Assumptions inner.
End LSURequestQuiet.
