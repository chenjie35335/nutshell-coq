From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel TLBExecution ActualEdgeSnapshot
 XbarSourceRegister XbarSourceSelection XbarSourceBits.
Module XbarSourceStep.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem held {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 is_zero (Store.acc 271%num (lane_store view)) = true ->
 is_zero (Store.acc 7257%num (lane_store view)) = true ->
 Store.acc 7196%num (C.next_registers (view_state view)) =
 C.fit (Fuint 2) (Store.acc 7196%num (lane_store view)).
Proof.
 move=> Normal Quiet.
 have [Typ Selected] := XbarSourceSelection.XbarSourceSelection.actual view.
 have Next := XbarSourceRegister.XbarSourceRegister.next_value view Typ.
 rewrite Normal Selected Quiet in Next.
 case Idle:(is_zero (Store.acc 7245%num (lane_store view))) in Next;
 rewrite P.fit_idempotent in Next; exact Next.
Qed.
Theorem captured {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 is_zero (Store.acc 271%num (lane_store view)) = true ->
 is_zero (Store.acc 7245%num (lane_store view)) = false ->
 is_zero (Store.acc 7257%num (lane_store view)) = false ->
 Store.acc 7196%num (C.next_registers (view_state view)) =
 C.fit (Fuint 2) (Store.acc 7258%num (lane_store view)).
Proof.
 move=> Normal Idle Fire.
 have [Typ Selected] := XbarSourceSelection.XbarSourceSelection.actual view.
 have Next := XbarSourceRegister.XbarSourceRegister.next_value view Typ.
 rewrite Normal Selected Idle Fire P.fit_idempotent in Next. exact Next.
Qed.
Theorem actual_hold choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 271%num (lane_store view)) = true ->
 is_zero (Store.acc 7257%num (lane_store view)) = true ->
 Store.acc 7196%num (C.next_registers (view_state view)) = Store.acc 7196%num (lane_store view).
Proof.
 move=> Init Trace Normal Quiet.
 have [a [b Bits]] := XbarSourceBits.XbarSourceBits.current choices init start xs
 phase previous sample states view Init Trace.
 have Held := held view Normal Quiet.
 rewrite Bits in Held |- *. exact Held.
Qed.
Print Assumptions held.
Print Assumptions captured.
Print Assumptions actual_hold.
End XbarSourceStep.
