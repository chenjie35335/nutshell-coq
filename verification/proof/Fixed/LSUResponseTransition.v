From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUResponseStateBits LSUResponseStep LSUResponseStateCone LSUResponseRegister.
Module LSUResponseTransition.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := LSUResponseStateCone.LSUResponseStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem actual choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists finish enable valid reqready ready reqvalid pf partial a b,
 V.frontier_facts (view_types view) (lane_store view)
 (K.frontier finish enable valid reqready ready reqvalid pf partial a b) /\
 Store.acc 80458%num (C.next_registers (view_state view)) =
 if is_zero (Store.acc 80175%num (lane_store view))
 then C.fit (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))
 else zeros 2.
Proof.
 move=> Init Trace.
 have [a [b State]] := LSUResponseStateBits.LSUResponseStateBits.current
 choices init start xs phase previous sample states view Init Trace.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial Front]]]]]]]] :=
 LSUResponseStep.LSUResponseStep.frontier view a b State.
 have [Typ Word] := K.control_value view finish enable valid reqready ready reqvalid pf partial a b
 80457%num (Fuint 2) (from_nat 2 (K.next finish enable valid reqready ready reqvalid pf partial a b))
 Front ltac:(unfold K.targets; by left).
 exists finish,enable,valid,reqready,ready,reqvalid,pf,partial,a,b.
 split; first exact Front.
 have Next := LSUResponseRegister.LSUResponseRegister.next_value view Typ.
 by rewrite Word in Next.
Qed.
Print Assumptions actual.
End LSUResponseTransition.
