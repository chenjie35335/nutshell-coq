From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCorePayloadObligations.
Module CSRReplayResetPayloads.
Definition reset_invalid_free st := match st with Sreg r => match reset r with
 | NRst => true | Rst condition body => LoFormalExpr.LoFormalExpr.invalid_free condition && LoFormalExpr.LoFormalExpr.invalid_free body end | _ => true end.
Lemma actual_reset_payloads : all reset_invalid_free NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts.
Theorem actual_reset_explicit r condition body types :
 List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> reset r = Rst condition body ->
 LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types condition types = true /\ LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body types = true.
Proof.
 intros Member Reset.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_reset_payloads Member.
 cbn [reset_invalid_free] in Check. rewrite Reset in Check. move/andP:Check=>[Condition Body].
 split; apply NutCorePayloadObligations.NutCorePayloadObligations.invalid_free_explicit; assumption.
Qed.
Print Assumptions actual_reset_payloads.
Print Assumptions actual_reset_explicit.
End CSRReplayResetPayloads.
