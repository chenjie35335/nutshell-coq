From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module EI_C := LoCircuit.LoCircuit.
Module EI_R := LoFormalCircuit.LoFormalCircuit.

Lemma successful_eval_valid_sample choices phase fuel modules identifier path previous sample
  resetting states ports statements :
  EI_C.find_module identifier modules = Some (@FInmod VarOrder.T identifier ports statements) ->
  EI_R.eval_module choices phase fuel modules identifier path previous sample resetting = Some states ->
  EI_C.valid_sample ports sample = true.
Proof.
  move=> Lookup Run. destruct fuel as [|fuel]; first discriminate.
  cbn [EI_R.eval_module] in Run. rewrite Lookup in Run.
  case Header: (all (fun p => EI_C.explicit (EI_C.port_type p)) ports &&
    all EI_C.supported statements &&
    uniq (map EI_C.port_id ports ++ flatten (map EI_C.declared statements)) &&
    uniq (flatten (map EI_C.drivers statements)) && EI_C.valid_sample ports sample) in Run;
    last discriminate.
  by move/andP: Header => [_ Valid].
Qed.
Print Assumptions successful_eval_valid_sample.
