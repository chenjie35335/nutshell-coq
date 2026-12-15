From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.



Lemma successful_eval_valid_sample choices phase fuel modules identifier path previous sample
  resetting states ports statements :
  firrtl.LoCircuit.LoCircuit.find_module identifier modules = Some (@FInmod VarOrder.T identifier ports statements) ->
  firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules identifier path previous sample resetting = Some states ->
  firrtl.LoCircuit.LoCircuit.valid_sample ports sample = true.
Proof.
  move=> Lookup Run. destruct fuel as [|fuel]; first discriminate.
  cbn [firrtl.LoFormalCircuit.LoFormalCircuit.eval_module] in Run. rewrite Lookup in Run.
  case Header: (all (fun p => firrtl.LoCircuit.LoCircuit.explicit (firrtl.LoCircuit.LoCircuit.port_type p)) ports &&
    all firrtl.LoCircuit.LoCircuit.supported statements &&
    uniq (map firrtl.LoCircuit.LoCircuit.port_id ports ++ flatten (map firrtl.LoCircuit.LoCircuit.declared statements)) &&
    uniq (flatten (map firrtl.LoCircuit.LoCircuit.drivers statements)) && firrtl.LoCircuit.LoCircuit.valid_sample ports sample) in Run;
    last discriminate.
  by move/andP: Header => [_ Valid].
Qed.
Print Assumptions successful_eval_valid_sample.
