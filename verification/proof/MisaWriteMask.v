From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.

Module MisaWriteMask.
Module C := LoCircuit.LoCircuit.
Definition mask_body : fexpr VarOrder.T :=
  match lo_module_0_stmt_19074 with
  | Snode _ body => body
  | _ => @Econst VarOrder.T (Fuint 64) (nseq 64 false)
  end.

Lemma actual_mask_node : lo_module_0_stmt_19074 =
  @Snode VarOrder.T (43907%num) mask_body.
Proof. reflexivity. Qed.

Lemma mask_value store te : C.value mask_body store te = nseq 64 true.
Proof. reflexivity. Qed.

Lemma mask_type te : LoFirrtl.type_of_fexpr mask_body te = Fuint 64.
Proof. reflexivity. Qed.

Print Assumptions mask_value.
End MisaWriteMask.
