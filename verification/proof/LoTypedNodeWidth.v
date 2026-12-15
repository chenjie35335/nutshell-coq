From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Lemma typed_node_value_width choices phase path te store sink body width :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body ->
 TE.vtyp sink te = Fuint width -> size (Store.acc sink store) = width.
Proof.
 move=> [NodeType [word [Value Sink]]] Typ.
 rewrite Sink -NodeType Typ dut_fit_uint_low. exact (size_low _ _).
Qed.
Print Assumptions typed_node_value_width.
