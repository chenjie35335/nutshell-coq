From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Connections.
Lemma add64_output_low choices phase path types store :
 OX_X.final_connection_equation choices phase path types store (41695%num)
 (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (45568%num))) ->
 TE.vtyp (41695%num) types = Fuint 64 ->
 Store.acc (41695%num) store = low 64 (Store.acc (45568%num) store).
Proof.
 move=> [word [Value Sink]] Typ.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Uextr 63 0) (@Eref VarOrder.T (45568%num))) choices phase path (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (41695%num)) store types (Logic.eq_refl true)) in Value.
 have Equal := Some_inj Value. subst word.
 change (Store.acc (41695%num) store = DAC.fit (TE.vtyp (41695%num) types)
 (extract 63 0 (Store.acc (45568%num) store))) in Sink.
 rewrite Typ dut_fit_uint_low in Sink.
 have Extract : extract 63 0 (Store.acc (45568%num) store) = low 64 (Store.acc (45568%num) store).
 { symmetry. exact (@low_as_extract 64 _ (Logic.eq_refl true)). }
 rewrite Extract low_low in Sink; [exact Sink|reflexivity].
Qed.
Print Assumptions add64_output_low.
