From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone.
Lemma wbu_uint64_connection choices phase path te store sink source :
 OX_X.final_connection_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp sink te = Fuint 64 ->
 Store.acc sink store = DAC.fit (Fuint 64) (Store.acc source store).
Proof.
 move=> [word [Value Sink]] Typ.
 change (Some (Store.acc source store) = Some word) in Value.
 have Equal := Some_inj Value. subst word. by rewrite Typ in Sink.
Qed.
Lemma wbu_uint64_node_ref choices phase path te store sink source :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp source te = Fuint 64 ->
 Store.acc sink store = DAC.fit (Fuint 64) (Store.acc source store).
Proof.
 move=> [_ [word [Value Sink]]] Typ.
 change (Some (Store.acc source store) = Some word) in Value.
 have Equal := Some_inj Value. subst word.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite Typ in Sink.
Qed.
Lemma wbu_fit64_idempotent word :
 DAC.fit (Fuint 64) (DAC.fit (Fuint 64) word) = DAC.fit (Fuint 64) word.
Proof. rewrite !dut_fit_uint_low low_low; reflexivity. Qed.
Print Assumptions wbu_uint64_connection.
Print Assumptions wbu_uint64_node_ref.
Print Assumptions wbu_fit64_idempotent.
