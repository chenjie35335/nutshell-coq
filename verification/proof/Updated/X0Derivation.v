From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts X0ConnectionEquations.

From NutUpdated Require Import CSRZero.
From NutUpdated Require Import X0Logic.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection.
From NutUpdated Require Import CSRRegister.
Module X0Derivation.
Import X0Logic.X0Logic.
Inductive rule :=
| Select (v c x y:VarOrder.T)
| Write (v g d mid x y:VarOrder.T).
Definition target r := match r with Select v _ _ _ | Write v _ _ _ _ _ => v end.
Definition ready r (known:seq VarOrder.T) := match r with
| Select _ _ x y => (x \in known) && (y \in known)
| Write _ _ _ _ _ y => y \in known
end.
Definition node v e := @Snode VarOrder.T v e.
Definition bindings r := match r with
| Select v c x y => [::node v (mux (ref c) x y)]
| Write v g d mid x y => [::node v (mux (ref g) mid y); node g (ne d); node mid (mux (eq0 d) x y)]
end.
Fixpoint valid rs known dest :=
 match rs with
 | [::] => dest \in known
 | r::tl => ready r known && valid tl (target r :: known) dest
 end.
Lemma sound choices phase te s rs known dest :
 valid rs known dest ->
 (forall v e, List.In (node v e) (flat_map bindings rs) -> eqn choices phase te s v e) ->
 (forall v, v \in known -> at_zero s v) -> at_zero s dest.
Proof.
 elim: rs known => [|r tl IH] known /=.
 - move=> M _ H. exact (H _ M).
 - move=> /andP [Ready Tail] E H. apply (IH _ Tail).
   + move=> v e M. apply E. apply List.in_or_app. by right.
   + move=> v. rewrite in_cons. move=> /orP [/eqP ->|M]; last exact (H _ M).
     destruct r as [v0 c x y|v0 g d mid x y].
     * have /andP [X Y] := Ready. apply (both choices phase te s v0 c x y); [ |exact (H _ X)|exact (H _ Y)].
       apply E. by left.
     * eapply (guarded choices phase te s v0 g d mid x y); try exact (H _ Ready);
       apply E; simpl; auto.
Qed.
Lemma next_zero choices phase path ss known s te initial raw final v w clk decl drive body :
 CSRRegister.CSRRegister.binding ss v w clk decl drive body ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase path ss (C.reg_ids ss) known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path ss known s te raw = Some final ->
 F.invalid_free body = true -> zero (C.value body s te) ->
 Store.acc v final = zeros w.
Proof.
 move=> [At [Bound [Driver [DB [Member [Before [After Tail]]]]]]] Drives Fits Free [k Zero].
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) ss drive DB) Driver in Drives.
 have [word [_ [Value Acc]]] := register_drives_connection_projection choices phase path
  _ _ _ _ _ _ _ _ _ _ Member Tail Drives.
 rewrite (F.invalid_free_value _ choices phase path _ s te Free) Zero in Value.
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) ss decl Bound) At in Fits.
 have Next := LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self choices phase path _ _ known s te raw final v w clk Before After Fits.
 by rewrite Next Acc -(Some_inj Value) Z.fit_zero.
Qed.
End X0Derivation.
