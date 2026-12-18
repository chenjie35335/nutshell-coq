From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection.
From NutUpdated Require Import CSRZero CSRRegister DUTAdd64Cone.
From NutProof Require Import LoExpressionFacts X0ConnectionEquations.

Module CSRPortData.


Definition norm := LoCircuit.LoCircuit.fit (Fuint 64).
Lemma twice x : norm (norm x) = norm x.
Proof. unfold norm. apply dut_fit_at_width. by rewrite dut_fit_uint_low size_low. Qed.
Definition read (s : Store.t) (v : VarOrder.T) := norm (Store.acc v s).
Definition active (s:Store.t) (c:VarOrder.T) := ~~ is_zero (Store.acc c s).
Definition choose {A:Type} s c (a b:A) := if active s c then a else b.
Definition resolve (e:option bits) old := match e with Some w => w | None => old end.
Definition wire te s v x := TE.vtyp v te = Fuint 64 /\ Store.acc v s = norm x.
Section Facts.
Variables (choices : LoFormalExpr.LoFormalExpr.invalid_choices) (phase : LoFormalExpr.LoFormalExpr.formal_phase) (te : TE.env) (s : Store.t).
Lemma leaf v e :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v e ->
 TE.vtyp v te = Fuint 64 -> wire te s v (Store.acc v s).
Proof.
 move=> [T [x [_ H]]] Ty. split; first exact Ty.
 rewrite -T Ty in H. by rewrite H twice.
Qed.
Lemma alias v x w :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v (@Eref VarOrder.T x) ->
 wire te s x w -> wire te s v w.
Proof.
 move=> Eq [Tx V]. have [T A] := CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (TE.vtyp x te) (Store.acc x s)) in A.
 rewrite Tx V in A. change (Store.acc v s = norm (norm w)) in A. rewrite twice in A. split; [by rewrite -Tx|exact A].
Qed.
Lemma connect v x w :
 X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase [::] te s v (@Eref VarOrder.T x) ->
 TE.vtyp v te = Fuint 64 -> wire te s x w -> wire te s v w.
Proof.
 move=> [word [E A]] T [_ Zx].
 change (Some (Store.acc x s) = Some word) in E.
 rewrite -(Some_inj E) T Zx in A. change (Store.acc v s = norm (norm w)) in A. rewrite twice in A. by split.
Qed.
Lemma select v c x y a b :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 wire te s x a -> wire te s y b -> wire te s v (choose s c a b).
Proof.
 move=> Eq [Tx X] [Ty Y]. have [T A] := CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 have E : LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x)
   (@Eref VarOrder.T y)) s te = choose s c (Store.acc x s) (Store.acc y s).
 { unfold LoCircuit.LoCircuit.value. simpl. rewrite Tx Ty. by rewrite /choose /active /= !zext0. }
 rewrite E X Y in A. cbn [LoFirrtl.type_of_fexpr] in T,A. rewrite Tx Ty in T,A.
 split; first exact T. change (Store.acc v s = norm (choose s c (norm a) (norm b))) in A. unfold choose in *. by case: (active s c) A => A; rewrite twice in A.
Qed.
Lemma branch v c x y a b old :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 wire te s x (resolve a old) -> wire te s y (resolve b old) ->
 wire te s v (resolve (choose s c a b) old).
Proof.
 move=> E X Y. have H := select _ _ _ _ _ _ E X Y.
 unfold choose in *. by case: (active s c) H.
Qed.
Lemma compare v x y a b :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 wire te s x a -> wire te s y b -> a = b -> Store.acc v s = [::true].
Proof.
 move=> Eq [Tx X] [Ty Y] E. have [T A] := CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 rewrite value_binary in A. cbn [LoFirrtl.type_of_fexpr] in A.
 change (LoCircuit.LoCircuit.value (@Eref VarOrder.T x) s te) with (Store.acc x s) in A.
 change (LoCircuit.LoCircuit.value (@Eref VarOrder.T y) s te) with (Store.acc y s) in A.
 rewrite Tx Ty X Y E in A. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in A.
 rewrite eqxx in A. exact A.
Qed.
End Facts.
Lemma drive choices phase path ss known s te initial raw final v w clk decl drive body :
 CSRRegister.CSRRegister.binding ss v w clk decl drive body ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase path ss (LoCircuit.LoCircuit.reg_ids ss) known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path ss known s te raw = Some final ->
 LoFormalExpr.LoFormalExpr.invalid_free body = true -> Store.acc v final = LoCircuit.LoCircuit.fit (Fuint w) (LoCircuit.LoCircuit.value body s te).
Proof.
 move=> [At [Bound [Driver [DB [Member [Before [After Tail]]]]]]] Drives Fits Free.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) ss drive DB) Driver in Drives.
 have [word [_ [Value Acc]]] := register_drives_connection_projection choices phase path
  _ _ _ _ _ _ _ _ _ _ Member Tail Drives.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value _ choices phase path _ s te Free) in Value.
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) ss decl Bound) At in Fits.
 have Next := LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self choices phase path _ _ known s te raw final v w clk Before After Fits.
 by rewrite Next Acc -(Some_inj Value).
Qed.


Lemma initialized choices phase ss p te s rs start initial v w clk decl drive body :
 CSRRegister.CSRRegister.binding ss v w clk decl drive body ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] ss (Some p) te s rs = Some (start,initial) ->
 Store.acc v start = Store.acc v (LoCircuit.LoCircuit.next_registers p).
Proof.
 move=> [At [Bound [_ [_ [_ [_ [After _]]]]]]].
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) ss decl Bound) At. move=> Init.
 exact (proj1 (LoRFInitializationFacts.LoRFInitializationFacts.initialize_inactive_self_held choices phase [::] _ _ p te s rs start initial v w clk After Init)).
Qed.
End CSRPortData.
