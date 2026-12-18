From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
Module PageSource.
Definition address (ppn index:bits) := zeros 3 ++ ((index ++ ppn) ++ zeros 8).
Lemma address_size p i : size p = 44 -> size i = 9 -> size (address p i) = 64.
Proof. move=> P I. by rewrite /address !size_cat P I. Qed.

(* The witness names a PPN and a VPN slice, then follows the actual selected
   combinational path from their concatenation. It does not constrain the
   data on any intermediate mux, the output port, or the comparison. *)
Definition sibling (te:TE.env) (e:fexpr VarOrder.T) :=
 F.invalid_free e = true /\
 (L.type_of_fexpr e te = Fuint 64 \/ L.type_of_fexpr e te = Fuint 1).
Inductive routed (te:TE.env) (s:Store.t) (p i:bits) : VarOrder.T -> Prop :=
| build ppn idx pair wide src :
 TE.vtyp ppn te = Fuint 44 -> TE.vtyp idx te = Fuint 9 ->
 Store.acc ppn s = p -> Store.acc idx s = i ->
 List.In (@Snode VarOrder.T pair (@Eprim_binop VarOrder.T Bcat
   (@Eref VarOrder.T ppn) (@Eref VarOrder.T idx))) lo_module_0_stmts ->
 List.In (@Snode VarOrder.T wide (@Eprim_binop VarOrder.T Bcat
   (@Econst VarOrder.T (Fuint 8) (zeros 8)) (@Eref VarOrder.T pair))) lo_module_0_stmts ->
 List.In (@Snode VarOrder.T src (@Eprim_binop VarOrder.T Bcat
   (@Eref VarOrder.T wide) (@Econst VarOrder.T (Fuint 3) (zeros 3)))) lo_module_0_stmts ->
 routed te s p i src
| alias x y :
 routed te s p i x ->
 List.In (@Snode VarOrder.T y (@Eref VarOrder.T x)) lo_module_0_stmts ->
 routed te s p i y
| choose_left x y c e :
 routed te s p i x -> sibling te e -> is_zero (Store.acc c s) = false ->
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) e)) lo_module_0_stmts ->
 routed te s p i y
| choose_right x y c e :
 routed te s p i x -> sibling te e -> is_zero (Store.acc c s) = true ->
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T c) e (@Eref VarOrder.T x))) lo_module_0_stmts ->
 routed te s p i y.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem sound p i v : size p = 44 -> size i = 9 -> routed te s p i v ->
 TE.vtyp v te = Fuint 64 /\ Store.acc v s = address p i.
Proof.
 move=> P I Path.
 have Fit := fit_at_width 64 _ (address_size p i P I).
 induction Path as [ppn idx pair wide src Tp Ti Vp Vi A B D
  |x y Prev [T V] Node |x y c e Prev [T V] [Free Width] Gate Node
  |x y c e Prev [T V] [Free Width] Gate Node].
 - have [Ta Va] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ A) Logic.eq_refl.
   have [Tb Vb] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ B) Logic.eq_refl.
   have [Td Vd] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ D) Logic.eq_refl.
   rewrite value_binary in Va. rewrite value_binary in Vb. rewrite value_binary in Vd.
   cbn [LoFirrtl.type_of_fexpr] in Ta,Va,Tb,Vb,Td,Vd.
   rewrite Tp Ti in Ta,Va. rewrite Ta in Tb,Vb. rewrite Tb in Td,Vd.
   change (TE.vtyp src te = Fuint 64) in Td. split; first exact Td.
   rewrite !value_ref Vp Vi in Va.
   change (Store.acc pair s = C.fit (Fuint 53) (i ++ p)) in Va.
   rewrite (fit_at_width 53 (i ++ p) ltac:(by rewrite size_cat I P)) in Va.
   rewrite value_ref Va value_literal in Vb.
   change (Store.acc wide s = C.fit (Fuint 61) ((i ++ p) ++ zeros 8)) in Vb.
   rewrite (fit_at_width 61 ((i ++ p) ++ zeros 8) ltac:(by rewrite !size_cat I P)) in Vb.
   rewrite value_ref Vb value_literal in Vd.
   change (Store.acc src s = C.fit (Fuint 64) (address p i)) in Vd.
   by rewrite Fit in Vd.
 - have [Ty Vy] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ Node) Logic.eq_refl.
   cbn [LoFirrtl.type_of_fexpr] in Ty,Vy. rewrite T in Ty,Vy.
   rewrite value_ref V Fit in Vy. exact (conj Ty Vy).
 - have [Ty Vy] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ Node) ltac:(cbn [F.invalid_free]; by rewrite Free).
   rewrite value_mux in Vy. cbn [LoFirrtl.type_of_fexpr] in Ty,Vy.
   rewrite T in Ty,Vy. rewrite !value_ref Gate V in Vy.
   destruct Width as [W|W]; rewrite W in Ty,Vy; split; try exact Ty;
   change (Store.acc y s = C.fit (Fuint 64) (zext 0 (address p i))) in Vy;
   by rewrite zext0 Fit in Vy.
 - have [Ty Vy] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ Node) ltac:(cbn [F.invalid_free]; by rewrite Free).
   rewrite value_mux in Vy. cbn [LoFirrtl.type_of_fexpr] in Ty,Vy.
   rewrite T in Ty,Vy. rewrite !value_ref Gate V in Vy.
   destruct Width as [W|W]; rewrite W in Ty,Vy; split; try exact Ty;
   change (Store.acc y s = C.fit (Fuint 64) (zext 0 (address p i))) in Vy;
   by rewrite zext0 Fit in Vy.
Qed.
End Runtime.
End PageSource.
