From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From Coq Require Import Lia.
From NutFixed Require Import FixedCSRBank.
Module FixedCSRVendor.
Import FixedCSRBank.FixedCSRBank.
(* The final reference entry, mvendorid, is 32 bits. The preceding
   marchid mux extends it before returning to the 64-bit lookup chain. *)
Definition narrow te r := E.type_of_fexpr (body (data r)) te = Fuint 32.
Definition vendor_size s r := size (field_val s (data r)) = 32.
Definition typed te r := valid64 te (body (data r)).
Fixpoint bound adr (xs:seq row) : Prop :=
 if xs is r::rs then
 (branch adr (tag r) (decision r) /\
  hit (driver r) (gate (ref (decision r)) (body (data r)) (mux_rhs (start rs)))) /\
 bound adr rs else True.
Local Opaque lo_module_0_stmts.
Lemma bind adr xs : all small xs -> (forall st,List.In st (circuit adr xs) -> List.In st lo_module_0_stmts) ->
 bound adr xs.
Proof.
 elim:xs=>[|r rs IH].
 - move=> _ _. exact I.
 cbn [all bound]. move/andP=> [K T] H. split.
 - split; [split;[exact K|apply H;by left]|apply H;right;by left].
 - apply (IH T). move=>st M. apply H. do 2 right. exact M.
Qed.
Local Opaque lo_module_0_stmts TE.vtyp.
Section Runtime.
Context {choices phase te} {s:Store.t} (nodes:forall v e,List.In (@Snode VarOrder.T v e) lo_module_0_stmts ->
 N.final_node_equation choices phase [::] te s v e).
Lemma tail adr r h : TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 bound adr [::r;h] -> typed te r -> narrow te h -> vendor_size s h ->
 shape te (driver r) /\ Store.acc (driver r) s=pick s (lookup (Store.acc adr s) [::r;h]).
Proof.
 move=> A B. cbn [bound start]. move=> [[Er Gr] [[Eh Gh] _]].
 unfold typed,valid64,narrow,vendor_size. move=> R H Size.
 have Free x c o:T.F.invalid_free(gate (ref c) (body (data x)) (mux_rhs o))=true by case:(data x); case:o.
 have [Th Vh]:=read nodes _ _ Gh (Free _ _ _).
 have [Tr Vr]:=read nodes _ _ Gr (Free _ _ _).
 rewrite -Th /gate T.value_mux value_field T.value_ref in Vh.
 rewrite -Tr /gate T.value_mux value_field T.value_ref in Vr.
 cbn [gate mux_rhs blank num ref E.type_of_fexpr] in Th,Vh,Tr,Vr.
 rewrite H in Th Vh.
 have Narrow:TE.vtyp (driver h) te=Fuint 32:=Th.
 rewrite R Narrow in Tr Vr. split; first exact Tr.
 have Wide:TE.vtyp (driver r) te=Fuint 64:=Tr.
 rewrite Narrow T.fit_uint_low in Vh. rewrite Wide T.fit_uint_low in Vr.
 cbn beta iota in Vr,Vh.
 rewrite (Nat.max_l 64 32 ltac:(lia)) subnn zext0 in Vr.
 rewrite (Nat.max_l 32 1 ltac:(lia)) subnn zext0 in Vh.
 have ER:=cmp nodes _ _ _ Er A B. have EH:=cmp nodes _ _ _ Eh A B.
 unfold enabled,predicate in ER,EH.
 rewrite Vr ER. cbn [lookup].
 case: (Store.acc adr s == target (tag r)); first reflexivity.
 rewrite T.value_ref Vh EH. case: (Store.acc adr s == target (tag h)); last reflexivity.
 change (low 64 (zext 32 (low 32 (field_val s (data h))))=low 64 (field_val s (data h))).
 have Short:low 32 (field_val s (data h))=field_val s (data h) by rewrite -T.fit_uint_low (T.fit_at_width _ _ Size).
 rewrite Short.
 have Le:size(field_val s (data h))<=64 by rewrite Size.
 have Eq:low 64 (field_val s (data h))=zext 32 (field_val s (data h)) by rewrite (low_oversize Le) Size.
 by rewrite -Eq -!T.fit_uint_low T.fit_idempotent.
Qed.
Theorem decode adr xs r h :
 TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 bound adr (xs++[::r;h]) -> List.Forall (typed te) (xs++[::r]) ->
 narrow te h -> vendor_size s h ->
 trailing te (start (xs++[::r;h])) /\
 arm_val s (start (xs++[::r;h]))=pick s (lookup (Store.acc adr s) (xs++[::r;h])).
Proof.
 move=> A B. induction xs as [|x rs IH].
 - move=> Gates Types. exact (tail adr r h A B Gates (List.Forall_inv Types)).
 cbn [cat bound]. move=> [[Eq Gate] Tail] Types Narrow Size.
 have [W Data]:=IH Tail (List.Forall_inv_tail Types) Narrow Size.
 have [Width V]:=mux nodes _ _ _ _ Gate (List.Forall_inv Types) W.
 have E:=cmp nodes _ _ _ Eq A B.
 split; first exact Width.
 cbn [start arm_val lookup]. rewrite V E Data /predicate.
 case: (_ == _); first reflexivity. apply low_pick.
Qed.
End Runtime.
Print Assumptions decode.
End FixedCSRVendor.
