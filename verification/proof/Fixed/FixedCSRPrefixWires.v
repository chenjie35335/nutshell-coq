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
From NutFixed Require Import FixedCSRReadPorts FixedCSRPrefixTypes FixedCSRXLen CheckerSnapshot.
Module FixedCSRPrefixWires.
Module S := CheckerSnapshot.CheckerSnapshot.
Module X := FixedCSRXLen.FixedCSRXLen.
Module A := FixedCSRPrefixTypes.FixedCSRPrefixTypes.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Definition r := @Eref VarOrder.T.
Definition mux := @Emux VarOrder.T.
Definition empty := @Econst VarOrder.T (Fuint 64) (zeros 64).
Definition code := from_nat 12 833.
Definition circuit f := [::
 @Snode VarOrder.T (sliced f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (raw f)));
 @Snode VarOrder.T (masked f) (@Eprim_binop VarOrder.T Band (r (sliced f)) (r (mask f)));
 @Snode VarOrder.T (ordinary f) (mux (r (present f)) (r (masked f)) empty);
 @Snode VarOrder.T (A.epc f) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 12) code) (r 19671%num));
 @Snode VarOrder.T (A.special f) (mux (r (A.epc f)) (r (A.adjust f)) (r (ordinary f)));
 @Snode VarOrder.T (A.wide f) (mux (r (X.is64 f)) (r (A.special f)) empty);
 @Snode VarOrder.T (xl f) (mux (r (X.is32 f)) (r (A.rv32 f)) (r (A.wide f)));
 @Snode VarOrder.T (A.link f) (r (xl f));
 @Snode VarOrder.T (result f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (A.link f)))].
Definition positions f := match f with | ReadRW=>[::60960;60961;60962;60963;60972;60973;60974;60975;60976] | ReadRS=>[::76531;76532;76533;76534;76543;76544;76545;76546;76547] | ReadRC=>[::78522;78523;78524;78525;78534;78535;78536;78537;78538] | ReadRWI=>[::80514;80515;80516;80517;80526;80527;80528;80529;80530] | ReadRSI=>[::82531;82532;82533;82534;82543;82544;82545;82546;82547] | ReadRCI=>[::84516;84517;84518;84519;84528;84529;84530;84531;84532] | SourceRS=>[::59425;59426;59427;59417;59429;59430;59431;59432;59433] | SourceRC=>[::58214;58215;58216;58206;58218;58219;58220;58221;58222] | SourceRSI=>[::56996;56997;56998;56988;57000;57001;57002;57003;57004] | SourceRCI=>[::55785;55786;55787;55777;55789;55790;55791;55792;55793] end.
Lemma locations f : select (positions f) = circuit f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table positions.
Lemma member f st : List.In st (circuit f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i X0. exact (N.all_list_member _ _ _ _ (bounds f) X0).
Qed.
Lemma bottom word : extract 63 0 word=low 64 word.
Proof. rewrite /extract subn0. have H:=high_size (low 64 word). by rewrite size_low in H. Qed.
Lemma twice word : low 64 (low 64 word)=low 64 word.
Proof. by rewrite -!fit_uint_low fit_idempotent. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma gate v c x y :
 N.final_node_equation choices phase [::] te s v (mux (r c) x y) ->
 F.invalid_free x=true -> F.invalid_free y=true ->
 L.type_of_fexpr x te=Fuint 64 -> L.type_of_fexpr y te=Fuint 64 ->
 TE.vtyp v te=Fuint 64 /\ Store.acc v s=low 64
 (if is_zero (Store.acc c s) then C.value y s te else C.value x s te).
Proof.
 move=> E Fx Fy Tx Ty. have [T V]:=node_legacy _ _ _ _ _ _ _ E ltac:(cbn [F.invalid_free mux r];by rewrite Fx Fy).
 unfold mux in T,V. rewrite -T (value_mux64 _ _ _ _ _ Tx Ty) /r value_ref in V.
 have W:TE.vtyp v te=Fuint 64 by cbn [L.type_of_fexpr] in T;rewrite T Tx Ty.
 by rewrite W fit_uint_low in V;split.
Qed.
Theorem actual f :
 TE.vtyp 19671%num te=Fuint 12 -> size (Store.acc 19671%num s) = 12 ->
 TE.vtyp (mask f) te=Fuint 64 -> X.rv64 s ->
 Store.acc (present f) s=[::true] -> (code == Store.acc 19671%num s)=false ->
 Store.acc (result f) s = low 64 (run_binop Band 64 64 (low 64 (Store.acc (raw f) s)) (Store.acc (mask f) s)).
Proof.
 move=> Address Size Mask Mode Has Ordinary.
 have [Small Adj]:=A.widths snap f Mask. have [Narrow Wide]:=X.actual snap f Mode.
 have E0:=S.nodes snap _ _ (member f (@Snode VarOrder.T (sliced f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (raw f)))) ltac:(by left)).
 have E1:=S.nodes snap _ _ (member f (@Snode VarOrder.T (masked f) (@Eprim_binop VarOrder.T Band (r (sliced f)) (r (mask f)))) ltac:(do 1 right;by left)).
 have E2:=S.nodes snap _ _ (member f (@Snode VarOrder.T (ordinary f) (mux (r (present f)) (r (masked f)) empty)) ltac:(do 2 right;by left)).
 have E3:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.epc f) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 12) code) (r 19671%num))) ltac:(do 3 right;by left)).
 have E4:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.special f) (mux (r (A.epc f)) (r (A.adjust f)) (r (ordinary f)))) ltac:(do 4 right;by left)).
 have E5:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.wide f) (mux (r (X.is64 f)) (r (A.special f)) empty)) ltac:(do 5 right;by left)).
 have E6:=S.nodes snap _ _ (member f (@Snode VarOrder.T (xl f) (mux (r (X.is32 f)) (r (A.rv32 f)) (r (A.wide f)))) ltac:(do 6 right;by left)).
 have E7:=S.nodes snap _ _ (member f (@Snode VarOrder.T (A.link f) (r (xl f))) ltac:(do 7 right;by left)).
 have E8:=S.nodes snap _ _ (member f (@Snode VarOrder.T (result f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r (A.link f)))) ltac:(do 8 right;by left)).
 have T0:TE.vtyp (sliced f) te=Fuint 64:=proj1 E0.
 have V0:=slice _ _ _ _ _ _ _ _ E0. rewrite bottom in V0.
 have T1:TE.vtyp (masked f) te=Fuint 64.
 { have T:=proj1 E1. cbn [L.type_of_fexpr r] in T. by rewrite T T0 Mask. }
 have V1:=pair _ _ _ _ _ _ _ _ _ E1 T0 Mask.
 have [T2 V2]:=gate _ _ _ _ E2 Logic.eq_refl Logic.eq_refl T1 Logic.eq_refl.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (leqnn 12) (size_from_nat 12 833) Size Address E3.
 change (Store.acc (A.epc f) s=[::zext (12-12) code == Store.acc 19671%num s]) in Eq.
 rewrite subnn zext0 Ordinary in Eq.
 have [T4 V4]:=gate _ _ _ _ E4 Logic.eq_refl Logic.eq_refl Adj T2.
 have [T5 V5]:=gate _ _ _ _ E5 Logic.eq_refl Logic.eq_refl T4 Logic.eq_refl.
 have [T6 V6]:=gate _ _ _ _ E6 Logic.eq_refl Logic.eq_refl Small T5.
 have [_ V7]:=node_legacy _ _ _ _ _ _ _ E7 Logic.eq_refl.
 change (Store.acc (A.link f) s=C.fit (TE.vtyp (xl f) te) (Store.acc (xl f) s)) in V7.
 have V8:=slice _ _ _ _ _ _ _ _ E8.
 rewrite V8 bottom V7 T6 fit_uint_low V6 Narrow.
 change (Store.acc (A.wide f) s=low 64 (if is_zero (Store.acc (X.is64 f) s) then C.value empty s te else Store.acc (A.special f) s)) in V5.
 rewrite Wide in V5. rewrite Eq in V4. rewrite Has in V2.
 change (low 64 (low 64 (low 64 (Store.acc (A.wide f) s))) = low 64 (run_binop Band 64 64 (low 64 (Store.acc (raw f) s)) (Store.acc (mask f) s))).
 change (Store.acc (A.wide f) s=low 64 (Store.acc (A.special f) s)) in V5.
 change (Store.acc (A.special f) s=low 64 (Store.acc (ordinary f) s)) in V4.
 change (Store.acc (ordinary f) s=low 64 (Store.acc (masked f) s)) in V2.
 by rewrite V5 V4 V2 V1 V0 !twice.
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRPrefixWires.
