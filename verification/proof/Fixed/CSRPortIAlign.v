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
From NutFixed Require Import FixedCSRReadPorts FixedCSRTypePath CheckerSnapshot.
From NutFixed Require Import FixedCSRPrefixTypes FixedCSRPrefixWires.
Module CSRPortIAlign.
Import FixedCSRReadPorts.FixedCSRReadPorts FixedCSRPrefixWires.FixedCSRPrefixWires.
Module T:=FixedCSRTypePath.FixedCSRTypePath.
Definition align32 f := match f with | ReadRW=>(43908%num) | ReadRS=>(29395%num) | ReadRC=>(27225%num) | ReadRWI=>(25054%num) | ReadRSI=>(22858%num) | ReadRCI=>(20526%num) | SourceRS=>(45418%num) | SourceRC=>(46624%num) | SourceRSI=>(47834%num) | SourceRCI=>(49040%num) end.
Definition masked_epc f := match f with | ReadRW=>(43907%num) | ReadRS=>(29394%num) | ReadRC=>(27224%num) | ReadRWI=>(25053%num) | ReadRSI=>(22857%num) | ReadRCI=>(20525%num) | SourceRS=>(45417%num) | SourceRC=>(46623%num) | SourceRSI=>(47833%num) | SourceRCI=>(49039%num) end.
Definition align f := match f with | ReadRW=>(43912%num) | ReadRS=>(29399%num) | ReadRC=>(27229%num) | ReadRWI=>(25058%num) | ReadRSI=>(22862%num) | ReadRCI=>(20531%num) | SourceRS=>(45427%num) | SourceRC=>(46633%num) | SourceRSI=>(47843%num) | SourceRCI=>(49049%num) end.
Definition has_c f := match f with | ReadRW=>(43913%num) | ReadRS=>(29400%num) | ReadRC=>(27230%num) | ReadRWI=>(25059%num) | ReadRSI=>(22863%num) | ReadRCI=>(20532%num) | SourceRS=>(45428%num) | SourceRC=>(46634%num) | SourceRSI=>(47844%num) | SourceRCI=>(49050%num) end.
Definition loc f := match f with | ReadRW=>[::60964;60965;60966;60971] | ReadRS=>[::76535;76536;76537;76542] | ReadRC=>[::78526;78527;78528;78533] | ReadRWI=>[::80518;80519;80520;80525] | ReadRSI=>[::82535;82536;82537;82542] | ReadRCI=>[::84520;84521;84522;84527] | SourceRS=>[::59418;59419;59420;59428] | SourceRC=>[::58207;58208;58209;58217] | SourceRSI=>[::56989;56990;56991;56999] | SourceRCI=>[::55778;55779;55780;55788] end.
Definition eight n:= @Econst VarOrder.T (Fuint 8) (from_nat 8 n).
Definition ops f:= [::
 @Snode VarOrder.T (has_c f) (@Eprim_unop VarOrder.T (Uextr 2 2) (r 20533%num));
 @Snode VarOrder.T (align f) (mux (r (has_c f)) (eight 16) (eight 32));
 @Snode VarOrder.T (align32 f) (@Eprim_binop VarOrder.T (Bcomp Beq) (r (align f)) (eight 32));
 @Snode VarOrder.T (A.adjust f) (mux (r (align32 f)) (r (masked_epc f)) (r (ordinary f)))].
Lemma locations f : select (loc f) = ops f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (loc f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table loc.
Lemma included f st : List.In st (ops f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (loc f)).
 move=> i X0. exact (N.all_list_member _ _ _ _ (bounds f) X0).
Qed.
Definition required f:=[::masked_epc f].
Lemma valid f :
 let leaves := [::mask f] in
 let ids:=T.outputs leaves (A.path f) in
 let table:=T.infer (A.seed f) (A.path f) in
 T.ready leaves (A.path f) && all (fun x=>(x \in ids) && (TE.vtyp x table == Fuint 64)) (required f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma arm {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 TE.vtyp (mask f) te = Fuint 64 ->
 TE.vtyp (masked_epc f) te = Fuint 64.
Proof.
 move=> W. have [Ready Check]:=andP (valid f).
 have Nodes v e : List.In (@Snode VarOrder.T v e) (A.path f) -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> M. exact (proj1 (S.nodes snap _ _ (A.member f _ M))). }
 have Base:T.agrees [::mask f] te (A.seed f).
 { move=> x [<-|[]]. by rewrite /A.seed TE.vtyp_add_eq. }
 have Ag:=T.infer_sound te (A.path f) [::mask f] (A.seed f) Nodes Ready Base.
 have Equal v : List.In v (required f) -> TE.vtyp v te=Fuint 64.
 { move=> M. have [Av /eqP E]:=andP (N.all_list_member _ _ _ _ Check M).
   by rewrite (Ag v (T.available _ _ Av)) E. }
 apply Equal;by left.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem compressed f :
 TE.vtyp (mask f) te=Fuint 64 -> TE.vtyp (ordinary f) te=Fuint 64 ->
 extract 2 2 (Store.acc 20533%num s)=[::true] ->
 Store.acc (A.adjust f) s=low 64 (Store.acc (ordinary f) s).
Proof.
 move=> Width Ty Bit.
 have E0:=S.nodes snap _ _ (included f (@Snode VarOrder.T (has_c f) (@Eprim_unop VarOrder.T (Uextr 2 2) (r 20533%num))) ltac:(do 0 right;by left)).
 have E1:=S.nodes snap _ _ (included f (@Snode VarOrder.T (align f) (mux (r (has_c f)) (eight 16) (eight 32))) ltac:(do 1 right;by left)).
 have E2:=S.nodes snap _ _ (included f (@Snode VarOrder.T (align32 f) (@Eprim_binop VarOrder.T (Bcomp Beq) (r (align f)) (eight 32))) ltac:(do 2 right;by left)).
 have E3:=S.nodes snap _ _ (included f (@Snode VarOrder.T (A.adjust f) (mux (r (align32 f)) (r (masked_epc f)) (r (ordinary f)))) ltac:(do 3 right;by left)).
 have [_ V0]:=node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 change (Store.acc (has_c f) s=C.fit (Fuint 1) (extract 2 2 (Store.acc 20533%num s))) in V0.
 rewrite Bit in V0.
 have [_ V1]:=node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 unfold mux,r in V1. rewrite value_mux value_ref in V1.
 rewrite V0 in V1.
 have Ty1:TE.vtyp (align f) te=Fuint 8:=proj1 E1.
 have [_ V2]:=node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 rewrite value_binary in V2. cbn [L.type_of_fexpr r] in V2. rewrite Ty1 in V2.
 unfold r in V2. rewrite value_ref V1 in V2.
 have [_ V3]:=gate _ _ _ _ E3 Logic.eq_refl Logic.eq_refl (arm snap f Width) Ty.
 rewrite V3 V2. reflexivity.
Qed.
End Runtime.
Print Assumptions compressed.
End CSRPortIAlign.
