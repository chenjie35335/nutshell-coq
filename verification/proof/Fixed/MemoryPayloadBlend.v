From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
From NutFixed Require Import ForwardNodes MemoryPayloadAddress.
Module MemoryPayloadBlend.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference.
Local Notation hit:=ForwardNodes.CSRRead.hit.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition mask (l:bits) :=
 if l==from_nat 2 2 then ones 18 ++ zeros 26 else
 if l==from_nat 2 1 then ones 9 ++ zeros 35 else zeros 44.
Definition pattern h a b c d e f:=
 [&& hit a (bin (Bcomp Beq) blank (atv h)),
     hit b (bin (Bcomp Beq) (num 1 [::true]) (atv h)),
     hit c (bin (Bcomp Beq) (num 2 [::false;true]) (atv h)),
     hit d (gate (atv c) (num 18 (ones 18)) (num 44 (zeros 44))),
     hit e (gate (atv b) (num 9 (ones 9)) (atv d)) &
     hit f (gate (atv a) blank (atv e))].
Definition off r k:=BinNat.N.add (translated r) k.
Definition both r:=
 let n:=off r in pattern (n 55%num) (n 54%num) (n 57%num) (n 58%num) (n 56%num) (n 53%num) (n 52%num) &&
 pattern (n 55%num) (n 63%num) (n 65%num) (n 66%num) (n 64%num) (n 62%num) (n 61%num).
Lemma table:all both (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma evaluated h a b c d e f:pattern h a b c d e f ->
 TE.vtyp h te=Fuint 2 -> size (Store.acc h s) = 2 ->
 TE.vtyp f te=Fuint 44 /\ Store.acc f s=mask (Store.acc h s).
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G H]]]]] Ty Width.
 have [Ta Va]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in Va.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Ta,Va.
 rewrite Ty in Va.
 change (TE.vtyp a te=Fuint 1) in Ta.
 have [Tb Vb]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in Vb.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Tb,Vb.
 rewrite Ty in Vb.
 change (TE.vtyp b te=Fuint 1) in Tb.
 have [Tc Vc]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in Vc.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Tc,Vc.
 rewrite Ty in Vc.
 change (TE.vtyp c te=Fuint 1) in Tc.
 have [Td Vd]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in Vd.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Td,Vd.
 change (TE.vtyp d te=Fuint 44) in Td.
 have [Te Ve]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in Ve.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Te,Ve.
 rewrite Td in Te Ve.
 change (TE.vtyp e te=Fuint 44) in Te.
 have [Tf Vf]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in Vf.
 cbn [bin gate ForwardNodes.CSRRead.ref blank num LoFirrtl.type_of_fexpr] in Tf,Vf.
 rewrite Te in Tf Vf.
 change (TE.vtyp f te=Fuint 44) in Tf.
 split;first exact Tf.
 rewrite Vf Ve Vd Va Vb Vc. move:Width.
 by case:(Store.acc h s)=>[|[|][|[|][|u tail]]].
Qed.
End Runtime.
Print Assumptions evaluated.
End MemoryPayloadBlend.
