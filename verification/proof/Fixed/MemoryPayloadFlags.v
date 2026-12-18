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
From NutFixed Require Import MemoryPayloadBlend.
From NutFixed Require Import MemoryPayloadPhysical MemoryPayloadDestination.
From NutFixed Require Import MemoryPayloadRepack.
From NutFixed Require Import MemoryPayloadCandidate.
Module MemoryPayloadFlags.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate MemoryPayloadPhysical.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition bump r i:=if translated r==62688%num then
 BinNat.N.add i (if BinNat.N.leb 152%num i then 2%num else if BinNat.N.leb 132%num i then 1%num else 0%num)
 else i.
Definition shifted r i:=port r (bump r i).
Definition check x k j source deny leaf:=
 let p:=fun i=>shifted x (BinNat.N.add k i) in
 [&& hit (p 0%num) (atv (p 2%num)),hit (p 1%num) (atv (p 8%num)),
 hit (p 2%num) (cut 3 3 j), hit (p 3%num) (bin Band (atv (p 6%num)) (atv (p 5%num))),
 hit (p 4%num) (bin (Bcomp Beq) (atv (p 9%num)) blank),hit (p 5%num) (atv (p 7%num)),
 hit (p 6%num) (bin (Bcomp Beq) (atv (p 1%num)) blank),hit (p 7%num) (cut 2 2 j),
 hit (p 8%num) (cut 1 1 j),hit (p 9%num) (atv (p 10%num)),hit (p 10%num) (cut 0 0 j),
 hit (p 11%num) (cut 7 0 source),
 hit deny (bin Bor (atv (p 4%num)) (atv (p 3%num))) &
 hit leaf (bin Bor (atv (p 1%num)) (atv (p 0%num)))].
Definition shape r:=let p:=port r in let n:=off r in
 [&& check r 120%num (n 164%num) (p 77%num) (p 69%num) (p 71%num),
 check r 140%num (n 176%num) (p 91%num) (n 169%num) (n 171%num) &
 check r 158%num (n 188%num) (p 104%num) (n 181%num) (n 183%num)].
Lemma table:all shape (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition flag i word:=~~is_zero (extract i i word).
Definition bad word:=~~flag 0 word || (~~flag 1 word && flag 2 word).
Definition found word:=flag 1 word || flag 3 word.
Lemma singleton b:size b = 1 -> b=[::~~is_zero b].
Proof. by case:b=>[|[|][|u t]]. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma decoded x k j source deny leaf:check x k j source deny leaf ->
 enabled s deny=bad (Store.acc j s) /\ enabled s leaf=found (Store.acc j s).
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L /andP[M /andP[_ /andP[P Q]]]]]]]]]]]]].
 have [T2 V2]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T2,V2.
 change (TE.vtyp (shifted x (BinNat.N.add k 2%num)) te=Fuint 1) in T2.
 change (Store.acc (shifted x (BinNat.N.add k 2%num)) s=C.fit (Fuint 1) (extract 3 3 (Store.acc j s))) in V2.
 rewrite (singleton _ (size_extract 3 3 _)) in V2.
 have [T7 V7]:=ForwardNodes.CSRRead.read snap _ _ J Logic.eq_refl.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T7,V7.
 change (TE.vtyp (shifted x (BinNat.N.add k 7%num)) te=Fuint 1) in T7.
 change (Store.acc (shifted x (BinNat.N.add k 7%num)) s=C.fit (Fuint 1) (extract 2 2 (Store.acc j s))) in V7.
 rewrite (singleton _ (size_extract 2 2 _)) in V7.
 have [T8 V8]:=ForwardNodes.CSRRead.read snap _ _ K Logic.eq_refl.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T8,V8.
 change (TE.vtyp (shifted x (BinNat.N.add k 8%num)) te=Fuint 1) in T8.
 change (Store.acc (shifted x (BinNat.N.add k 8%num)) s=C.fit (Fuint 1) (extract 1 1 (Store.acc j s))) in V8.
 rewrite (singleton _ (size_extract 1 1 _)) in V8.
 have [T10 V10]:=ForwardNodes.CSRRead.read snap _ _ M Logic.eq_refl.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T10,V10.
 change (TE.vtyp (shifted x (BinNat.N.add k 10%num)) te=Fuint 1) in T10.
 change (Store.acc (shifted x (BinNat.N.add k 10%num)) s=C.fit (Fuint 1) (extract 0 0 (Store.acc j s))) in V10.
 rewrite (singleton _ (size_extract 0 0 _)) in V10.
 have [T0 V0]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V0.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T0,V0.
 rewrite T2 in T0 V0.
 change (TE.vtyp (shifted x (BinNat.N.add k 0%num)) te=Fuint 1) in T0.
 have [T1 V1]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V1.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T1,V1.
 rewrite T8 in T1 V1.
 change (TE.vtyp (shifted x (BinNat.N.add k 1%num)) te=Fuint 1) in T1.
 have [T5 V5]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V5.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T5,V5.
 rewrite T7 in T5 V5.
 change (TE.vtyp (shifted x (BinNat.N.add k 5%num)) te=Fuint 1) in T5.
 have [T9 V9]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V9.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T9,V9.
 rewrite T10 in T9 V9.
 change (TE.vtyp (shifted x (BinNat.N.add k 9%num)) te=Fuint 1) in T9.
 have [T4 V4]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V4.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T4,V4.
 rewrite T9 in V4.
 change (TE.vtyp (shifted x (BinNat.N.add k 4%num)) te=Fuint 1) in T4.
 have [T6 V6]:=ForwardNodes.CSRRead.read snap _ _ I Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V6.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T6,V6.
 rewrite T1 in V6.
 change (TE.vtyp (shifted x (BinNat.N.add k 6%num)) te=Fuint 1) in T6.
 have [T3 V3]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref  in V3.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T3,V3.
 rewrite T6 T5 in T3 V3.
 change (TE.vtyp (shifted x (BinNat.N.add k 3%num)) te=Fuint 1) in T3.
 have [T12 V12]:=ForwardNodes.CSRRead.read snap _ _ P Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref  in V12.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T12,V12.
 rewrite T4 T3 in T12 V12.
 change (TE.vtyp deny te=Fuint 1) in T12.
 have [T13 V13]:=ForwardNodes.CSRRead.read snap _ _ Q Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref  in V13.
 cbn [bin cut blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T13,V13.
 rewrite T1 T0 in T13 V13.
 change (TE.vtyp leaf te=Fuint 1) in T13.
 rewrite /enabled /bad /found /flag V12 V13 V3 V4 V6 V9 V5 V1 V0 V2 V7 V8 V10.
 by case:(is_zero (extract 0 0 _));case:(is_zero (extract 1 1 _));
    case:(is_zero (extract 2 2 _));case:(is_zero (extract 3 3 _)).
Qed.
End Runtime.
Print Assumptions decoded.
End MemoryPayloadFlags.
