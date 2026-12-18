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
Module MemoryPayloadPick.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadPhysical MemoryPayloadDestination MemoryPayloadRepack MemoryPayloadCandidate.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition mux r:=let p:=port r in let n:=off r in let h:=atv (n 55%num) in
 [&& hit (p 63%num) (@Evalidif VarOrder.T (bin (Bcomp Beq) blank h) (atv (p 65%num))),
 hit (p 61%num) (gate (bin (Bcomp Beq) (num 1 [::true]) h) (atv (p 64%num)) (atv (p 63%num))) &
 hit (n 72%num) (gate (bin (Bcomp Beq) (num 2 [::false;true]) h) (atv (p 62%num)) (atv (p 61%num)))].
Lemma table:all mux (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition picked h (a b c:bits):=if h==from_nat 2 2 then c else if h==from_nat 2 1 then b else a.
Definition entry r s q2 q1 q0:=let p:=port r in let n:=off r in
 picked (Store.acc (n 55%num) s)
 (choose s (n 162%num) (p 69%num) (p 71%num) q2)
 (choose s (n 166%num) (n 169%num) (n 171%num) q1)
 (choose s (n 178%num) (n 181%num) (n 183%num) q0).
Lemma chosen s a b c word:C.fit (Fuint 64) (choose s a b c word)=choose s a b c word.
Proof. rewrite /choose. case:(kept _ _ _ _);first by rewrite fit_idempotent. reflexivity. Qed.
Lemma two (h:bits):size h = 2 -> h<>from_nat 2 3 ->
 h=[::true;false] \/ h=[::false;true] \/ h=[::false;false].
Proof.
 case:h=>[|[|][|[|][|u tail]]];try discriminate.
 - move=> _ Bad. exfalso. exact (Bad Logic.eq_refl).
 - by left.
 - by right;left.
 by right;right.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selected r:List.In r (st++ld) ->
 Store.acc (off r 55%num) s<>from_nat 2 3 ->
 TE.vtyp (off r 72%num) te=Fuint 64 /\ Store.acc (off r 72%num) s=
 entry r s (Store.acc 11606%num s) (Store.acc 11607%num s) (Store.acc 11608%num s).
Proof.
 move=> In Valid.
 have /andP[/andP[D _] _]:=N.all_list_member _ _ _ _ MemoryPayloadDestination.table In.
 have [TH Width]:=MemoryPayloadDestination.level snap _ D.
 have /andP[P /andP[Q R0]]:=N.all_list_member _ _ _ _ MemoryPayloadRepack.table In.
 have /andP[A /andP[B C0]]:=N.all_list_member _ _ _ _ MemoryPayloadCandidate.table In.
 have /andP[X /andP[Y Z]]:=MemoryPayloadCandidate.words.
 have [T0 V0]:=gated snap _ _ _ _ _ _ _ _ _ _ _ A X (joined snap _ _ _ _ _ _ _ _ _ _ _ _ P).
 have [T1 V1]:=gated snap _ _ _ _ _ _ _ _ _ _ _ B Y (joined snap _ _ _ _ _ _ _ _ _ _ _ _ Q).
 have [T2 V2]:=gated snap _ _ _ _ _ _ _ _ _ _ _ C0 Z (joined snap _ _ _ _ _ _ _ _ _ _ _ _ R0).
 have /andP[J /andP[K L]]:=N.all_list_member _ _ _ _ table In.
 have [TJ [word [Eval Eq]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ J).
 cbn [LoFirrtl.type_of_fexpr ForwardNodes.CSRRead.ref] in TJ,Eq. rewrite T0 in TJ Eq.
 have [TK VK]:=ForwardNodes.CSRRead.read snap _ _ K Logic.eq_refl.
 rewrite /gate /bin /ForwardNodes.CSRRead.ref value_mux LoExpressionFacts.value_binary !value_ref !value_literal in VK.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TK,VK.
 rewrite T1 TJ in TK VK. rewrite TH in VK.
 change (TE.vtyp (port r 61%num) te=Fuint 64) in TK.
 have [TL VL]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /gate /bin /ForwardNodes.CSRRead.ref value_mux LoExpressionFacts.value_binary !value_ref !value_literal in VL.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TL,VL.
 rewrite T2 TK in TL VL. rewrite TH in VL.
 split;first exact TL.
 cbn [F.formal_value F.formal_value_at LoFirrtl.type_of_fexpr ForwardNodes.CSRRead.ref bin blank num] in Eval.
 rewrite TH in Eval.
 rewrite /entry VL VK V2 V1 Eq.
 have [H|[H|H]]:=two _ Width Valid;rewrite H in Eval |- *.
 - change (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0
      (choose s (off r 166%num) (off r 169%num) (off r 171%num) (Store.acc 11607%num s)))))=
      choose s (off r 166%num) (off r 169%num) (off r 171%num) (Store.acc 11607%num s)).
   by rewrite !zext0 !chosen.
 - change (C.fit (Fuint 64) (zext 0
      (choose s (off r 178%num) (off r 181%num) (off r 183%num) (Store.acc 11608%num s)))=
      choose s (off r 178%num) (off r 181%num) (off r 183%num) (Store.acc 11608%num s)).
   by rewrite zext0 chosen.
 change (Some (Store.acc (port r 65%num) s)=Some word) in Eval.
 rewrite -(Some_inj Eval) V0.
 change (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64)
   (choose s (off r 162%num) (port r 69%num) (port r 71%num) (Store.acc 11606%num s))))))=
   choose s (off r 162%num) (port r 69%num) (port r 71%num) (Store.acc 11606%num s)).
 by rewrite !zext0 !chosen.
Qed.
Definition valid x:=~~is_zero (extract 0 0 (extract 7 0 x)).
Lemma live r st q2 q1 q0:
 valid (entry r st q2 q1 q0) ->
 entry r st q2 q1 q0=C.fit (Fuint 64) (picked (Store.acc (off r 55%num) st) q2 q1 q0).
Proof.
 rewrite /entry /picked /choose.
 case:(Store.acc (off r 55%num) st==from_nat 2 2).
 - by case:(kept _ _ _ _).
 case:(Store.acc (off r 55%num) st==from_nat 2 1);by case:(kept _ _ _ _).
Qed.
Theorem consumed r:List.In r (st++ld) ->
 Store.acc (off r 55%num) s<>from_nat 2 3 ->
 valid (Store.acc (off r 157%num) s) ->
 Store.acc (off r 157%num) s=C.fit (Fuint 64) (picked (Store.acc (off r 55%num) s)
   (Store.acc 11606%num s) (Store.acc 11607%num s) (Store.acc 11608%num s)).
Proof.
 move=> In OK.
 have [TY Eq]:=selected r In OK.
 have /andP[_ /andP[_ /andP[D E]]]:=N.all_list_member _ _ _ _ twins In.
 have [_ VD]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 have [TE VE]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref !value_ref in VD VE.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in VD,VE,TE.
 rewrite TY in TE VE.
 rewrite VD TE VE Eq fit_idempotent.
 have Normal:forall q2 q1 q0,C.fit (Fuint 64) (entry r s q2 q1 q0)=entry r s q2 q1 q0.
 { move=> q2 q1 q0. rewrite /entry /picked.
   case:(Store.acc (off r 55%num) s==from_nat 2 2);first exact (chosen _ _ _ _ _).
   case:(Store.acc (off r 55%num) s==from_nat 2 1);exact (chosen _ _ _ _ _). }
 rewrite Normal. exact (live _ _ _ _ _).
Qed.
End Runtime.
Print Assumptions consumed.
End MemoryPayloadPick.
