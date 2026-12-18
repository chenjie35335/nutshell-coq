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
From NutFixed Require Import MemoryPayloadPhysical.
From NutFixed Require Import MemoryPayloadDestination.
Module MemoryPayloadLivePage.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend MemoryPayloadDestination.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition path r:=
 hit (port r 108%num) (bin (Bcomp Beq) (atv (off r 55%num)) (num 2 [::true;true])) &&
 hit (off r 33%num) (@Eprim_unop VarOrder.T Unot (atv (port r 108%num))).
Lemma routes:all path (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma valid r:List.In r (st++ld) -> success r s ->
 Store.acc (off r 55%num) s<>from_nat 2 3.
Proof.
 move=> In /and4P[_ On _ _] Eq.
 have /andP[A B]:=N.all_list_member _ _ _ _ routes In.
 have /andP[/andP[D _] _]:=N.all_list_member _ _ _ _ MemoryPayloadDestination.table In.
 have [Ty _]:=level snap r D.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref value_binary value_ref value_literal in V.
 cbn [bin num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T,V.
 rewrite Ty in T V. change (TE.vtyp (port r 108%num) te=Fuint 1) in T.
 have [_ W]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in W. rewrite T in W.
 change (Store.acc (off r 33%num) s=C.fit (Fuint 1) (invB (Store.acc (port r 108%num) s))) in W.
 rewrite /enabled W V Eq in On. discriminate On.
Qed.
End Runtime.
Print Assumptions valid.
End MemoryPayloadLivePage.
