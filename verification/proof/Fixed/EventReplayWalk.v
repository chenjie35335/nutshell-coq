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
From NutFixed Require Import MemoryPayloadLivePage.
Module EventReplayWalk.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend MemoryPayloadDestination.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition accepts r s h:=let n:=off r in
 [&& enabled s (n 18%num),h!=from_nat 2 3,enabled s (n 39%num) & ~~enabled s (n 45%num)].
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma found r:List.In r (st++ld) ->
 enabled s (off r 33%num)=(Store.acc (off r 55%num) s!=from_nat 2 3).
Proof.
 move=> In.
 have /andP[A B]:=N.all_list_member _ _ _ _ MemoryPayloadLivePage.routes In.
 have /andP[/andP[D _] _]:=N.all_list_member _ _ _ _ MemoryPayloadDestination.table In.
 have [Ty Width]:=level snap r D.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref value_binary value_ref value_literal in V.
 cbn [bin num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T,V.
 rewrite Ty in T V. change (TE.vtyp (port r 108%num) te=Fuint 1) in T.
 have [_ W]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in W. rewrite T in W.
 change (Store.acc (off r 33%num) s=C.fit (Fuint 1) (invB (Store.acc (port r 108%num) s))) in W.
 rewrite /enabled W V. move:Width.
 case:(Store.acc (off r 55%num) s)=>[|[] [|[] [|a tl]]];try discriminate;reflexivity.
Qed.
Theorem actual r h:List.In r (st++ld) -> Store.acc (off r 55%num) s=h ->
 success r s=accepts r s h.
Proof. move=> In H. rewrite /success /accepts (found r In) H. reflexivity. Qed.
End Runtime.
Print Assumptions actual.
End EventReplayWalk.
