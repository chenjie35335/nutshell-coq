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
From NutFixed Require Import RFPortJointBits RFPortJointReportBit.
Module EventReplaySuperpage.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference ForwardNodes.CSRRead MemoryPayloadBlend MemoryPayloadDestination.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition checks r:=let n:=off r in let p:=port r in
 [&& hit (n 18%num) (num 1 [::true]),hit (n 45%num) (bin (Bcomp Bneq) (atv (p 4%num)) blank),
 hit (p 4%num) (bin Band (atv (p 6%num)) (atv (p 5%num))),
 hit (p 5%num) (atv (p 7%num)),hit (p 7%num) (RFJointBits.ext 53 10 (n 157%num)) &
 pattern (n 55%num) (p 10%num) (p 12%num) (p 13%num) (p 11%num) (p 9%num) (p 6%num)].
Lemma table:all checks (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition misaligned h pte:=
 let blocked:=MemoryPayloadPhysical.op 44 Band 44 44 (mask h) (extract 53 10 pte) in
 ~~is_zero (MemoryPayloadPhysical.op 1 (Bcomp Bneq) 44 1 blocked [::false]).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual r:List.In r (st++ld) ->
 enabled s (off r 18%num)=true /\
 enabled s (off r 45%num)=misaligned (Store.acc (off r 55%num) s) (Store.acc (off r 157%num) s).
Proof.
 move=> In. have /andP[A /andP[B /andP[D /andP[E /andP[F G]]]]]:=N.all_list_member _ _ _ _ table In.
 have /andP[/andP[Depth _] _]:=N.all_list_member _ _ _ _ MemoryPayloadDestination.table In.
 have [Ty W]:=level snap r Depth.
 have [TM VM]:=evaluated snap _ _ _ _ _ _ _ G Ty W.
 have [TP [VP _]]:=RFJointBits.alias snap _ _ _ _ E (RFJointBits.raw snap _ _ _ _ F).
 change (TE.vtyp (port r 5%num) te=Fuint 44) in TP.
 have [TD VD]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /bin /atv value_binary !value_ref in VD.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TD,VD.
 rewrite TM TP in TD VD. rewrite VM VP in VD.
 change (TE.vtyp (port r 4%num) te=Fuint 44) in TD.
 have [_ VB]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /blank /num /atv value_binary value_ref value_literal in VB.
 cbn [LoFirrtl.type_of_fexpr] in VB. rewrite TD VD in VB.
 have [_ Const]:=RFJointReportBit.source snap _ true A.
 rewrite /enabled Const VB. split;reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplaySuperpage.
