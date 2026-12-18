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
Module MemoryPayloadCandidate.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadPhysical MemoryPayloadDestination MemoryPayloadRepack.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition route source via x raw allow deny leaf c b a dst:=
 [&& hit via (atv source), hit x (atv via),
 hit c (gate (atv leaf) (atv raw) blank),
 hit b (gate (atv deny) blank (atv c)),
 hit a (gate (atv allow) (atv b) blank) &
 hit dst (atv a)].
Definition tree r:=let p:=port r in let n:=off r in
 [&& route 11606%num 70834%num (p 77%num) (p 70%num) (n 162%num) (p 69%num) (p 71%num)
    (p 68%num) (p 67%num) (p 66%num) (p 65%num),
 route 11607%num 70855%num (p 91%num) (p 85%num) (n 166%num) (n 169%num) (n 171%num)
    (p 84%num) (p 83%num) (p 82%num) (p 64%num) &
 route 11608%num 70874%num (p 104%num) (p 98%num) (n 178%num) (n 181%num) (n 183%num)
    (p 97%num) (p 96%num) (p 95%num) (p 62%num)].
Lemma table:all tree (st++ld).
Proof. vm_compute;reflexivity. Qed.
Lemma words:
 [&& check_wire S.table S.base 11606%num 64,check_wire S.table S.base 11607%num 64 &
     check_wire S.table S.base 11608%num 64].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition kept s allow deny leaf:= [&&enabled s allow,~~enabled s deny & enabled s leaf].
Definition choose s allow deny leaf word:=if kept s allow deny leaf then C.fit (Fuint 64) word else zeros 64.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma gated source via x raw allow deny leaf c b a dst:
 route source via x raw allow deny leaf c b a dst ->
 check_wire S.table S.base source 64 ->
 (size (Store.acc x s)=64 -> TE.vtyp raw te=Fuint 64 /\ Store.acc raw s=Store.acc x s) ->
 TE.vtyp dst te=Fuint 64 /\ Store.acc dst s=choose s allow deny leaf (Store.acc source s).
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G H]]]]] W Pack.
 have TS:=wire snap _ _ W.
 have [TV VV]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VV.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TV,VV.
 rewrite TS in TV VV.
 have [TX VX]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VX.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TX,VX.
 rewrite TV in TX VX.
 have [TR VR]:=Pack ltac:(by rewrite VX fit_uint_low size_low).
 have [TC VC]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VC.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TC,VC.
 rewrite TR in TC VC.
 change (TE.vtyp c te=Fuint 64) in TC.
 have [TB VB]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VB.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TB,VB.
 rewrite TC in TB VB.
 change (TE.vtyp b te=Fuint 64) in TB.
 have [TA VA]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VA.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TA,VA.
 rewrite TB in TA VA.
 change (TE.vtyp a te=Fuint 64) in TA.
 have [TO VO]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VO.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TO,VO.
 rewrite TA in TO VO.
 change (TE.vtyp dst te=Fuint 64) in TO.
 split;first exact TO.
 rewrite /choose /kept /enabled VO VA VB VC VR VX VV.
 case:(is_zero (Store.acc allow s));case:(is_zero (Store.acc deny s));case:(is_zero (Store.acc leaf s));
    try reflexivity.
 change (C.fit (Fuint 64) (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64)
   (zext 0 (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc source s)))))))))=
   C.fit (Fuint 64) (Store.acc source s)).
 by rewrite !zext0 !fit_idempotent.
Qed.
End Runtime.
Print Assumptions gated.
End MemoryPayloadCandidate.
