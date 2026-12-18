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
From NutFixed Require Import MemoryPayloadHeight MemoryPayloadFlags MemoryPayloadOctet.
Module MemoryPayloadLeaves.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate MemoryPayloadPhysical MemoryPayloadFlags MemoryPayloadOctet.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition pass allow deny leaf c b a dst:=
 [&& hit c (gate (atv leaf) blank (num 1 [::true])),
 hit b (gate (atv deny) blank (atv c)),
 hit a (gate (atv allow) (atv b) blank) &
 hit dst (atv a)].
Definition path r:=let p:=shifted r in let n:=off r in
 [&& hit (n 178%num) (num 1 [::true]),
 pass (n 178%num) (n 181%num) (n 183%num) (p 154%num) (p 153%num) (p 152%num) (n 166%num) &
 pass (n 166%num) (n 169%num) (n 171%num) (p 134%num) (p 133%num) (p 132%num) (n 162%num)].
Lemma table:all path (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition through word:=~~bad (octet word) && ~~found (octet word).
Definition leaf word:=~~bad (octet word) && found (octet word).
Definition walk q0 q1 q2:=
 if leaf q0 then from_nat 2 2 else if through q0 then
  (if leaf q1 then from_nat 2 1 else if through q1 && leaf q2 then from_nat 2 0 else from_nat 2 3)
 else from_nat 2 3.
Definition advance s a d l:=[&&enabled s a,~~enabled s d & ~~enabled s l].
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma branch allow deny leaf c b a dst:pass allow deny leaf c b a dst ->
 enabled s dst=advance s allow deny leaf.
Proof.
 move=> /andP[D /andP[E /andP[G H]]].
 have [TC VC]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VC.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TC,VC.
 change (TE.vtyp c te=Fuint 1) in TC.
 have [TB VB]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VB.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TB,VB.
 rewrite TC in TB VB.
 change (TE.vtyp b te=Fuint 1) in TB.
 have [TA VA]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VA.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TA,VA.
 rewrite TB in TA VA.
 change (TE.vtyp a te=Fuint 1) in TA.
 have [TO VO]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VO.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TO,VO.
 rewrite TA in TO VO.
 change (TE.vtyp dst te=Fuint 1) in TO.
 rewrite /advance /enabled VO VA VB VC.
 by case:(is_zero (Store.acc allow s));case:(is_zero (Store.acc deny s));case:(is_zero (Store.acc leaf s)).
Qed.
Theorem actual r:List.In r (st++ld) ->
 Store.acc (off r 55%num) s=walk (Store.acc 11608%num s) (Store.acc 11607%num s) (Store.acc 11606%num s).
Proof.
 move=> In.
 have /andP[A /andP[B D]]:=N.all_list_member _ _ _ _ table In.
 have [_ VA]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have Top:enabled s (off r 178%num)=true by rewrite /enabled VA.
 have Mid:=branch _ _ _ _ _ _ _ B.
 have Last:=branch _ _ _ _ _ _ _ D.
 have /andP[X /andP[Y Z]]:=N.all_list_member _ _ _ _ MemoryPayloadFlags.table In.
 have [BX FX]:=decoded snap _ _ _ _ _ _ X.
 have [BY FY]:=decoded snap _ _ _ _ _ _ Y.
 have [BZ FZ]:=decoded snap _ _ _ _ _ _ Z.
 have [Q2 [Q1 Q0]]:=MemoryPayloadOctet.actual snap r In.
 rewrite (MemoryPayloadHeight.actual snap r In) /MemoryPayloadHeight.observed /kept Last /advance Mid /advance Top.
 rewrite BX FX BY FY BZ FZ Q2 Q1 Q0 /walk /through /leaf.
 by case:(bad (octet (Store.acc 11608%num s)));case:(found (octet (Store.acc 11608%num s)));
    case:(bad (octet (Store.acc 11607%num s)));case:(found (octet (Store.acc 11607%num s)));
    case:(bad (octet (Store.acc 11606%num s)));case:(found (octet (Store.acc 11606%num s))).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadLeaves.
