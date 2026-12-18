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
From NutFixed Require Import RFPortJointBits RFPortJointReportBit MemoryPayloadModeMask.
Module EventReplayAccess.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference ForwardNodes.CSRRead MemoryPayloadBlend MemoryPayloadDestination.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Local Notation bit:=RFJointReportBit.bit.
Local Notation good:=RFJointBits.good.
Definition marked i a:= ~~is_zero (extract i i a).
Definition allow (load:bool) mode status pte:=
 let flags:=extract 7 0 pte in let user:=marked 4 flags in
 let common:=(marked 0 flags && ~~((mode==from_nat 2 0) && ~~user)) &&
              ~~((mode==from_nat 2 1) && user && ~~marked 18 status) in
 if load then common && (marked 1 flags || (marked 19 status && marked 3 flags))
 else common && marked 2 flags.
Definition isload r:=decode r \in map decode ld.
Definition cmd (load:bool):=if load then num 1 [::true] else num 2 [::false;true].
Definition from_bit (b:bool):=@Ecast VarOrder.T AsUInt (num 1 [::b]).
Definition low_part r:=let p:=port r in let n:=off r in
 [&& hit (n 161%num) (atv (p 60%num)),hit (p 60%num) (atv (n 72%num)),
 hit (n 160%num) (atv (p 58%num)),hit (p 58%num) (atv (p 59%num)) &
 [&& hit (p 59%num) (RFJointBits.ext 7 0 (n 161%num)),
 hit (n 159%num) (atv 21061%num) & hit (n 158%num) (atv 21061%num)]].
Lemma table:all low_part (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma flags r:List.In r (st++ld) ->
 good te s (off r 160%num) 8 (extract 7 0 (Store.acc (off r 157%num) s)).
Proof.
 move=> In. have /andP[A /andP[B /andP[D /andP[E /andP[F _]]]]]:=N.all_list_member _ _ _ _ table In.
 have /andP[_ /andP[_ /andP[G H]]]:=N.all_list_member _ _ _ _ twins In.
 have [_ VA]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have [TB VB]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 have [_ VG]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 have [TH VH]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /atv !value_ref in VA VB VG VH.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in VA,VB,VG,VH,TB,TH.
 have Equal:Store.acc (off r 161%num) s=Store.acc (off r 157%num) s by rewrite VA VG TB TH VB VH.
 rewrite -Equal. exact (RFJointBits.alias snap _ _ _ _ D (RFJointBits.alias snap _ _ _ _ E
    (RFJointBits.raw snap _ _ _ _ F))).
Qed.
Lemma part x y i n b:hit x (RFJointBits.ext i i y) ->good te s y n b ->bit te s x (marked i b).
Proof.
 move=> H Y. have [T [E W]]:=RFJointBits.slice snap _ _ _ _ _ _ H Y.
 rewrite subnn in T W. split;first exact T. rewrite E /marked. move:W.
 case:(extract i i b)=>[|[] [|a tl]];try discriminate;reflexivity.
Qed.
Lemma small x y a:hit x (RFJointBits.ext 0 0 y) ->bit te s y a ->bit te s x a.
Proof.
 move=> H [T E]. have R:=part _ _ _ _ _ H (conj T (conj E Logic.eq_refl)).
 destruct a;exact R.
Qed.
Lemma both x y z a b:hit x (bin Band (atv y) (atv z)) ->
 bit te s y a ->bit te s z b ->bit te s x (a&&b).
Proof.
 move=> H [T V] [U W].
 have [P [Q _]]:=MemoryPayloadModeMask.mergeBand snap _ _ _ _ _ H (conj T (conj V Logic.eq_refl)) (conj U (conj W Logic.eq_refl)).
 destruct a,b;exact (conj P Q).
Qed.
Lemma either x y z a b:hit x (bin Bor (atv y) (atv z)) ->
 bit te s y a ->bit te s z b ->bit te s x (a||b).
Proof.
 move=> H [T V] [U W].
 have [P [Q _]]:=MemoryPayloadModeMask.mergeBor snap _ _ _ _ _ H (conj T (conj V Logic.eq_refl)) (conj U (conj W Logic.eq_refl)).
 destruct a,b;exact (conj P Q).
Qed.
Lemma no_fetch x y a:hit x (bin Band blank (atv y)) ->
 bit te s y a ->bit te s x false.
Proof.
 move=> H [T V]. have [P Q]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /blank /num /atv value_binary value_ref value_literal in Q.
 cbn [bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in P,Q.
 rewrite T in P Q. rewrite V in Q. destruct a;exact (conj P Q).
Qed.
Lemma pass x y a:hit x (bin Bor (atv y) blank) ->
 bit te s y a ->bit te s x a.
Proof.
 move=> H [T V]. have [P Q]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /blank /num /atv value_binary value_ref value_literal in Q.
 cbn [bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in P,Q.
 rewrite T in P Q. rewrite V in Q. destruct a;exact (conj P Q).
Qed.
Lemma eq_mode x y z b a:hit x (bin (Bcomp Beq) (atv y) (atv z)) ->
 hit z (from_bit b) ->good te s y 2 a ->bit te s x (a==[::b;false]).
Proof.
 move=> H L [T [V W]]. have [U E]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 have [P Q]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 change (TE.vtyp z te=Fuint 1) in P.
 have R:Store.acc z s=[::b] by destruct b;exact Q.
 rewrite /bin /atv value_binary !value_ref in E.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in U,E.
 rewrite T P in U E. rewrite V R in E. split;first exact U. rewrite E. move:W.
 clear V E. destruct b;case:a=>[|[] [|[] [|k tl]]];try discriminate;reflexivity.
Qed.
Lemma data x:hit x (bin (Bcomp Beq) blank blank) ->bit te s x true.
Proof. move=> H. exact (ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl). Qed.
Lemma matching x a b:hit x (bin (Bcomp Beq) (cmd a) (cmd b)) ->bit te s x (a==b).
Proof. move=> H. destruct a,b;exact (ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl). Qed.
End Current.
Print Assumptions flags.
Print Assumptions eq_mode.
End EventReplayAccess.
