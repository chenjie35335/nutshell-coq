From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointBits RFPortJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortJointWBPrime RFPortJointWBSelector RFPortJointWBPins RFPortJointWBBus.
From NutFixed Require Import RFPortJointWBArms.
Module RFJointWBZero.
Import RFJointWBArms RFJointWBSelector.
Definition full (s:Store.t):=extract 11 7 (Store.acc 83858%num s).
Definition high:=RFJointWBPrime.src true.
Definition bottom:=RFJointWBPrime.src false.
Lemma tags0:all (ok 0) guards.
Proof. vm_compute;reflexivity. Qed.
Lemma check0 f h l:V.check_value_target 85731%num (zeros 5)
 (V.run_value_flow (RFJointWBBus.seed 0 f h l) RFJointWBBus.joins).
Proof. reflexivity. Qed.
Local Opaque RFJointWBSelector.caps V.run_value_flow V.check_value_target.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary RFJointWBPins.cone.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma generic k:all (ok k) guards -> Store.acc 85771%num s=from_nat 4 k ->
 forall x i,List.In (x,i) guards -> enabled s x=(k==i).
Proof.
 move=> K Eq x i G. have Facts:V.frontier_facts te s (seed k).
 { constructor;first exact (conj (selector snap) Eq). constructor. }
 have H:=N.all_list_member _ _ _ _ K G.
 unfold ok in H. cbn [fst snd] in H.
 have Out:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ keys) H.
 change (Store.acc x s=[::k==i]) in Out.
 rewrite /enabled Out. by case:(k==i).
Qed.
Lemma ctl: Store.acc 85771%num s=from_nat 4 0 ->
 forall x i,List.In (x,i) guards -> enabled s x=(0==i).
Proof.
 exact (generic 0 tags0).
Qed.
Let k:=0.
Hypothesis Selector:Store.acc 85771%num s=from_nat 4 k.
Lemma arm85756:TE.vtyp 85756%num te=Fuint 1 /\ Store.acc 85756%num s=(zeros 1).
Proof.
 have E:=ctl Selector 85770%num 0 ltac:(unfold RFJointWBSelector.guards;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85756)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85756%num s=C.fit (Fuint 1) (if enabled s 85770%num then zeros 1 else zeros 1)) in B.
 rewrite B E. by case:(k==0).
Qed.
Lemma arm85755:TE.vtyp 85755%num te=Fuint 5 /\ Store.acc 85755%num s=(zeros 5).
Proof.
 have E:=ctl Selector 85769%num 3 ltac:(unfold RFJointWBSelector.guards;do 1 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85755)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85736) in A,B. split;first exact A.
 change (Store.acc 85755%num s=C.fit (Fuint 5) (if enabled s 85769%num then zext 0 (Store.acc 85736%num s) else zeros 5)) in B.
 rewrite B E zext0.
 reflexivity.
Qed.
Lemma arm85753:TE.vtyp 85753%num te=Fuint 5 /\ Store.acc 85753%num s=(zeros 5).
Proof.
 have E:=ctl Selector 85768%num 1 ltac:(unfold RFJointWBSelector.guards;do 2 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85753)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85733) in A,B. split;first exact A.
 change (Store.acc 85753%num s=C.fit (Fuint 5) (if enabled s 85768%num then zext 0 (Store.acc 85733%num s) else zeros 5)) in B.
 rewrite B E zext0.
 reflexivity.
Qed.
Lemma arm85751:TE.vtyp 85751%num te=Fuint 5 /\ Store.acc 85751%num s=(if k==2 then full s else zeros 5).
Proof.
 have E:=ctl Selector 85767%num 2 ltac:(unfold RFJointWBSelector.guards;do 3 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85751)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85730) in A,B. split;first exact A.
 change (Store.acc 85751%num s=C.fit (Fuint 5) (if enabled s 85767%num then zext 0 (Store.acc 85730%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ RFJointWBPins.base.
 rewrite Eq. case:(k==2);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85749:TE.vtyp 85749%num te=Fuint 5 /\ Store.acc 85749%num s=(if k==4 then full s else zeros 5).
Proof.
 have E:=ctl Selector 85766%num 4 ltac:(unfold RFJointWBSelector.guards;do 4 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85749)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85765) in A,B. split;first exact A.
 change (Store.acc 85749%num s=C.fit (Fuint 5) (if enabled s 85766%num then zext 0 (Store.acc 85765%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ full2.
 rewrite Eq. case:(k==4);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85747:TE.vtyp 85747%num te=Fuint 5 /\ Store.acc 85747%num s=(zeros 5).
Proof.
 have E:=ctl Selector 85764%num 5 ltac:(unfold RFJointWBSelector.guards;do 5 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85747)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85763) in A,B. split;first exact A.
 change (Store.acc 85747%num s=C.fit (Fuint 5) (if enabled s 85764%num then zext 0 (Store.acc 85763%num s) else zeros 5)) in B.
 rewrite B E zext0.
 reflexivity.
Qed.
Lemma arm85745:TE.vtyp 85745%num te=Fuint 4 /\ Store.acc 85745%num s=(if k==6 then high s++[::true] else zeros 4).
Proof.
 have E:=ctl Selector 85762%num 6 ltac:(unfold RFJointWBSelector.guards;do 6 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85745)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85761) in A,B. split;first exact A.
 change (Store.acc 85745%num s=C.fit (Fuint 4) (if enabled s 85762%num then zext 0 (Store.acc 85761%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==6);last reflexivity.
 have P:=RFJointWBPrime.mapped snap true.
 change (Store.acc 85761%num s=high s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /high /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85743:TE.vtyp 85743%num te=Fuint 4 /\ Store.acc 85743%num s=(if k==7 then bottom s++[::true] else zeros 4).
Proof.
 have E:=ctl Selector 85760%num 7 ltac:(unfold RFJointWBSelector.guards;do 7 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85743)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed snap _ _ t85759) in A,B. split;first exact A.
 change (Store.acc 85743%num s=C.fit (Fuint 4) (if enabled s 85760%num then zext 0 (Store.acc 85759%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==7);last reflexivity.
 have P:=RFJointWBPrime.mapped snap false.
 change (Store.acc 85759%num s=bottom s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /bottom /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85741:TE.vtyp 85741%num te=Fuint 1 /\ Store.acc 85741%num s=([::k==8]).
Proof.
 have E:=ctl Selector 85758%num 8 ltac:(unfold RFJointWBSelector.guards;do 8 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85741)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85741%num s=C.fit (Fuint 1) (if enabled s 85758%num then [::true] else zeros 1)) in B.
 rewrite B E. by case:(k==8).
Qed.
Lemma arm85739:TE.vtyp 85739%num te=Fuint 2 /\ Store.acc 85739%num s=([::false;k==9]).
Proof.
 have E:=ctl Selector 85757%num 9 ltac:(unfold RFJointWBSelector.guards;do 9 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85739)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85739%num s=C.fit (Fuint 2) (if enabled s 85757%num then [::false;true] else zeros 2)) in B.
 rewrite B E. by case:(k==9).
Qed.

Lemma leaves:V.frontier_facts te s (RFJointWBBus.seed k (full s) (high s) (bottom s)).
Proof.
   constructor;first exact arm85756.
   constructor;first exact arm85755.
   constructor;first exact arm85753.
   constructor;first exact arm85751.
   constructor;first exact arm85749.
   constructor;first exact arm85747.
   constructor;first exact arm85745.
   constructor;first exact arm85743.
   constructor;first exact arm85741.
   constructor;first exact arm85739.
   constructor.
Qed.
Theorem actual:Store.acc 85731%num s=zeros 5.
Proof.
 exact (V.checked_value_target_sound (RFJointWBBus.seed 0 (full s) (high s) (bottom s)) RFJointWBBus.joins 85731%num (zeros 5) choices phase [::] te s leaves (equations snap _ RFJointWBBus.valid) (check0 _ _ _)).
Qed.
End Run.
Print Assumptions actual.
End RFJointWBZero.
