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
From NutFixed Require Import RFPortJointWBPrime RFPortJointCMRightSelector RFPortJointWBPins RFPortJointCMRightBus.
Module RFJointCMRightArms.
Definition full (s:Store.t):=extract 11 7 (Store.acc 83858%num s).
Definition high:=RFJointWBPrime.src true.
Definition bottom:=RFJointWBPrime.src false.
Definition second (s:Store.t):=extract 6 2 (Store.acc 83858%num s).
Lemma r85763:check_node dictionary lo_module_0_stmt_11212.
Proof. vm_compute;reflexivity. Qed.
Definition payload s k:=RFJointCMRightBus.result k (full s) (high s) (bottom s) (second s).
Lemma m85789:check_node dictionary lo_module_0_stmt_11305.
Proof. vm_compute;reflexivity. Qed.
Lemma m85788:check_node dictionary lo_module_0_stmt_11306.
Proof. vm_compute;reflexivity. Qed.
Lemma t85736:check_type_targets [::85736%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85786:check_node dictionary lo_module_0_stmt_11307.
Proof. vm_compute;reflexivity. Qed.
Lemma t85733:check_type_targets [::85733%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85784:check_node dictionary lo_module_0_stmt_11308.
Proof. vm_compute;reflexivity. Qed.
Lemma t85730:check_type_targets [::85730%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85782:check_node dictionary lo_module_0_stmt_11309.
Proof. vm_compute;reflexivity. Qed.
Lemma t85765:check_type_targets [::85765%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85780:check_node dictionary lo_module_0_stmt_11310.
Proof. vm_compute;reflexivity. Qed.
Lemma t85763:check_type_targets [::85763%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85778:check_node dictionary lo_module_0_stmt_11311.
Proof. vm_compute;reflexivity. Qed.
Lemma t85761:check_type_targets [::85761%num] (Fuint 4) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85776:check_node dictionary lo_module_0_stmt_11312.
Proof. vm_compute;reflexivity. Qed.
Lemma t85759:check_type_targets [::85759%num] (Fuint 4) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85774:check_node dictionary lo_module_0_stmt_11313.
Proof. vm_compute;reflexivity. Qed.
Lemma m85772:check_node dictionary lo_module_0_stmt_11314.
Proof. vm_compute;reflexivity. Qed.

Lemma full2:hit 85765%num (RFJointBits.ext 11 7 83858%num).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary RFJointWBPins.cone.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma typed x n:check_type_targets [::x] (Fuint n) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])) ->
 TE.vtyp x te=Fuint n.
Proof.
 move=> Checked.
 apply (checked_type_targets_sound [::] RFJointWBPins.cone [::x] (Fuint n) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s RFJointWBPins.cone).
   exact (equations snap _ RFJointWBPins.valid).
 - exact Checked.
 - by left.
Qed.
Variable k:nat.
Hypothesis K:List.In k RFJointCMRightSelector.allowed.
Hypothesis Selector:Store.acc 85800%num s=from_nat 3 k.
Lemma arm85789:TE.vtyp 85789%num te=Fuint 1 /\ Store.acc 85789%num s=(zeros 1).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85799%num 0 ltac:(unfold RFJointCMRightSelector.guards;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85789)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85789%num s=C.fit (Fuint 1) (if enabled s 85799%num then zeros 1 else zeros 1)) in B.
 rewrite B E. by case:(k==0).
Qed.
Lemma arm85788:TE.vtyp 85788%num te=Fuint 5 /\ Store.acc 85788%num s=(zeros 5).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85798%num 3 ltac:(unfold RFJointCMRightSelector.guards;do 1 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85788)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85736) in A,B. split;first exact A.
 change (Store.acc 85788%num s=C.fit (Fuint 5) (if enabled s 85798%num then zext 0 (Store.acc 85736%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have Q:=K. move:Q=>[<-|[<-|[<-|[]]]];reflexivity.
Qed.
Lemma arm85786:TE.vtyp 85786%num te=Fuint 5 /\ Store.acc 85786%num s=(zeros 5).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85797%num 1 ltac:(unfold RFJointCMRightSelector.guards;do 2 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85786)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85733) in A,B. split;first exact A.
 change (Store.acc 85786%num s=C.fit (Fuint 5) (if enabled s 85797%num then zext 0 (Store.acc 85733%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have Q:=K. move:Q=>[<-|[<-|[<-|[]]]];reflexivity.
Qed.
Lemma arm85784:TE.vtyp 85784%num te=Fuint 5 /\ Store.acc 85784%num s=(if k==2 then full s else zeros 5).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85796%num 2 ltac:(unfold RFJointCMRightSelector.guards;do 3 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85784)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85730) in A,B. split;first exact A.
 change (Store.acc 85784%num s=C.fit (Fuint 5) (if enabled s 85796%num then zext 0 (Store.acc 85730%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ RFJointWBPins.base.
 rewrite Eq. case:(k==2);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85782:TE.vtyp 85782%num te=Fuint 5 /\ Store.acc 85782%num s=(if k==4 then full s else zeros 5).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85795%num 4 ltac:(unfold RFJointCMRightSelector.guards;do 4 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85782)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85765) in A,B. split;first exact A.
 change (Store.acc 85782%num s=C.fit (Fuint 5) (if enabled s 85795%num then zext 0 (Store.acc 85765%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ full2.
 rewrite Eq. case:(k==4);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85780:TE.vtyp 85780%num te=Fuint 5 /\ Store.acc 85780%num s=(if k==5 then second s else zeros 5).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85794%num 5 ltac:(unfold RFJointCMRightSelector.guards;do 5 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85780)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85763) in A,B. split;first exact A.
 change (Store.acc 85780%num s=C.fit (Fuint 5) (if enabled s 85794%num then zext 0 (Store.acc 85763%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap 85763%num 83858%num 6 2 r85763.
 rewrite Eq. case:(k==5);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85778:TE.vtyp 85778%num te=Fuint 4 /\ Store.acc 85778%num s=(if k==6 then high s++[::true] else zeros 4).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85793%num 6 ltac:(unfold RFJointCMRightSelector.guards;do 6 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85778)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85761) in A,B. split;first exact A.
 change (Store.acc 85778%num s=C.fit (Fuint 4) (if enabled s 85793%num then zext 0 (Store.acc 85761%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==6);last reflexivity.
 have P:=RFJointWBPrime.mapped snap true.
 change (Store.acc 85761%num s=high s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /high /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85776:TE.vtyp 85776%num te=Fuint 4 /\ Store.acc 85776%num s=(if k==7 then bottom s++[::true] else zeros 4).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85792%num 7 ltac:(unfold RFJointCMRightSelector.guards;do 7 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85776)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85759) in A,B. split;first exact A.
 change (Store.acc 85776%num s=C.fit (Fuint 4) (if enabled s 85792%num then zext 0 (Store.acc 85759%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==7);last reflexivity.
 have P:=RFJointWBPrime.mapped snap false.
 change (Store.acc 85759%num s=bottom s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /bottom /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85774:TE.vtyp 85774%num te=Fuint 1 /\ Store.acc 85774%num s=([::k==8]).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85791%num 8 ltac:(unfold RFJointCMRightSelector.guards;do 8 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85774)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85774%num s=C.fit (Fuint 1) (if enabled s 85791%num then [::true] else zeros 1)) in B.
 rewrite B E. by case:(k==8).
Qed.
Lemma arm85772:TE.vtyp 85772%num te=Fuint 2 /\ Store.acc 85772%num s=([::false;k==9]).
Proof.
 have E:=RFJointCMRightSelector.control snap k K Selector 85790%num 9 ltac:(unfold RFJointCMRightSelector.guards;do 9 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85772)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85772%num s=C.fit (Fuint 2) (if enabled s 85790%num then [::false;true] else zeros 2)) in B.
 rewrite B E. by case:(k==9).
Qed.

Lemma leaves:V.frontier_facts te s (RFJointCMRightBus.seed k (full s) (high s) (bottom s) (second s)).
Proof.
   constructor;first exact arm85789.
   constructor;first exact arm85788.
   constructor;first exact arm85786.
   constructor;first exact arm85784.
   constructor;first exact arm85782.
   constructor;first exact arm85780.
   constructor;first exact arm85778.
   constructor;first exact arm85776.
   constructor;first exact arm85774.
   constructor;first exact arm85772.
   constructor.
Qed.
Local Opaque RFJointCMRightBus.seed RFJointCMRightBus.joins RFJointCMRightBus.result.
Theorem actual:Store.acc 85735%num s=payload s k.
Proof.
 have Out:=RFJointCMRightBus.checked k (full s) (high s) (bottom s) (second s) K
   (size_extract 11 7 _) (size_extract 9 7 _) (size_extract 4 2 _) (size_extract 6 2 _).
 unfold RFJointCMRightBus.ok in Out. unfold payload.
 exact (V.checked_value_target_sound (RFJointCMRightBus.seed k (full s) (high s) (bottom s) (second s)) RFJointCMRightBus.joins 85735%num (RFJointCMRightBus.result k (full s) (high s) (bottom s) (second s)) choices phase [::] te s leaves (equations snap _ RFJointCMRightBus.valid) Out).
Qed.
End Run.
Print Assumptions actual.
End RFJointCMRightArms.
