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
From NutFixed Require Import RFPortJointWBPrime RFPortJointCMLeftSelector RFPortJointWBPins RFPortJointCMLeftBus.
Module RFJointCMLeftArms.
Definition full (s:Store.t):=extract 11 7 (Store.acc 83858%num s).
Definition high:=RFJointWBPrime.src true.
Definition bottom:=RFJointWBPrime.src false.
Definition second (s:Store.t):=extract 6 2 (Store.acc 83858%num s).
Lemma r85763:check_node dictionary lo_module_0_stmt_11212.
Proof. vm_compute;reflexivity. Qed.
Definition payload s k:=RFJointCMLeftBus.result k (full s) (high s) (bottom s) (second s).
Lemma m85818:check_node dictionary lo_module_0_stmt_11274.
Proof. vm_compute;reflexivity. Qed.
Lemma m85817:check_node dictionary lo_module_0_stmt_11275.
Proof. vm_compute;reflexivity. Qed.
Lemma t85736:check_type_targets [::85736%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85815:check_node dictionary lo_module_0_stmt_11276.
Proof. vm_compute;reflexivity. Qed.
Lemma t85733:check_type_targets [::85733%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85813:check_node dictionary lo_module_0_stmt_11277.
Proof. vm_compute;reflexivity. Qed.
Lemma t85730:check_type_targets [::85730%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85811:check_node dictionary lo_module_0_stmt_11278.
Proof. vm_compute;reflexivity. Qed.
Lemma t85765:check_type_targets [::85765%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85809:check_node dictionary lo_module_0_stmt_11279.
Proof. vm_compute;reflexivity. Qed.
Lemma t85763:check_type_targets [::85763%num] (Fuint 5) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85807:check_node dictionary lo_module_0_stmt_11281.
Proof. vm_compute;reflexivity. Qed.
Lemma t85761:check_type_targets [::85761%num] (Fuint 4) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85805:check_node dictionary lo_module_0_stmt_11283.
Proof. vm_compute;reflexivity. Qed.
Lemma t85759:check_type_targets [::85759%num] (Fuint 4) (propagate_node_types RFJointWBPins.cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma m85803:check_node dictionary lo_module_0_stmt_11284.
Proof. vm_compute;reflexivity. Qed.
Lemma m85801:check_node dictionary lo_module_0_stmt_11285.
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
Hypothesis K:List.In k RFJointCMLeftSelector.allowed.
Hypothesis Selector:Store.acc 85831%num s=from_nat 4 k.
Lemma arm85818:TE.vtyp 85818%num te=Fuint 1 /\ Store.acc 85818%num s=(zeros 1).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85830%num 0 ltac:(unfold RFJointCMLeftSelector.guards;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85818)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85818%num s=C.fit (Fuint 1) (if enabled s 85830%num then zeros 1 else zeros 1)) in B.
 rewrite B E. by case:(k==0).
Qed.
Lemma arm85817:TE.vtyp 85817%num te=Fuint 5 /\ Store.acc 85817%num s=(zeros 5).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85829%num 3 ltac:(unfold RFJointCMLeftSelector.guards;do 1 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85817)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85736) in A,B. split;first exact A.
 change (Store.acc 85817%num s=C.fit (Fuint 5) (if enabled s 85829%num then zext 0 (Store.acc 85736%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have Q:=K. move:Q=>[<-|[<-|[<-|[]]]];reflexivity.
Qed.
Lemma arm85815:TE.vtyp 85815%num te=Fuint 5 /\ Store.acc 85815%num s=(zeros 5).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85828%num 1 ltac:(unfold RFJointCMLeftSelector.guards;do 2 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85815)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85733) in A,B. split;first exact A.
 change (Store.acc 85815%num s=C.fit (Fuint 5) (if enabled s 85828%num then zext 0 (Store.acc 85733%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have Q:=K. move:Q=>[<-|[<-|[<-|[]]]];reflexivity.
Qed.
Lemma arm85813:TE.vtyp 85813%num te=Fuint 5 /\ Store.acc 85813%num s=(if k==2 then full s else zeros 5).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85827%num 2 ltac:(unfold RFJointCMLeftSelector.guards;do 3 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85813)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85730) in A,B. split;first exact A.
 change (Store.acc 85813%num s=C.fit (Fuint 5) (if enabled s 85827%num then zext 0 (Store.acc 85730%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ RFJointWBPins.base.
 rewrite Eq. case:(k==2);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85811:TE.vtyp 85811%num te=Fuint 5 /\ Store.acc 85811%num s=(if k==4 then full s else zeros 5).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85826%num 4 ltac:(unfold RFJointCMLeftSelector.guards;do 4 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85811)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85765) in A,B. split;first exact A.
 change (Store.acc 85811%num s=C.fit (Fuint 5) (if enabled s 85826%num then zext 0 (Store.acc 85765%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap _ _ _ _ full2.
 rewrite Eq. case:(k==4);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85809:TE.vtyp 85809%num te=Fuint 5 /\ Store.acc 85809%num s=(if k==5 then second s else zeros 5).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85825%num 5 ltac:(unfold RFJointCMLeftSelector.guards;do 5 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85809)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85763) in A,B. split;first exact A.
 change (Store.acc 85809%num s=C.fit (Fuint 5) (if enabled s 85825%num then zext 0 (Store.acc 85763%num s) else zeros 5)) in B.
 rewrite B E zext0.
 have [_ [Eq W]]:=RFJointBits.raw snap 85763%num 83858%num 6 2 r85763.
 rewrite Eq. case:(k==5);last reflexivity. exact (T.fit_at_width _ _ W).
Qed.
Lemma arm85807:TE.vtyp 85807%num te=Fuint 4 /\ Store.acc 85807%num s=(if k==6 then high s++[::true] else zeros 4).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85823%num 6 ltac:(unfold RFJointCMLeftSelector.guards;do 6 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85807)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85761) in A,B. split;first exact A.
 change (Store.acc 85807%num s=C.fit (Fuint 4) (if enabled s 85823%num then zext 0 (Store.acc 85761%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==6);last reflexivity.
 have P:=RFJointWBPrime.mapped snap true.
 change (Store.acc 85761%num s=high s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /high /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85805:TE.vtyp 85805%num te=Fuint 4 /\ Store.acc 85805%num s=(if k==7 then bottom s++[::true] else zeros 4).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85821%num 7 ltac:(unfold RFJointCMLeftSelector.guards;do 7 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85805)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (typed _ _ t85759) in A,B. split;first exact A.
 change (Store.acc 85805%num s=C.fit (Fuint 4) (if enabled s 85821%num then zext 0 (Store.acc 85759%num s) else zeros 4)) in B.
 rewrite B E zext0.
 case:(k==7);last reflexivity.
 have P:=RFJointWBPrime.mapped snap false.
 change (Store.acc 85759%num s=bottom s++[::true]) in P.
 rewrite P. apply T.fit_at_width. by rewrite size_cat /bottom /RFJointWBPrime.src size_extract.
Qed.
Lemma arm85803:TE.vtyp 85803%num te=Fuint 1 /\ Store.acc 85803%num s=([::k==8]).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85820%num 8 ltac:(unfold RFJointCMLeftSelector.guards;do 8 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85803)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85803%num s=C.fit (Fuint 1) (if enabled s 85820%num then [::true] else zeros 1)) in B.
 rewrite B E. by case:(k==8).
Qed.
Lemma arm85801:TE.vtyp 85801%num te=Fuint 2 /\ Store.acc 85801%num s=([::false;k==9]).
Proof.
 have E:=RFJointCMLeftSelector.control snap k K Selector 85819%num 9 ltac:(unfold RFJointCMLeftSelector.guards;do 9 right;by left).
 have [A B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85801)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in B.
 cbn [LoFirrtl.type_of_fexpr] in A,B.
 split;first exact A.
 change (Store.acc 85801%num s=C.fit (Fuint 2) (if enabled s 85819%num then [::false;true] else zeros 2)) in B.
 rewrite B E. by case:(k==9).
Qed.

Lemma leaves:V.frontier_facts te s (RFJointCMLeftBus.seed k (full s) (high s) (bottom s) (second s)).
Proof.
   constructor;first exact arm85818.
   constructor;first exact arm85817.
   constructor;first exact arm85815.
   constructor;first exact arm85813.
   constructor;first exact arm85811.
   constructor;first exact arm85809.
   constructor;first exact arm85807.
   constructor;first exact arm85805.
   constructor;first exact arm85803.
   constructor;first exact arm85801.
   constructor.
Qed.
Local Opaque RFJointCMLeftBus.seed RFJointCMLeftBus.joins RFJointCMLeftBus.result.
Theorem actual:Store.acc 85737%num s=payload s k.
Proof.
 have Out:=RFJointCMLeftBus.checked k (full s) (high s) (bottom s) (second s) K
   (size_extract 11 7 _) (size_extract 9 7 _) (size_extract 4 2 _) (size_extract 6 2 _).
 unfold RFJointCMLeftBus.ok in Out. unfold payload.
 exact (V.checked_value_target_sound (RFJointCMLeftBus.seed k (full s) (high s) (bottom s) (second s)) RFJointCMLeftBus.joins 85737%num (RFJointCMLeftBus.result k (full s) (high s) (bottom s) (second s)) choices phase [::] te s leaves (equations snap _ RFJointCMLeftBus.valid) Out).
Qed.
End Run.
Print Assumptions actual.
End RFJointCMLeftArms.
