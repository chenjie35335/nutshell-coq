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
Module RFJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Fixpoint words n : seq bits :=
 match n with O => [::[::]] | S m =>
 map (cons true) (words m) ++ map (cons false) (words m)
 end.
Lemma listed n (w:bits) : size w=n -> w \in words n.
Proof.
 elim:n w=> [|n IH] [|b w] //=. move=> [Size].
 rewrite mem_cat. case:b.
 - apply/orP. left. apply/mapP. by exists w; [apply IH|].
 - apply/orP. right. apply/mapP. by exists w; [apply IH|].
Qed.
Lemma t8367 : check_wire S.table S.base 8367%num 3.
Proof. vm_compute. reflexivity. Qed.
Lemma p8367 : chain S.table S.base regs 3 8367%num 7596%num [::94091].
Proof. vm_compute. reflexivity. Qed.
Lemma t8366 : check_wire S.table S.base 8366%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma p8366 : chain S.table S.base regs 7 8366%num 7594%num [::94092].
Proof. vm_compute. reflexivity. Qed.
Lemma t8351 : check_wire S.table S.base 8351%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma p8351 : chain S.table S.base regs 1 8351%num 8350%num [::94106].
Proof. vm_compute. reflexivity. Qed.
Lemma t8409 : check_wire S.table S.base 8409%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma p8409 : chain S.table S.base regs 1 8409%num 7680%num [::94049].
Proof. vm_compute. reflexivity. Qed.
Lemma t76067 : check_wire S.table S.base 76067%num 7.
Proof. vm_compute. reflexivity. Qed.
Lemma p76067 : chain S.table S.base regs 7 76067%num 8366%num [::23516].
Proof. vm_compute. reflexivity. Qed.
Lemma t76071 : check_wire S.table S.base 76071%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma p76071 : chain S.table S.base regs 1 76071%num 76070%num [::23513].
Proof. vm_compute. reflexivity. Qed.
Definition go := [:: lo_module_0_stmt_23005;lo_module_0_stmt_23006;lo_module_0_stmt_23007;lo_module_0_stmt_23008;lo_module_0_stmt_23038].
Lemma go_ok : all (check_node dictionary) go.
Proof. vm_compute. reflexivity. Qed.
Definition ops := [:: lo_module_0_stmt_18307;lo_module_0_stmt_18308;lo_module_0_stmt_18309;lo_module_0_stmt_18310;lo_module_0_stmt_18311;lo_module_0_stmt_18312;lo_module_0_stmt_18313;lo_module_0_stmt_18314;lo_module_0_stmt_18315;lo_module_0_stmt_18316;lo_module_0_stmt_18317;lo_module_0_stmt_18318].
Lemma ops_ok : all (check_node dictionary) ops.
Proof. vm_compute. reflexivity. Qed.

Definition controls (u v f:bits) :=
 [::(8367%num,(Fuint 3,u)); (8409%num,(Fuint 1,v)); (8351%num,(Fuint 1,f))].
Definition off u v f := (u == from_nat 3 1) ||
 V.check_value_target 76070%num [::false] (V.run_value_flow (controls u v f) go).
Lemma off_ok : all (fun u=>all (fun v=>all (off u v) (words 1)) (words 1)) (words 3).
Proof. vm_compute. reflexivity. Qed.
Definition seeds (x y:bits) := [::(76067%num,(Fuint 7,x));(76071%num,(Fuint 1,y))].
Definition quiet x y :=
 let t:=V.run_value_flow (seeds x y) ops in
 ((y != [::false]) && nth false x 5) ||
 (V.check_value_target 80183%num [::false] t &&
 (V.check_value_target 80204%num [::false] t && V.check_value_target 80211%num [::false] t)).
Lemma quiet_ok : all (fun x=>all (quiet x) (words 1)) (words 7).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs ops go.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma w8367 : size (Store.acc 8367%num s) = 3.
Proof. by rewrite (path_value snap _ _ _ _ p8367) T.fit_uint_low size_low. Qed.
Lemma w8366 : size (Store.acc 8366%num s) = 7.
Proof. by rewrite (path_value snap _ _ _ _ p8366) T.fit_uint_low size_low. Qed.
Lemma w8351 : size (Store.acc 8351%num s) = 1.
Proof. by rewrite (path_value snap _ _ _ _ p8351) T.fit_uint_low size_low. Qed.
Lemma w8409 : size (Store.acc 8409%num s) = 1.
Proof. by rewrite (path_value snap _ _ _ _ p8409) T.fit_uint_low size_low. Qed.
Lemma w76067 : size (Store.acc 76067%num s) = 7.
Proof. by rewrite (path_value snap _ _ _ _ p76067) T.fit_uint_low size_low. Qed.
Lemma w76071 : size (Store.acc 76071%num s) = 1.
Proof. by rewrite (path_value snap _ _ _ _ p76071) T.fit_uint_low size_low. Qed.

Lemma active : Store.acc 76071%num s <> [::false] -> Store.acc 8367%num s = from_nat 3 1.
Proof.
 move=> Live.
 have Facts:V.frontier_facts te s (controls (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s)).
 { constructor;first exact (conj (wire snap _ _ t8367) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8409) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8351) Logic.eq_refl). constructor. }
 have A:= allP off_ok _ (listed _ _ w8367).
 have B:= allP A _ (listed _ _ w8409).
 have D:= allP B _ (listed _ _ w8351).
 rewrite /off in D. move/orP:D=>[/eqP Done|Off]; first exact Done.
 exfalso. apply Live.
 rewrite (path_value snap _ _ _ _ p76071)
 (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ go_ok) Off).
 reflexivity.
Qed.
Theorem quiet_ports : (Store.acc 8367%num s = from_nat 3 1 -> nth false (Store.acc 8366%num s) 5 = false) ->
 Store.acc 80183%num s=[::false] /\ Store.acc 80204%num s=[::false] /\ Store.acc 80211%num s=[::false].
Proof.
 move=> Safe.
 have Facts:V.frontier_facts te s (seeds (Store.acc 76067%num s) (Store.acc 76071%num s)).
 { constructor;first exact (conj (wire snap _ _ t76067) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t76071) Logic.eq_refl). constructor. }
 have A:= allP quiet_ok _ (listed _ _ w76067).
 have B:= allP A _ (listed _ _ w76071).
 rewrite /quiet in B.
 move/orP:B=>[/andP [/eqP Live Bit]|/andP [AMO /andP [LR SC]]].
 - rewrite (path_value snap _ _ _ _ p76067) (T.fit_at_width _ _ w8366) (Safe (active Live)) in Bit. discriminate.
 - have Eq:=equations snap _ ops_ok.
   exact (conj (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq AMO)
     (conj (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq LR)
           (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq SC))).
Qed.
End Runtime.
Print Assumptions quiet_ports.
End RFJointNoAGates.
