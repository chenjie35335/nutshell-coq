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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockTypes LSUResponseTypes.
Module RFJointClockPins.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t76059:check_wire S.table S.base 76059%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76059:chain S.table S.base regs 1 76059%num 8337%num [::23524].
Proof. vm_compute;reflexivity. Qed.
Lemma t80158:check_wire S.table S.base 80158%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80158:chain S.table S.base regs 1 80158%num 76059%num [::18563].
Proof. vm_compute;reflexivity. Qed.
Lemma t80250:check_wire S.table S.base 80250%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80250:chain S.table S.base regs 1 80250%num 80472%num [::18214].
Proof. vm_compute;reflexivity. Qed.
Lemma t76024:check_wire S.table S.base 76024%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76024:chain S.table S.base regs 1 76024%num 80187%num [::18539].
Proof. vm_compute;reflexivity. Qed.
Lemma t76021:check_wire S.table S.base 76021%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76021:chain S.table S.base regs 1 76021%num 80186%num [::18540].
Proof. vm_compute;reflexivity. Qed.
Lemma t80187:check_wire S.table S.base 80187%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80187:chain S.table S.base regs 1 80187%num 80463%num [::18225].
Proof. vm_compute;reflexivity. Qed.
Lemma t80186:check_wire S.table S.base 80186%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80186:chain S.table S.base regs 1 80186%num 80462%num [::18226].
Proof. vm_compute;reflexivity. Qed.
Lemma fault_chain:chain S.table S.base regs 1 76496%num 80464%num [::18538;18224].
Proof. vm_compute;reflexivity. Qed.
Lemma m80472:check_node dictionary lo_module_0_stmt_18042.
Proof. vm_compute;reflexivity. Qed.
Lemma m80464:check_node dictionary lo_module_0_stmt_17940.
Proof. vm_compute;reflexivity. Qed.
Lemma m80234:check_node dictionary lo_module_0_stmt_18478.
Proof. vm_compute;reflexivity. Qed.
Lemma m80370:check_node dictionary lo_module_0_stmt_18327.
Proof. vm_compute;reflexivity. Qed.
Lemma m80211:check_node dictionary lo_module_0_stmt_18318.
Proof. vm_compute;reflexivity. Qed.
Lemma bit (w:bits) : size w = 1 -> exists b,w=[::b].
Proof. case:w=>[|x [|y ys]] //; by exists x. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma a80472:TE.vtyp 80472%num te=Fuint 1 /\ size (Store.acc 80472%num s) = 1.
Proof.
 have Y:=LSUResponseTypes.LSUResponseTypes.typed snap 80472%num (Fuint 1) ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80472).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80464:TE.vtyp 80464%num te=Fuint 1 /\ size (Store.acc 80464%num s) = 1.
Proof.
 have Y:=LSUResponseTypes.LSUResponseTypes.typed snap 80464%num (Fuint 1) ltac:(unfold LSUResponseTypes.LSUResponseTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80464).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80234:TE.vtyp 80234%num te=Fuint 1 /\ size (Store.acc 80234%num s) = 1.
Proof.
 have Y:=RFJointClockTypes.typed snap 80234%num (Fuint 1) ltac:(unfold RFJointClockTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80234).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80370:TE.vtyp 80370%num te=Fuint 1 /\ size (Store.acc 80370%num s) = 1.
Proof.
 have Y:=RFJointClockTypes.typed snap 80370%num (Fuint 1) ltac:(unfold RFJointClockTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80370).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80211:TE.vtyp 80211%num te=Fuint 1 /\ size (Store.acc 80211%num s) = 1.
Proof.
 have Y:=RFJointClockTypes.typed snap 80211%num (Fuint 1) ltac:(unfold RFJointClockTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80211).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma page: Store.acc 80464%num s=Store.acc 76059%num s.
Proof.
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80464)) Logic.eq_refl.
 rewrite T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ t80158) in E.
 have W:size (Store.acc 76059%num s) = 1 by rewrite (path_value snap _ _ _ _ p76059) T.fit_uint_low size_low.
 rewrite E (path_value snap _ _ _ _ p80158).
 by rewrite (T.fit_at_width 1 _ W) (T.fit_at_width 1 _ W).
Qed.
Theorem faults :
 is_zero (Store.acc 76496%num s)=true -> is_zero (Store.acc 76024%num s)=true ->
 is_zero (Store.acc 76021%num s)=true ->
 Store.acc 80464%num s=[::false] /\ Store.acc 80187%num s=[::false] /\ Store.acc 80186%num s=[::false].
Proof.
 move=> P L M.
 have [a A]:=bit _ (proj2 a80464).
 have W1:size (Store.acc 80187%num s) = 1 by rewrite (path_value snap _ _ _ _ p80187) T.fit_uint_low size_low.
 have W2:size (Store.acc 80186%num s) = 1 by rewrite (path_value snap _ _ _ _ p80186) T.fit_uint_low size_low.
 have [b B]:=bit _ W1. have [c D]:=bit _ W2.
 rewrite (path_value snap _ _ _ _ fault_chain) A in P.
 rewrite (path_value snap _ _ _ _ p76024) B in L. rewrite (path_value snap _ _ _ _ p76021) D in M.
 destruct a,b,c;try discriminate. exact (conj A (conj B D)).
Qed.
End Run.
Print Assumptions faults.
End RFJointClockPins.
