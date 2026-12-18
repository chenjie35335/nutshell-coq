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
From NutFixed Require Import RFPortJointClockPins RFPortJointAlignTypes RFPortJointLaunch.
From NutFixed Require Import RFPortJointAlignMath.
Module RFJointAlignFault.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointLaunch.
Lemma t80156:check_wire S.table S.base 80156%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p80156:chain S.table S.base regs 1 80156%num 80155%num [::18565].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18165;lo_module_0_stmt_18166;lo_module_0_stmt_18167;lo_module_0_stmt_18168;lo_module_0_stmt_18169;lo_module_0_stmt_18170;lo_module_0_stmt_18171;lo_module_0_stmt_18172;lo_module_0_stmt_18173;lo_module_0_stmt_18174;lo_module_0_stmt_18175;lo_module_0_stmt_18176].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma m80510:check_node dictionary lo_module_0_stmt_17924.
Proof. vm_compute;reflexivity. Qed.
Lemma m80513:check_node dictionary lo_module_0_stmt_18161.
Proof. vm_compute;reflexivity. Qed.
Definition seed (v a b c:bool):=[::(80174%num,(Fuint 1,[::v]));(80513%num,(Fuint 1,[::a]));
 (80510%num,(Fuint 1,[::b]));(80156%num,(Fuint 1,[::c]))].
Definition ld v a b c:=v && ~~b && ~~c && ~~a.
Definition st v a b c:=v && (b || c) && ~~a.
Lemma result v a b c:
 let t:=V.run_value_flow (seed v a b c) nodes in
 V.check_value_target 80463%num [::ld v a b c] t && V.check_value_target 80462%num [::st v a b c] t.
Proof. destruct v,a,b,c;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma a80513:TE.vtyp 80513%num te=Fuint 1 /\ size (Store.acc 80513%num s) = 1.
Proof.
 have Y:=RFJointAlignTypes.typed snap 80513%num (Fuint 1) ltac:(unfold RFJointAlignTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80513).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Lemma a80510:TE.vtyp 80510%num te=Fuint 1 /\ size (Store.acc 80510%num s) = 1.
Proof.
 have Y:=RFJointAlignTypes.typed snap 80510%num (Fuint 1) ltac:(unfold RFJointAlignTypes.targets;cbn [List.In];tauto).
 have [A [word [_ Eq]]]:=S.nodes snap _ _ (find_member _ m80510).
 split;first exact Y. rewrite Eq -A Y T.fit_uint_low. by rewrite size_low.
Qed.
Theorem alignment :
 (Store.acc 80174%num s=[::true] -> Store.acc 80187%num s=[::false] ->
  Store.acc 80186%num s=[::false] -> Store.acc 80513%num s=[::true]) /\
 (Store.acc 80513%num s=[::true] -> Store.acc 80187%num s=[::false] /\ Store.acc 80186%num s=[::false]).
Proof.
 have W:size (Store.acc 80174%num s) = 1 by rewrite (path_value snap _ _ _ _ p80174) T.fit_uint_low size_low.
 have Z:size (Store.acc 80156%num s) = 1 by rewrite (path_value snap _ _ _ _ p80156) T.fit_uint_low size_low.
 have [v V0]:=bit _ W. have [a A]:=bit _ (proj2 a80513).
 have [b B]:=bit _ (proj2 a80510). have [c C0]:=bit _ Z.
 have Facts:V.frontier_facts te s (seed v a b c).
 { constructor;first exact (conj (wire snap _ _ t80174) V0).
   constructor;first exact (conj (proj1 a80513) A).
   constructor;first exact (conj (proj1 a80510) B).
   constructor;first exact (conj (wire snap _ _ t80156) C0). constructor. }
 have /andP[L D]:=result v a b c.
 have Eq:=equations snap _ checked.
 have Load:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L.
 have StoreF:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D.
 rewrite (path_value snap _ _ _ _ p80187) (path_value snap _ _ _ _ p80186) Load StoreF V0 A.
 exact (RFJointAlignMath.valid v a b c).
Qed.
End Run.
Print Assumptions alignment.
End RFJointAlignFault.
