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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenRelease RFPortJointClockEX.
Module RFJointTokenReady.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma m3699:check_node dictionary lo_module_0_stmt_99232.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma launch : Store.acc 80464%num s=[::false] -> Store.acc 80154%num s=[::true] ->
 Store.acc 3698%num s=[::true].
Proof.
 have Y:=RFJointPageTypes.typed snap 3698%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m3698).
 have W:size (Store.acc 3698%num s) = 1 by rewrite E0 -Ty Y T.fit_uint_low size_low.
 have W1:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have W2:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have [u U]:=bit _ W. have [a A]:=bit _ W1. have [b B]:=bit _ W2.
 have Facts:V.frontier_facts te s (seed u a b).
 { constructor;first exact (conj Y U).
   constructor;first exact (conj (wire snap _ _ t3643) A).
   constructor;first exact (conj (wire snap _ _ t3642) B).
   constructor;first by split;[exact (wire snap _ _ t1055)|rewrite (path_value snap _ _ _ _ p1055) A single].
   constructor;first by split;[exact (wire snap _ _ t1053)|rewrite (path_value snap _ _ _ _ p1053) B single].
   constructor. }
 have /andP[L D]:=result u a b.
 have Eq:=equations snap _ checked.
 have Fin:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq L.
 have Page:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq D.
 have R1768:good te s 1768%num 1 (Store.acc 1768%num s).
 { split;first exact (wire snap _ _ t1768). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1768) T.fit_uint_low size_low. }
 have [_ [E1019 _]]:=alias snap 1019%num 1768%num _ _ m1019 R1768.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ m1049 R1741.
 have R80158:good te s 80158%num 1 (Store.acc 80158%num s).
 { split;first exact (wire snap _ _ t80158). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p80158) T.fit_uint_low size_low. }
 have [_ [E80464 _]]:=alias snap 80464%num 80158%num _ _ m80464 R80158.
 rewrite E80464 (path_value snap _ _ _ _ p80158) E1049 (path_value snap _ _ _ _ p1741) Page
   (path_value snap _ _ _ _ p80154) E1019 (path_value snap _ _ _ _ p1768) Fin !single.
 rewrite U. by case:(a || b);rewrite ?orbF;intros;try discriminate.
Qed.
Theorem ready : Store.acc 80464%num s=[::false] -> Store.acc 80154%num s=[::true] ->
 Store.acc 3700%num s=[::true].
Proof.
 move=> A B. have H:=launch A B.
 have W:size (Store.acc 3700%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointTokenRelease.p3700) T.fit_uint_low size_low.
 have [v V0]:=bit _ W. destruct v;first exact V0.
 have X:TE.vtyp 3699%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ m3699))).
 have [_ D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3698)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in D. cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite (wire snap _ _ RFJointTokenRelease.t3700) X V0 in D.
 have J:Store.acc 3698%num s=[::false] by rewrite D;exact (RFJointClockEX.off _).
 by rewrite J in H.
Qed.
End Run.
Print Assumptions ready.
End RFJointTokenReady.
