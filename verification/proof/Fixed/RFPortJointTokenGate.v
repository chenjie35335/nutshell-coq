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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenGateTypes RFPortJointTokenGateBits
 RFPortJointTokenInput RFPortJointTokenExitFacts RFPortJointTokenTypes RFPortJointTokenRoute.
Module RFJointTokenGate.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointPageFinish RFJointTokenExitFacts RFJointBits.
Lemma m4938:check_node dictionary lo_module_0_stmt_97997.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma allowed x y l j c:
 [::c && ((~~(x || y) && ~~l) && ~~j)]=[::true] -> x=false /\ y=false /\ l=false /\ j=false.
Proof. by destruct x,y,l,j,c;intros;try discriminate;repeat split. Qed.
Theorem clear:Store.acc 3713%num s=[::true] ->
 Store.acc 80464%num s=[::false] /\
 Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Proof.
 move=> Out.
 have [L [l Load]]:=b4301 snap. have [J [j St]]:=b4299 snap.
 have W1:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have W2:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have [x X]:=bit _ W1. have [y Y]:=bit _ W2.
 have Z:=RFJointTokenGateTypes.typed snap 4938%num (Fuint 1) (or_introl Logic.eq_refl).
 have [Ty [word [_ E0]]]:=S.nodes snap _ _ (find_member _ m4938).
 have W:size (Store.acc 4938%num s) = 1 by rewrite E0 -Ty Z T.fit_uint_low size_low.
 have [c CT]:=bit _ W.
 have Bits:V.frontier_facts te s (RFJointTokenGateBits.seed c x y l j).
 { constructor;first exact (conj Z CT).
   constructor;first exact (conj (wire snap _ _ t3643) X).
   constructor;first exact (conj (wire snap _ _ t3642) Y).
   constructor;first exact (conj L Load).
   constructor;first exact (conj J St). constructor. }
 have Drive:=RFJointTokenGateBits.values snap _ _ _ _ _ Bits.
 rewrite (path_value snap _ _ _ _ RFJointTokenInput.p3713) Drive single in Out.
 have [A [B [LD ST]]]:=allowed x y l j c Out.
 split;last by rewrite Load St LD ST.
 have [U D]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointTokenRoute.m3639)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in D. cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite (wire snap _ _ t1055) (wire snap _ _ t1053)
  (path_value snap _ _ _ _ p1055) (path_value snap _ _ _ _ p1053) X Y A B in D.
 have R1741:good te s 1741%num 1 (Store.acc 1741%num s).
 { split;first exact (wire snap _ _ t1741). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p1741) T.fit_uint_low size_low. }
 have [_ [E1049 _]]:=alias snap 1049%num 1741%num _ _ m1049 R1741.
 have R80158:good te s 80158%num 1 (Store.acc 80158%num s).
 { split;first exact (wire snap _ _ t80158). split;first reflexivity.
   by rewrite (path_value snap _ _ _ _ p80158) T.fit_uint_low size_low. }
 have [_ [E80464 _]]:=alias snap 80464%num 80158%num _ _ m80464 R80158.
 by rewrite E80464 (path_value snap _ _ _ _ p80158) E1049 (path_value snap _ _ _ _ p1741) D.
Qed.
End Run.
Print Assumptions clear.
End RFJointTokenGate.
