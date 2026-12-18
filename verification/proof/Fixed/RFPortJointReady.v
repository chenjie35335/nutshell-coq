From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointPipeCone RFPortJointReadyCone.
Module RFJointReady.
Import CheckerRows.CheckerRows RFJointReadyCone.
Definition spec (read:bool):=if read then 12955%num else 12952%num.
Lemma aliases read:
 chain S.table S.base regs 1 9943%num 9605%num [::92390] /\
 chain S.table S.base regs 1 9942%num 9064%num [::92391] /\
 chain S.table S.base regs 1 (request read) (spec read) [::if read then 90172 else 90175] /\
 chain S.table S.base regs 1 (RFJointPipeCone.ready read) (retire read) [::if read then 92359 else 92366].
Proof. destruct read;vm_compute;repeat split;reflexivity. Qed.
Lemma types read:
 check_wire S.table S.base 9943%num 1 /\ check_wire S.table S.base 9942%num 1 /\
 check_wire S.table S.base (request read) 1.
Proof. destruct read;vm_compute;repeat split;reflexivity. Qed.
Definition event s n := ~~is_zero (Store.acc n s).
Definition requested read s := drain (event s 9943%num) (event s 9942%num) (event s (request read)).
Lemma fitted a b : a=C.fit (Fuint 1) b -> a=[:: ~~is_zero a].
Proof.
 move=> Eq. have Len:size a = 1 by rewrite Eq ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 move:Len. clear Eq. by case:a=>[|[] [|x xs]].
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table S.base TE.vtyp.
Theorem actual {choices phase states state te}
 (snap:S.snapshot choices phase states state te) read :
 let s:=C.current_values state in
 Store.acc (RFJointPipeCone.ready read) s=[::requested read s] /\
 Store.acc 10663%num s=[::event s 9943%num && event s 9942%num].
Proof.
 move=> s. have [A [B [D R]]]:=aliases read.
 have [X [Y Z]]:=types read.
 have Front:V.frontier_facts te s (frontier read (event s 9943%num) (event s 9942%num) (event s (request read))).
 { constructor;first exact (conj (wire snap _ _ X) (fitted _ _ (path_value snap _ _ _ _ A))).
   constructor;first exact (conj (wire snap _ _ Y) (fitted _ _ (path_value snap _ _ _ _ B))).
   constructor;first exact (conj (wire snap _ _ Z) (fitted _ _ (path_value snap _ _ _ _ D))).
   constructor. }
 have Values:=actual_equations snap read.
 have [_ H]:=control_value _ _ _ _ _ read _ _ _ _ _ _ Front Values (or_introl Logic.eq_refl).
 split.
 - by rewrite /s (path_value snap _ _ _ _ R);unfold s in H;rewrite H.
 - exact (proj2 (control_value _ _ _ _ _ read _ _ _ _ _ _ Front Values (or_intror (or_introl Logic.eq_refl)))).
Qed.
Print Assumptions actual.
End RFJointReady.
