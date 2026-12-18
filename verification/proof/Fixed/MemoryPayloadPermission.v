From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointBits CSRPortModeTypes.
From NutFixed Require Import RFPortJointEventVisible CSRPortDelegation.
Module MemoryPayloadPermission.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition delegated s:=C.fit (Fuint 64) (LoFirrtl.ebinop_op Band (Fuint 64) (Fuint 12)
 (Store.acc 76589%num s) (low 12 (Store.acc 76587%num s))).
Definition status s:=C.fit (Fuint 64) (Store.acc 76599%num s).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Definition same x y:=TE.vtyp x te=TE.vtyp y te /\ Store.acc x s=Store.acc y s.
Lemma identity x:same x x.
Proof. by split. Qed.
Lemma cat_equal x y a b c d:
 hit x (bin Bcat (ref a) (ref b)) -> hit y (bin Bcat (ref c) (ref d)) ->
 same a c->same b d->same x y.
Proof.
 move=> H G [A B] [D E].
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 have [U W]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /bin /ref value_binary !value_ref in V W.
 cbn [bin ref LoFirrtl.type_of_fexpr] in T,U,V,W.
 unfold same. by rewrite T U V W A B D E.
Qed.
Lemma duplicate:same 78786%num 78597%num.
Proof.
 have H78791:hit 78791%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78606%num)) (@Eref VarOrder.T (78605%num))) by vm_compute;reflexivity.
 have H78604:hit 78604%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78606%num)) (@Eref VarOrder.T (78605%num))) by vm_compute;reflexivity.
 have V78791:=cat_equal _ _ _ _ _ _ H78791 H78604 (identity _) (identity _).
 have H78790:hit 78790%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78791%num)) (@Eref VarOrder.T (78603%num))) by vm_compute;reflexivity.
 have H78602:hit 78602%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78604%num)) (@Eref VarOrder.T (78603%num))) by vm_compute;reflexivity.
 have V78790:=cat_equal _ _ _ _ _ _ H78790 H78602 V78791 (identity _).
 have H78795:hit 78795%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78610%num)) (@Eref VarOrder.T (78609%num))) by vm_compute;reflexivity.
 have H78608:hit 78608%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78610%num)) (@Eref VarOrder.T (78609%num))) by vm_compute;reflexivity.
 have V78795:=cat_equal _ _ _ _ _ _ H78795 H78608 (identity _) (identity _).
 have H78789:hit 78789%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78795%num)) (@Eref VarOrder.T (78607%num))) by vm_compute;reflexivity.
 have H78601:hit 78601%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78608%num)) (@Eref VarOrder.T (78607%num))) by vm_compute;reflexivity.
 have V78789:=cat_equal _ _ _ _ _ _ H78789 H78601 V78795 (identity _).
 have H78788:hit 78788%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78790%num)) (@Eref VarOrder.T (78789%num))) by vm_compute;reflexivity.
 have H78600:hit 78600%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78602%num)) (@Eref VarOrder.T (78601%num))) by vm_compute;reflexivity.
 have V78788:=cat_equal _ _ _ _ _ _ H78788 H78600 V78790 V78789.
 have H78801:hit 78801%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78616%num)) (@Eref VarOrder.T (78615%num))) by vm_compute;reflexivity.
 have H78614:hit 78614%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78616%num)) (@Eref VarOrder.T (78615%num))) by vm_compute;reflexivity.
 have V78801:=cat_equal _ _ _ _ _ _ H78801 H78614 (identity _) (identity _).
 have H78800:hit 78800%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78801%num)) (@Eref VarOrder.T (78613%num))) by vm_compute;reflexivity.
 have H78612:hit 78612%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78614%num)) (@Eref VarOrder.T (78613%num))) by vm_compute;reflexivity.
 have V78800:=cat_equal _ _ _ _ _ _ H78800 H78612 V78801 (identity _).
 have H78805:hit 78805%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78620%num)) (@Eref VarOrder.T (78619%num))) by vm_compute;reflexivity.
 have H78618:hit 78618%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78620%num)) (@Eref VarOrder.T (78619%num))) by vm_compute;reflexivity.
 have V78805:=cat_equal _ _ _ _ _ _ H78805 H78618 (identity _) (identity _).
 have H78799:hit 78799%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78805%num)) (@Eref VarOrder.T (78617%num))) by vm_compute;reflexivity.
 have H78611:hit 78611%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78618%num)) (@Eref VarOrder.T (78617%num))) by vm_compute;reflexivity.
 have V78799:=cat_equal _ _ _ _ _ _ H78799 H78611 V78805 (identity _).
 have H78787:hit 78787%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78800%num)) (@Eref VarOrder.T (78799%num))) by vm_compute;reflexivity.
 have H78599:hit 78599%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78612%num)) (@Eref VarOrder.T (78611%num))) by vm_compute;reflexivity.
 have V78787:=cat_equal _ _ _ _ _ _ H78787 H78599 V78800 V78799.
 have H78786:hit 78786%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78788%num)) (@Eref VarOrder.T (78787%num))) by vm_compute;reflexivity.
 have H78597:hit 78597%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78600%num)) (@Eref VarOrder.T (78599%num))) by vm_compute;reflexivity.
 have V78786:=cat_equal _ _ _ _ _ _ H78786 H78597 V78788 V78787.
 exact V78786.
Qed.
Theorem actual:Store.acc 78733%num s=delegated s /\ Store.acc 79523%num s=status s.
Proof.
 have A:hit 78733%num (bin Band (ref 76589%num) (ref 78786%num)) by vm_compute;reflexivity.
 have B:hit 79523%num (ref 76599%num) by vm_compute;reflexivity.
 have [_ V]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have [_ W]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /ref value_binary !value_ref in V. rewrite /ref value_ref in W.
 cbn [LoFirrtl.type_of_fexpr] in V,W.
 have [T E]:=duplicate. have [P [Q _]]:=EventValidIRQSource.pending snap.
 rewrite T P E Q (wire snap _ _ (proj1 CSRPortDelegation.CSRPortDelegation.fields)) in V.
 rewrite (CSRPortModeTypes.CSRPortModeTypes.t76599 snap) in W.
 exact (conj V W).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadPermission.
