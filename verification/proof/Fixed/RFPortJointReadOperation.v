From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel CheckerRows RFPortJointAlignFunc
 RFPortLoadHistoryControl RFPortJointReadCommand.
Module RFJointReadOperation.
Import CheckerRows.CheckerRows.
Lemma code op : extract 3 3 (C.fit (Fuint 7) (RFLoadControl.tagbits op))=[::false].
Proof. destruct op;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table S.base TE.vtyp.
Theorem command {choices phase states state te} (snap:S.snapshot choices phase states state te) op :
 Store.acc 80196%num (C.current_values state)=[::true] ->
 Store.acc 80153%num (C.current_values state)=zeros 3 ->
 Store.acc 8366%num (C.current_values state)=RFLoadControl.tagbits op ->
 Store.acc 1835%num (C.current_values state)=[::true] /\
 Store.acc 1852%num (C.current_values state)=[::false].
Proof.
 move=> Valid Idle Tag.
 apply (RFJointReadCommand.commands snap Valid).
 by rewrite (RFJointAlignFunc.actual snap Idle) Tag code.
Qed.
Print Assumptions command.
End RFJointReadOperation.
