From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutUpdated Require Import CSRPortOpcode CSRPortData CSRPortTransaction CSRPortWritePolicy CSRPortPlainMatch
 CSRPortPlainEnable CSRPortPrivCheck CSRPortPlainAccess CSRPortImplemented CheckerRows CheckerSnapshot.
Module CSRPortPrivAccess.
Import CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode CSRPortData.CSRPortData
 CSRPortTransaction.CSRPortTransaction CSRPortWritePolicy.CSRPortWritePolicy
 CSRPortPlainMatch.CSRPortPlainMatch CSRPortPlainEnable.CSRPortPlainEnable
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortImplemented.CSRPortImplemented.
Local Opaque S.table C.pending C.type_env TE.vtyp.
Definition insufficient x y :=
 ltB (Store.acc 76646%num x) (extract 9 8 (Store.acc 19671%num y)).
Section Step.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y := (C.current_values state).
(* ZicsrExtension.wen raises an exception but returns isIllegalWrite.
   In particular the privilege check is absent from the reference write path. *)
Theorem difference x n f :
 List.In n plain -> ordinary n ->
 size (Store.acc 76646%num x) = 2 -> size (Store.acc 26367%num y) = 5 ->
 Store.acc 78886%num x = Store.acc 19671%num y ->
 Store.acc 19671%num y = from_nat 12 n ->
 insufficient x y = true ->
 enabled x = false /\ permit f y = requests_write f y.
Proof.
 move=> Member Regular Width Len Same Addr Bad. split.
 - have Ins:ltB (Store.acc 76646%num x) (extract 9 8 (Store.acc 78886%num x)) = true by rewrite Same.
   rewrite /enabled (CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins).
   by case:(active x 76030%num).
 - exact (access snap f n Member Regular Addr Len).
Qed.
Theorem read_without_privilege x n f v :
 List.In n plain -> ordinary n ->
 size (Store.acc 76646%num x) = 2 -> size (Store.acc 26367%num y) = 5 ->
 size (Store.acc 19671%num y) = 12 -> Store.acc 78886%num x = Store.acc 19671%num y ->
 insufficient x y = true -> requests_write f y = false ->
 eligible x y f v n.
Proof.
 move=> Member Regular Width Len Address Same Bad Read Hit.
 have Addr:=selected_address y n Address Hit.
 have [Off Permit]:=difference x n f Member Regular Width Len Same Addr Bad.
 left. by rewrite Off Permit Read.
Qed.
End Step.
Print Assumptions difference.
Print Assumptions read_without_privilege.
End CSRPortPrivAccess.
