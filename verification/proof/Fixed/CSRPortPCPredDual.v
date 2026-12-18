From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution CSRPortPCPredTypes CSRPortPCPredRegisters.
From NutFixed Require Import CSRPortPCPredQueue CSRPortQueuePush.
Module PCPredDual.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane CSRPortPCPredQueue.CSRPortPCPredQueue.
Definition decoded (p:bool) s := C.fit (Fuint 39) (Store.acc (if p then 3386%num else 2995%num) s).
Definition held f s := C.fit (Fuint 39) (Store.acc (reg f) s).
Definition result f s te := match CSRPortQueuePush.CSRPortQueuePush.select_source f s te with
 | Some p=>decoded p s | None=>held f s end.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp S.table S.base.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Ltac field := apply (CSRPortPCPredTypes.CSRPortPCPredTypes.typed snap); apply N.mem_to_list_in; vm_compute; reflexivity.
Lemma alias2 : Store.acc 2994%num s=C.fit (Fuint 39) (Store.acc 2995%num s).
Proof.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortPCPredTypes.CSRPortPCPredTypes.member lo_module_0_stmt_100404 ltac:(by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V.
 have W:TE.vtyp 2995%num te=Fuint 39 by field.
 by rewrite V W.
Qed.
Lemma dual f : Store.acc (both f) s=C.fit (Fuint 39)
 (if is_zero (C.value (cond f 2890%num) s te) then Store.acc (first f) s else Store.acc 2994%num s).
Proof.
 have Tag : List.In (@Snode VarOrder.T (both f) (@Emux VarOrder.T (cond f 2890%num) (ref 2994%num) (ref (first f)))) CSRPortPCPredTypes.CSRPortPCPredTypes.nodes
  by destruct f; [do 5 right|do 10 right|do 15 right|do 20 right];left.
 unfold ref in Tag.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortPCPredTypes.CSRPortPCPredTypes.member _ Tag)) ltac:(destruct f;reflexivity).
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 have W:TE.vtyp 2994%num te=Fuint 39 by field.
 have Fst:TE.vtyp (first f) te=Fuint 39 by destruct f;field.
 rewrite V W Fst ?Nat.max_id ?maxnn ?subnn ?zext0. by case: (is_zero _).
Qed.
Theorem advance f : Store.acc (CSRPortPCPredRegisters.CSRPortPCPredRegisters.data (bank f)) s=result f s te.
Proof.
 have M := choose snap (incoming f) (ref 2450%num) (both f) (first f)
  ltac:(destruct f;do 17 right;repeat (first [by left|right])) Logic.eq_refl ltac:(destruct f;field) ltac:(destruct f;field).
 have N1 := choose snap (first f) (ref 3002%num) (pick f) (reg f)
  ltac:(destruct f;do 13 right;repeat (first [by left|right])) Logic.eq_refl ltac:(destruct f;field) ltac:(destruct f;field).
 have P := choose snap (pick f) (cond f 3223%num) 3327%num (reg f)
  ltac:(destruct f;do 9 right;repeat (first [by left|right])) Logic.eq_refl ltac:(field) ltac:(destruct f;field).
 have U := alias snap 3327%num 3328%num ltac:(do 3 right;by left) ltac:(field).
 have V := choose snap 3328%num (ref 3334%num) 3386%num 2995%num
  ltac:(do 2 right;by left) Logic.eq_refl ltac:(field) ltac:(field).
 rewrite (data snap) M dual alias2 N1 P U V /ref !value_ref.
 unfold result,CSRPortQueuePush.CSRPortQueuePush.select_source,decoded,held.
 case:(is_zero (Store.acc 2225%num s));first done.
 case:(is_zero (Store.acc 2450%num s));last case:(is_zero (C.value (cond f 2890%num) s te)).
 all: try by rewrite !fit_idempotent.
 all: case:(is_zero (Store.acc 3002%num s));first by rewrite !fit_idempotent.
 all: case:(is_zero (C.value (cond f 3223%num) s te));first by rewrite !fit_idempotent.
 all: case:(is_zero (Store.acc 3334%num s));by rewrite !fit_idempotent.
Qed.
End Runtime.
Print Assumptions advance.
End PCPredDual.
