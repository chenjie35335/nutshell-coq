From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutFixed Require Import TLBAddressBindings.
Import AddressBindings.
Module AddressQueue.

(* In a one-entry flow queue the two pointers are constant and equal.
   Empty routes the incoming bits even when enq.valid is low. A full
   queue uses the old RAM word even on simultaneous retire and replace. *)
Definition empty_flag (v:bits) :=
 zext (maxn (size v) 1 - size v) v == zext (maxn (size v) 1 - 1) [::false].
Lemma empty_bit b : empty_flag [::b] = ~~ b.
Proof. by case: b. Qed.
Definition queue_word (s:Store.t) full ram :=
 C.fit (Fuint 64) (if empty_flag (Store.acc full s) then Store.acc 4278%num s else Store.acc ram s).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma walker_input :
 Store.acc 9655%num s = C.fit (Fuint 64) (Store.acc 4278%num s).
Proof.
 rewrite (connected snap 9655%num 9036%num 64 ltac:(unfold fields; do 16 right; by left) ltac:(unfold statements; do 7 right; by left)).
 rewrite (connected snap 9036%num 9035%num 64 ltac:(unfold fields; do 15 right; by left) ltac:(unfold statements; do 6 right; by left)).
 rewrite (copied snap 9035%num 8257%num 64 (typ snap 8257%num 64 ltac:(unfold fields; do 14 right; by left)) ltac:(unfold statements; do 5 right; by left)).
 rewrite (connected snap 8257%num 1046%num 64 ltac:(unfold fields; do 14 right; by left) ltac:(unfold statements; do 4 right; by left)).
 rewrite (connected snap 1046%num 1045%num 64 ltac:(unfold fields; do 13 right; by left) ltac:(unfold statements; do 3 right; by left)).
 rewrite (copied snap 1045%num 1753%num 64 (typ snap 1753%num 64 ltac:(unfold fields; do 12 right; by left)) ltac:(unfold statements; do 2 right; by left)).
 rewrite (connected snap 1753%num 3637%num 64 ltac:(unfold fields; do 12 right; by left) ltac:(unfold statements; do 1 right; by left)).
 rewrite (connected snap 3637%num 4278%num 64 ltac:(unfold fields; do 11 right; by left) ltac:(unfold statements; do 0 right; by left)).
 by rewrite !fit_idempotent.
Qed.
Lemma dequeue_2 :
 Store.acc 10662%num s = queue_word s 10713%num 10766%num.
Proof.
 have [T10779 V10779] := node_legacy choices phase [::] te s 10779%num _
   (S.nodes snap 10779%num _ (member lo_module_0_stmt_91649 ltac:(unfold statements; do 8 right; by left))) Logic.eq_refl.
 have [T10761 V10761] := node_legacy choices phase [::] te s 10761%num _
   (S.nodes snap 10761%num _ (member lo_module_0_stmt_91650 ltac:(unfold statements; do 9 right; by left))) Logic.eq_refl.
 have [T10760 V10760] := node_legacy choices phase [::] te s 10760%num _
   (S.nodes snap 10760%num _ (member lo_module_0_stmt_91651 ltac:(unfold statements; do 10 right; by left))) Logic.eq_refl.
 have [T10758 V10758] := node_legacy choices phase [::] te s 10758%num _
   (S.nodes snap 10758%num _ (member lo_module_0_stmt_91652 ltac:(unfold statements; do 11 right; by left))) Logic.eq_refl.
 have [T10778 V10778] := node_legacy choices phase [::] te s 10778%num _
   (S.nodes snap 10778%num _ (member lo_module_0_stmt_91653 ltac:(unfold statements; do 12 right; by left))) Logic.eq_refl.
 have [T10764 V10764] := node_legacy choices phase [::] te s 10764%num _
   (S.nodes snap 10764%num _ (member lo_module_0_stmt_91654 ltac:(unfold statements; do 13 right; by left))) Logic.eq_refl.
 have [T10750 V10750] := node_legacy choices phase [::] te s 10750%num _
   (S.nodes snap 10750%num _ (member lo_module_0_stmt_91676 ltac:(unfold statements; do 15 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10779%num te = Fuint 1) in T10779.
 change (Store.acc 10779%num s = [::false]) in V10779.
 cbn [LoFirrtl.type_of_fexpr] in T10761, T10760, V10761, V10760.
 rewrite T10779 in T10761, T10760.
 rewrite T10779 value_ref V10779 in V10761, V10760.
 change (TE.vtyp 10758%num te = Fuint 1) in T10758.
 change (TE.vtyp 10778%num te = Fuint 1) in T10778.
 rewrite value_binary in V10758. rewrite value_binary in V10778. rewrite value_binary in V10764.
 cbn [LoFirrtl.type_of_fexpr] in V10758, V10778, V10764.
 rewrite T10761 T10760 !value_ref V10761 V10760 in V10758.
 change (Store.acc 10758%num s = [::true]) in V10758.
 have T10713 := (typ snap 10713%num 1 ltac:(unfold fields; do 5 right; by left)).
 rewrite T10713 value_ref value_literal in V10778.
 change (Store.acc 10778%num s = [::empty_flag (Store.acc 10713%num s)]) in V10778.
 rewrite T10758 T10778 !value_ref V10758 V10778 in V10764.
 rewrite (value_mux64 (@Eref VarOrder.T 10764%num) (@Eref VarOrder.T 10121%num) (@Eref VarOrder.T 10766%num) s te (typ snap 10121%num 64 ltac:(unfold fields; do 17 right; by left)) (typ snap 10766%num 64 ltac:(unfold fields; do 6 right; by left))) in V10750.
 cbn [LoFirrtl.type_of_fexpr] in V10750.
 rewrite (typ snap 10121%num 64 ltac:(unfold fields; do 17 right; by left)) (typ snap 10766%num 64 ltac:(unfold fields; do 6 right; by left)) !value_ref V10764 in V10750.
 rewrite (connected snap 10662%num 10750%num 64 ltac:(unfold fields; do 18 right; by left) ltac:(unfold statements; do 16 right; by left)) V10750 (connected snap 10121%num 9655%num 64 ltac:(unfold fields; do 17 right; by left) ltac:(unfold statements; do 14 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10713%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4278%num s)))) =
    C.fit (Fuint 64) (Store.acc 4278%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10766%num s)) =
    C.fit (Fuint 64) (Store.acc 10766%num s)). by rewrite !fit_idempotent.
Qed.
Lemma dequeue_1 :
 Store.acc 10668%num s = queue_word s 10784%num 10837%num.
Proof.
 have [T10850 V10850] := node_legacy choices phase [::] te s 10850%num _
   (S.nodes snap 10850%num _ (member lo_module_0_stmt_91565 ltac:(unfold statements; do 20 right; by left))) Logic.eq_refl.
 have [T10832 V10832] := node_legacy choices phase [::] te s 10832%num _
   (S.nodes snap 10832%num _ (member lo_module_0_stmt_91566 ltac:(unfold statements; do 21 right; by left))) Logic.eq_refl.
 have [T10831 V10831] := node_legacy choices phase [::] te s 10831%num _
   (S.nodes snap 10831%num _ (member lo_module_0_stmt_91567 ltac:(unfold statements; do 22 right; by left))) Logic.eq_refl.
 have [T10829 V10829] := node_legacy choices phase [::] te s 10829%num _
   (S.nodes snap 10829%num _ (member lo_module_0_stmt_91568 ltac:(unfold statements; do 23 right; by left))) Logic.eq_refl.
 have [T10849 V10849] := node_legacy choices phase [::] te s 10849%num _
   (S.nodes snap 10849%num _ (member lo_module_0_stmt_91569 ltac:(unfold statements; do 24 right; by left))) Logic.eq_refl.
 have [T10835 V10835] := node_legacy choices phase [::] te s 10835%num _
   (S.nodes snap 10835%num _ (member lo_module_0_stmt_91570 ltac:(unfold statements; do 25 right; by left))) Logic.eq_refl.
 have [T10821 V10821] := node_legacy choices phase [::] te s 10821%num _
   (S.nodes snap 10821%num _ (member lo_module_0_stmt_91592 ltac:(unfold statements; do 27 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10850%num te = Fuint 1) in T10850.
 change (Store.acc 10850%num s = [::false]) in V10850.
 cbn [LoFirrtl.type_of_fexpr] in T10832, T10831, V10832, V10831.
 rewrite T10850 in T10832, T10831.
 rewrite T10850 value_ref V10850 in V10832, V10831.
 change (TE.vtyp 10829%num te = Fuint 1) in T10829.
 change (TE.vtyp 10849%num te = Fuint 1) in T10849.
 rewrite value_binary in V10829. rewrite value_binary in V10849. rewrite value_binary in V10835.
 cbn [LoFirrtl.type_of_fexpr] in V10829, V10849, V10835.
 rewrite T10832 T10831 !value_ref V10832 V10831 in V10829.
 change (Store.acc 10829%num s = [::true]) in V10829.
 have T10784 := (typ snap 10784%num 1 ltac:(unfold fields; do 7 right; by left)).
 rewrite T10784 value_ref value_literal in V10849.
 change (Store.acc 10849%num s = [::empty_flag (Store.acc 10784%num s)]) in V10849.
 rewrite T10829 T10849 !value_ref V10829 V10849 in V10835.
 rewrite (value_mux64 (@Eref VarOrder.T 10835%num) (@Eref VarOrder.T 10130%num) (@Eref VarOrder.T 10837%num) s te (typ snap 10130%num 64 ltac:(unfold fields; do 21 right; by left)) (typ snap 10837%num 64 ltac:(unfold fields; do 8 right; by left))) in V10821.
 cbn [LoFirrtl.type_of_fexpr] in V10821.
 rewrite (typ snap 10130%num 64 ltac:(unfold fields; do 21 right; by left)) (typ snap 10837%num 64 ltac:(unfold fields; do 8 right; by left)) !value_ref V10835 in V10821.
 rewrite (connected snap 10668%num 10821%num 64 ltac:(unfold fields; do 22 right; by left) ltac:(unfold statements; do 28 right; by left)) V10821 (connected snap 10130%num 9655%num 64 ltac:(unfold fields; do 21 right; by left) ltac:(unfold statements; do 26 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10784%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4278%num s)))) =
    C.fit (Fuint 64) (Store.acc 4278%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10837%num s)) =
    C.fit (Fuint 64) (Store.acc 10837%num s)). by rewrite !fit_idempotent.
Qed.
Lemma dequeue_0 :
 Store.acc 10673%num s = queue_word s 10855%num 10908%num.
Proof.
 have [T10921 V10921] := node_legacy choices phase [::] te s 10921%num _
   (S.nodes snap 10921%num _ (member lo_module_0_stmt_91481 ltac:(unfold statements; do 32 right; by left))) Logic.eq_refl.
 have [T10903 V10903] := node_legacy choices phase [::] te s 10903%num _
   (S.nodes snap 10903%num _ (member lo_module_0_stmt_91482 ltac:(unfold statements; do 33 right; by left))) Logic.eq_refl.
 have [T10902 V10902] := node_legacy choices phase [::] te s 10902%num _
   (S.nodes snap 10902%num _ (member lo_module_0_stmt_91483 ltac:(unfold statements; do 34 right; by left))) Logic.eq_refl.
 have [T10900 V10900] := node_legacy choices phase [::] te s 10900%num _
   (S.nodes snap 10900%num _ (member lo_module_0_stmt_91484 ltac:(unfold statements; do 35 right; by left))) Logic.eq_refl.
 have [T10920 V10920] := node_legacy choices phase [::] te s 10920%num _
   (S.nodes snap 10920%num _ (member lo_module_0_stmt_91485 ltac:(unfold statements; do 36 right; by left))) Logic.eq_refl.
 have [T10906 V10906] := node_legacy choices phase [::] te s 10906%num _
   (S.nodes snap 10906%num _ (member lo_module_0_stmt_91486 ltac:(unfold statements; do 37 right; by left))) Logic.eq_refl.
 have [T10892 V10892] := node_legacy choices phase [::] te s 10892%num _
   (S.nodes snap 10892%num _ (member lo_module_0_stmt_91508 ltac:(unfold statements; do 39 right; by left))) Logic.eq_refl.
 change (TE.vtyp 10921%num te = Fuint 1) in T10921.
 change (Store.acc 10921%num s = [::false]) in V10921.
 cbn [LoFirrtl.type_of_fexpr] in T10903, T10902, V10903, V10902.
 rewrite T10921 in T10903, T10902.
 rewrite T10921 value_ref V10921 in V10903, V10902.
 change (TE.vtyp 10900%num te = Fuint 1) in T10900.
 change (TE.vtyp 10920%num te = Fuint 1) in T10920.
 rewrite value_binary in V10900. rewrite value_binary in V10920. rewrite value_binary in V10906.
 cbn [LoFirrtl.type_of_fexpr] in V10900, V10920, V10906.
 rewrite T10903 T10902 !value_ref V10903 V10902 in V10900.
 change (Store.acc 10900%num s = [::true]) in V10900.
 have T10855 := (typ snap 10855%num 1 ltac:(unfold fields; do 9 right; by left)).
 rewrite T10855 value_ref value_literal in V10920.
 change (Store.acc 10920%num s = [::empty_flag (Store.acc 10855%num s)]) in V10920.
 rewrite T10900 T10920 !value_ref V10900 V10920 in V10906.
 rewrite (value_mux64 (@Eref VarOrder.T 10906%num) (@Eref VarOrder.T 10139%num) (@Eref VarOrder.T 10908%num) s te (typ snap 10139%num 64 ltac:(unfold fields; do 25 right; by left)) (typ snap 10908%num 64 ltac:(unfold fields; do 10 right; by left))) in V10892.
 cbn [LoFirrtl.type_of_fexpr] in V10892.
 rewrite (typ snap 10139%num 64 ltac:(unfold fields; do 25 right; by left)) (typ snap 10908%num 64 ltac:(unfold fields; do 10 right; by left)) !value_ref V10906 in V10892.
 rewrite (connected snap 10673%num 10892%num 64 ltac:(unfold fields; do 26 right; by left) ltac:(unfold statements; do 40 right; by left)) V10892 (connected snap 10139%num 9655%num 64 ltac:(unfold fields; do 25 right; by left) ltac:(unfold statements; do 38 right; by left)) (walker_input) /queue_word.
 case: (empty_flag (Store.acc 10855%num s)).
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 4278%num s)))) =
    C.fit (Fuint 64) (Store.acc 4278%num s)). by rewrite !fit_idempotent.
 - change (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc 10908%num s)) =
    C.fit (Fuint 64) (Store.acc 10908%num s)). by rewrite !fit_idempotent.
Qed.
End Runtime.
End AddressQueue.
