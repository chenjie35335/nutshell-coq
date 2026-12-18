From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import SharedCircuitAliases FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.
Module EventInterruptCone.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition priority_zero (s:Store.t) := (is_zero (Store.acc 76008%num s) && (is_zero (Store.acc 76000%num s) && (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))))))).
Definition safe_capture s := is_zero (Store.acc 77854%num s) || priority_zero s.
Definition positions : seq nat := [::20724;20725;20726;20727;20728;20729;20730;20731;20732;21571;22555;88483].
Definition statements : seq C.stmt := [::lo_module_0_stmt_20724;lo_module_0_stmt_20725;lo_module_0_stmt_20726;lo_module_0_stmt_20727;lo_module_0_stmt_20728;lo_module_0_stmt_20729;lo_module_0_stmt_20730;lo_module_0_stmt_20731;lo_module_0_stmt_20732;lo_module_0_stmt_21571;lo_module_0_stmt_22555;lo_module_0_stmt_88483].
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma t76620 : check_wire S.table S.base 76620%num 4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma zero_zext n word : is_zero (zext n word) = is_zero word.
Proof. by rewrite /zext is_zero_cat (zeros_is_zero n) andbT. Qed.
Lemma value_unary op e store te : C.value (@Eprim_unop VarOrder.T op e) store te =
 LoFirrtl.eunop_op op (LoFirrtl.type_of_fexpr e te) (C.value e store te).
Proof.
 unfold C.value. simpl.
 destruct (expression_without_memory_preserves_register_store e Store.empty store te) as [word Value].
 by rewrite Value.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem priority : TE.vtyp 77853%num te = Fuint 4 /\ size (Store.acc 77853%num s) = 4 /\
 is_zero (Store.acc 77853%num s) = priority_zero s.
Proof.
 have [T78560 V78560]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20724 ltac:(unfold statements;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78560.
 cbn [LoFirrtl.type_of_fexpr] in T78560,V78560.
 change (TE.vtyp 78560%num te = Fuint 3) in T78560.
 have W78560:size (Store.acc 78560%num s) = 3 by rewrite V78560 fit_uint_low size_low.
 have Z78560:is_zero (Store.acc 78560%num s) = is_zero (Store.acc 76007%num s).
 { rewrite V78560. case E:(is_zero (Store.acc 76007%num s)).
  - reflexivity.
  - reflexivity. }
 have [T78559 V78559]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20725 ltac:(unfold statements;do 1 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78559.
 cbn [LoFirrtl.type_of_fexpr] in T78559,V78559.
 rewrite T78560 in T78559,V78559.
 change (TE.vtyp 78559%num te = Fuint 4) in T78559.
 have W78559:size (Store.acc 78559%num s) = 4 by rewrite V78559 fit_uint_low size_low.
 have Z78559:is_zero (Store.acc 78559%num s) = (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)).
 { rewrite V78559. case E:(is_zero (Store.acc 76003%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 1 (Store.acc 78560%num s))) = is_zero (Store.acc 76007%num s)).
    rewrite (fit_at_width 4 (zext 1 (Store.acc 78560%num s)) ltac:(by rewrite size_zext W78560)) zero_zext. exact Z78560.
  - reflexivity. }
 have [T78558 V78558]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20726 ltac:(unfold statements;do 2 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78558.
 cbn [LoFirrtl.type_of_fexpr] in T78558,V78558.
 rewrite T78559 in T78558,V78558.
 change (TE.vtyp 78558%num te = Fuint 4) in T78558.
 have W78558:size (Store.acc 78558%num s) = 4 by rewrite V78558 fit_uint_low size_low.
 have Z78558:is_zero (Store.acc 78558%num s) = ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))).
 { rewrite V78558. case E:(is_zero (Store.acc 76011%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78559%num s))) = (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78559%num s)) ltac:(by rewrite size_zext W78559)) zero_zext. exact Z78559.
  - reflexivity. }
 have [T78557 V78557]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20727 ltac:(unfold statements;do 3 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78557.
 cbn [LoFirrtl.type_of_fexpr] in T78557,V78557.
 rewrite T78558 in T78557,V78557.
 change (TE.vtyp 78557%num te = Fuint 4) in T78557.
 have W78557:size (Store.acc 78557%num s) = 4 by rewrite V78557 fit_uint_low size_low.
 have Z78557:is_zero (Store.acc 78557%num s) = (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))).
 { rewrite V78557. case E:(is_zero (Store.acc 76006%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78558%num s))) = ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78558%num s)) ltac:(by rewrite size_zext W78558)) zero_zext. exact Z78558.
  - reflexivity. }
 have [T78556 V78556]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20728 ltac:(unfold statements;do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78556.
 cbn [LoFirrtl.type_of_fexpr] in T78556,V78556.
 rewrite T78557 in T78556,V78556.
 change (TE.vtyp 78556%num te = Fuint 4) in T78556.
 have W78556:size (Store.acc 78556%num s) = 4 by rewrite V78556 fit_uint_low size_low.
 have Z78556:is_zero (Store.acc 78556%num s) = (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))).
 { rewrite V78556. case E:(is_zero (Store.acc 76002%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78557%num s))) = (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78557%num s)) ltac:(by rewrite size_zext W78557)) zero_zext. exact Z78557.
  - reflexivity. }
 have [T78555 V78555]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20729 ltac:(unfold statements;do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78555.
 cbn [LoFirrtl.type_of_fexpr] in T78555,V78555.
 rewrite T78556 in T78555,V78555.
 change (TE.vtyp 78555%num te = Fuint 4) in T78555.
 have W78555:size (Store.acc 78555%num s) = 4 by rewrite V78555 fit_uint_low size_low.
 have Z78555:is_zero (Store.acc 78555%num s) = (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))))).
 { rewrite V78555. case E:(is_zero (Store.acc 76010%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78556%num s))) = (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78556%num s)) ltac:(by rewrite size_zext W78556)) zero_zext. exact Z78556.
  - reflexivity. }
 have [T78554 V78554]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20730 ltac:(unfold statements;do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78554.
 cbn [LoFirrtl.type_of_fexpr] in T78554,V78554.
 rewrite T78555 in T78554,V78554.
 change (TE.vtyp 78554%num te = Fuint 4) in T78554.
 have W78554:size (Store.acc 78554%num s) = 4 by rewrite V78554 fit_uint_low size_low.
 have Z78554:is_zero (Store.acc 78554%num s) = (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))))).
 { rewrite V78554. case E:(is_zero (Store.acc 76004%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78555%num s))) = (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78555%num s)) ltac:(by rewrite size_zext W78555)) zero_zext. exact Z78555.
  - reflexivity. }
 have [T78553 V78553]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20731 ltac:(unfold statements;do 7 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78553.
 cbn [LoFirrtl.type_of_fexpr] in T78553,V78553.
 rewrite T78554 in T78553,V78553.
 change (TE.vtyp 78553%num te = Fuint 4) in T78553.
 have W78553:size (Store.acc 78553%num s) = 4 by rewrite V78553 fit_uint_low size_low.
 have Z78553:is_zero (Store.acc 78553%num s) = (is_zero (Store.acc 76000%num s) && (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))))))).
 { rewrite V78553. case E:(is_zero (Store.acc 76000%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78554%num s))) = (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s)))))))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78554%num s)) ltac:(by rewrite size_zext W78554)) zero_zext. exact Z78554.
  - reflexivity. }
 have [T77853 V77853]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20732 ltac:(unfold statements;do 8 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V77853.
 cbn [LoFirrtl.type_of_fexpr] in T77853,V77853.
 rewrite T78553 in T77853,V77853.
 change (TE.vtyp 77853%num te = Fuint 4) in T77853.
 have W77853:size (Store.acc 77853%num s) = 4 by rewrite V77853 fit_uint_low size_low.
 have Z77853:is_zero (Store.acc 77853%num s) = (is_zero (Store.acc 76008%num s) && (is_zero (Store.acc 76000%num s) && (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))))))).
 { rewrite V77853. case E:(is_zero (Store.acc 76008%num s)).
  - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 78553%num s))) = (is_zero (Store.acc 76000%num s) && (is_zero (Store.acc 76004%num s) && (is_zero (Store.acc 76010%num s) && (is_zero (Store.acc 76002%num s) && (is_zero (Store.acc 76006%num s) && ((~~is_zero (Store.acc 76011%num s)) || (is_zero (Store.acc 76003%num s) && is_zero (Store.acc 76007%num s))))))))).
    rewrite (fit_at_width 4 (zext 0 (Store.acc 78553%num s)) ltac:(by rewrite size_zext W78553)) zero_zext. exact Z78553.
  - reflexivity. }

 exact (conj T77853 (conj W77853 Z77853)).
Qed.
Theorem input : size (Store.acc 76621%num s) = 4 /\
 is_zero (Store.acc 76621%num s) = safe_capture s.
Proof.
 have [T [W Z]]:=priority.
 have [CaptureType Value]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21571 ltac:(unfold statements;do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite T in Value.
 split;first by rewrite Value fit_uint_low size_low.
 rewrite /safe_capture Value. case E:(is_zero (Store.acc 77854%num s)).
 - reflexivity.
 - change (is_zero (C.fit (Fuint 4) (zext 0 (Store.acc 77853%num s))) = priority_zero s).
   rewrite zext0 (fit_at_width 4 _ W). exact Z.

Qed.
Theorem reference_zero : Store.acc 13845%num s = zeros 64.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_88483 ltac:(unfold statements;do 11 right;by left))) Logic.eq_refl.

 change (Store.acc 13845%num s = zeros 64) in V. exact V.
Qed.
Theorem dut_zero : size (Store.acc 76620%num s) = 4 ->
 is_zero (Store.acc 76934%num s) = is_zero (Store.acc 76620%num s).
Proof.
 move=> Width.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_22555 ltac:(unfold statements;do 10 right;by left))) Logic.eq_refl.

 have Ty:=wire snap _ _ t76620.
 rewrite value_unary value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Ty in V.
 change (Store.acc 76934%num s = C.fit (Fuint 64)
  (if 64 < size (Store.acc 76620%num s) then Store.acc 76620%num s else zext 60 (Store.acc 76620%num s))) in V.
 rewrite Width in V.
 change (Store.acc 76934%num s = C.fit (Fuint 64) (zext 60 (Store.acc 76620%num s))) in V.
 rewrite V (fit_at_width 64 (zext 60 (Store.acc 76620%num s)) ltac:(by rewrite size_zext Width)).
 exact (zero_zext _ _).
Qed.
End Runtime.
End EventInterruptCone.
Print Assumptions EventInterruptCone.input.
Print Assumptions EventInterruptCone.reference_zero.
Print Assumptions EventInterruptCone.dut_zero.
