From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutProof Require Import DecoderMaskSemantics.
Module CSRPortTvalFlags.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortVector.EventPortVector EventPortReferenceVector.EventPortReferenceVector
 DecoderMaskSemantics.DecoderMaskSemantics CSRPortData.CSRPortData.
Definition loc:= [::74879;74885;74891;74897;74898;74899;63898;63899;63905;63906;63907].
Definition ops:= [::lo_module_0_stmt_74879;lo_module_0_stmt_74885;lo_module_0_stmt_74891;lo_module_0_stmt_74897;lo_module_0_stmt_74898;lo_module_0_stmt_74899;lo_module_0_stmt_63898;lo_module_0_stmt_63899;lo_module_0_stmt_63905;lo_module_0_stmt_63906;lo_module_0_stmt_63907].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Definition decoded s code :=
 active s 31048%num=(code== 2) /\
 active s 31051%num=(code== 1) /\
 active s 31054%num=(code== 3) /\
 active s 31056%num=(code== 11) /\
 active s 31058%num=(code== 6) /\
 active s 31059%num=(code== 4) /\
 active s 41132%num=(code== 2) /\
 active s 41135%num=(code== 1) /\
 active s 41137%num=(code== 11) /\
 active s 41139%num=(code== 6) /\
 active s 41140%num=(code== 4).
Lemma single b : ~~is_zero [::b]=b.
Proof. by destruct b. Qed.
Theorem checked {choices phase states st te} (snap:S.snapshot choices phase states st te) m :
 let y:=C.current_values st in flags m y -> decoded y (cause m).
Proof.
 move=> y Flags.
 have [Ty Val]:=priority snap m Flags.
 have Wide:size (Store.acc 19341%num (C.current_values st)) = 6 by rewrite Val size_from_nat.
 have E31048:=S.nodes snap _ _ (member lo_module_0_stmt_74879 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31048:=equal_literal_node _ _ _ _ _ _ _ 6 2 (from_nat 2 2) Logic.eq_refl Logic.eq_refl Wide Ty E31048.
 have E31051:=S.nodes snap _ _ (member lo_module_0_stmt_74885 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31051:=equal_literal_node _ _ _ _ _ _ _ 6 1 (from_nat 1 1) Logic.eq_refl Logic.eq_refl Wide Ty E31051.
 have E31054:=S.nodes snap _ _ (member lo_module_0_stmt_74891 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31054:=equal_literal_node _ _ _ _ _ _ _ 6 2 (from_nat 2 3) Logic.eq_refl Logic.eq_refl Wide Ty E31054.
 have E31056:=S.nodes snap _ _ (member lo_module_0_stmt_74897 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31056:=equal_literal_node _ _ _ _ _ _ _ 6 4 (from_nat 4 11) Logic.eq_refl Logic.eq_refl Wide Ty E31056.
 have E31058:=S.nodes snap _ _ (member lo_module_0_stmt_74898 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31058:=equal_literal_node _ _ _ _ _ _ _ 6 3 (from_nat 3 6) Logic.eq_refl Logic.eq_refl Wide Ty E31058.
 have E31059:=S.nodes snap _ _ (member lo_module_0_stmt_74899 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V31059:=equal_literal_node _ _ _ _ _ _ _ 6 3 (from_nat 3 4) Logic.eq_refl Logic.eq_refl Wide Ty E31059.
 have E41132:=S.nodes snap _ _ (member lo_module_0_stmt_63898 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V41132:=equal_literal_node _ _ _ _ _ _ _ 6 2 (from_nat 2 2) Logic.eq_refl Logic.eq_refl Wide Ty E41132.
 have E41135:=S.nodes snap _ _ (member lo_module_0_stmt_63899 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V41135:=equal_literal_node _ _ _ _ _ _ _ 6 1 (from_nat 1 1) Logic.eq_refl Logic.eq_refl Wide Ty E41135.
 have E41137:=S.nodes snap _ _ (member lo_module_0_stmt_63905 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V41137:=equal_literal_node _ _ _ _ _ _ _ 6 4 (from_nat 4 11) Logic.eq_refl Logic.eq_refl Wide Ty E41137.
 have E41139:=S.nodes snap _ _ (member lo_module_0_stmt_63906 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V41139:=equal_literal_node _ _ _ _ _ _ _ 6 3 (from_nat 3 6) Logic.eq_refl Logic.eq_refl Wide Ty E41139.
 have E41140:=S.nodes snap _ _ (member lo_module_0_stmt_63907 ltac:(unfold ops;repeat first [left;reflexivity|right])).
 have V41140:=equal_literal_node _ _ _ _ _ _ _ 6 3 (from_nat 3 4) Logic.eq_refl Logic.eq_refl Wide Ty E41140.
 unfold decoded,y,active. rewrite V31048 V31051 V31054 V31056 V31058 V31059 V41132 V41135 V41137 V41139 V41140 Val !single.
 repeat split;unfold cause;split_priority m.
Qed.
Print Assumptions checked.
End CSRPortTvalFlags.
