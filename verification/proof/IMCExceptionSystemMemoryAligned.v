From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts NutCoreModel.
From NutProof Require DUTLSUMisalignmentBindings DUTLSUMisalignmentTypes DUTLSExecMisaligned
 DUTLSUFunctionWidth BooleanNodeZero ImmediatePayloadNodeSemantics.
From NutProof Require IMCExceptionSystemMemoryRow.
Module IMCExceptionSystemMemoryAligned.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Local Opaque TE.vtyp Store.acc lo_module_0_stmts LoCircuit.LoCircuit.pending.
Ltac member := apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto.
Ltac wiretype := apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;
 cbn [DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto.
Ltac typ1 := apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;
 cbn [DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto.
Ltac typ2 := apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2;
 cbn [DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto.

Section Actual.
Context {choices phase previous inputs states} (ex:edge_view choices phase previous inputs states).
Local Notation d := (lane_store ex).
Local Notation te := (view_types ex).

(* A single successful size arm suffices. Other size arms and the
   read/write and atomic enable inputs may take arbitrary values. *)
Lemma test_0 :
 Store.acc 45319%num d=from_nat 2 0 ->
 low 0 (Store.acc 44957%num d)=zeros 0 -> Store.acc 45311%num d=[::true].
Proof.
 move=> Size Low.
 have T:TE.vtyp 45319%num te=Fuint 2 by typ2.
 have [_ S]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45318%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45319%num))) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in S. cbn [LoFirrtl.type_of_fexpr] in S.
 rewrite T Size in S. change (Store.acc 45318%num d=[::true]) in S.
 have [_ M]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45311%num (@Emux VarOrder.T (@Eref VarOrder.T (45318%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in M. cbn [LoFirrtl.type_of_fexpr] in M.
 rewrite S in M. exact M.
Qed.

Lemma test_1 :
 Store.acc 45319%num d=from_nat 2 1 ->
 low 1 (Store.acc 44957%num d)=zeros 1 -> Store.acc 45310%num d=[::true].
Proof.
 move=> Size Low.
 have T:TE.vtyp 45319%num te=Fuint 2 by typ2.
 have [_ S]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45317%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45319%num))) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in S. cbn [LoFirrtl.type_of_fexpr] in S.
 rewrite T Size in S. change (Store.acc 45317%num d=[::true]) in S.
 have [TA A]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45322%num 44957%num 0 0
   (view_nodes ex 45322%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (44957%num))) ltac:(member)).
 rewrite (@low_as_extract 1 _ Logic.eq_refl) in Low. rewrite Low in A.
 have [_ E]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45316%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45322%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite TA A in E. change (Store.acc 45316%num d=[::true]) in E.
 have TEq:TE.vtyp 45316%num te=Fuint 1 by typ1.
 have [_ M]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45310%num (@Emux VarOrder.T (@Eref VarOrder.T (45317%num)) (@Eref VarOrder.T (45316%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in M. cbn [LoFirrtl.type_of_fexpr] in M.
 rewrite TEq S E in M. exact M.
Qed.

Lemma test_2 :
 Store.acc 45319%num d=from_nat 2 2 ->
 low 2 (Store.acc 44957%num d)=zeros 2 -> Store.acc 45308%num d=[::true].
Proof.
 move=> Size Low.
 have T:TE.vtyp 45319%num te=Fuint 2 by typ2.
 have [_ S]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45315%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45319%num))) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in S. cbn [LoFirrtl.type_of_fexpr] in S.
 rewrite T Size in S. change (Store.acc 45315%num d=[::true]) in S.
 have [TA A]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45321%num 44957%num 1 0
   (view_nodes ex 45321%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44957%num))) ltac:(member)).
 rewrite (@low_as_extract 2 _ Logic.eq_refl) in Low. rewrite Low in A.
 have [_ E]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45314%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45321%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite TA A in E. change (Store.acc 45314%num d=[::true]) in E.
 have TEq:TE.vtyp 45314%num te=Fuint 1 by typ1.
 have [_ M]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45308%num (@Emux VarOrder.T (@Eref VarOrder.T (45315%num)) (@Eref VarOrder.T (45314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in M. cbn [LoFirrtl.type_of_fexpr] in M.
 rewrite TEq S E in M. exact M.
Qed.

Lemma test_3 :
 Store.acc 45319%num d=from_nat 2 3 ->
 low 3 (Store.acc 44957%num d)=zeros 3 -> Store.acc 45306%num d=[::true].
Proof.
 move=> Size Low.
 have T:TE.vtyp 45319%num te=Fuint 2 by typ2.
 have [_ S]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45313%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45319%num))) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in S. cbn [LoFirrtl.type_of_fexpr] in S.
 rewrite T Size in S. change (Store.acc 45313%num d=[::true]) in S.
 have [TA A]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45320%num 44957%num 2 0
   (view_nodes ex 45320%num (@Eprim_unop VarOrder.T (Uextr 2 0) (@Eref VarOrder.T (44957%num))) ltac:(member)).
 rewrite (@low_as_extract 3 _ Logic.eq_refl) in Low. rewrite Low in A.
 have [_ E]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45312%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45320%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite TA A in E. change (Store.acc 45312%num d=[::true]) in E.
 have TEq:TE.vtyp 45312%num te=Fuint 1 by typ1.
 have [_ M]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45306%num (@Emux VarOrder.T (@Eref VarOrder.T (45313%num)) (@Eref VarOrder.T (45312%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in M. cbn [LoFirrtl.type_of_fexpr] in M.
 rewrite TEq S E in M. exact M.
Qed.

Lemma or_high sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 -> TE.vtyp rhs te=Fuint 1 ->
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T lhs) (@Eref VarOrder.T rhs)))
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 (Store.acc lhs d=[::true] \/ Store.acc rhs d=[::true]) -> Store.acc sink d=[::true].
Proof.
 move=> TL TR Pending One.
 exact (DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::] te d sink lhs rhs
   TL TR One (view_nodes ex sink _ Pending)).
Qed.

Lemma hit n :
 n=0 \/ n= 1 \/ n= 2 \/ n=3 ->
 Store.acc 45319%num d=from_nat 2 n ->
 low n (Store.acc 44957%num d)=zeros n -> Store.acc 45298%num d=[::true].
Proof.
 move=> Cases Size Low.
 have A:=or_high 45309%num 45311%num 45310%num ltac:(typ1) ltac:(typ1) ltac:(member).
 have B:=or_high 45307%num 45309%num 45308%num ltac:(typ1) ltac:(typ1) ltac:(member).
 have C:=or_high 45298%num 45307%num 45306%num ltac:(typ1) ltac:(typ1) ltac:(member).
 destruct Cases as [H|[H|[H|H]]];subst n.
 - apply C. left. apply B. left. apply A. left. exact (test_0 Size Low).
 - apply C. left. apply B. left. apply A. right. exact (test_1 Size Low).
 - apply C. left. apply B. right. exact (test_2 Size Low).
 - apply C. right. exact (test_3 Size Low).
Qed.

Theorem clear_flags :
 Store.acc 45298%num d=[::true] ->
 Store.acc 44972%num d=[::false] /\ Store.acc 44971%num d=[::false].
Proof.
 move=> Aligned.
 have T98:TE.vtyp 45298%num te=Fuint 1 by typ1.
 have T92:TE.vtyp 45292%num te=Fuint 1 by typ1.
 have [_ Alias]:=node_legacy choices phase [::] te d _ _
   (view_nodes ex 45292%num (@Eref VarOrder.T 45298%num) ltac:(member)) Logic.eq_refl.
 rewrite value_ref in Alias. cbn [LoFirrtl.type_of_fexpr] in Alias.
 rewrite T98 Aligned in Alias. change (Store.acc 45292%num d=[::true]) in Alias.
 have V45296:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::] te d
   45296%num 45292%num T92 Alias (view_nodes ex 45296%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 have V45248:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te d
   45248%num 45297%num 45296%num ltac:(typ1) ltac:(typ1) (or_intror V45296)
   (view_nodes ex 45248%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45297%num)) (@Eref VarOrder.T (45296%num))) ltac:(member)).
 have V45290:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices phase [::] te d
   45290%num 45292%num T92 Alias (view_nodes ex 45290%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 have V45247:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te d
   45247%num 45291%num 45290%num ltac:(typ1) ltac:(typ1) (or_intror V45290)
   (view_nodes ex 45247%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45291%num)) (@Eref VarOrder.T (45290%num))) ltac:(member)).
 rewrite (lane_reference_connection ex 44972%num 45248%num 1 ltac:(member) ltac:(wiretype))
   (lane_reference_connection ex 44971%num 45247%num 1 ltac:(member) ltac:(wiretype)) V45248 V45247.
 split;reflexivity.
Qed.

Lemma size_of_function n :
 Store.acc 44938%num d=zeros 3 -> Store.acc 7966%num d=from_nat 7 n ->
 Store.acc 45319%num d=extract 1 0 (from_nat 7 n).
Proof.
 move=> Idle Fn.
 have Inner:=DUTLSUFunctionWidth.DUTLSUFunctionWidth.idle_function_is_ex_function ex Idle.
 have [_ S]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te d 45319%num 44954%num 1 0
   (view_nodes ex 45319%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T 44954%num)) ltac:(member)).
 rewrite Inner Fn (fit_at_width 7 (from_nat 7 n) ltac:(by rewrite size_from_nat)) in S. exact S.
Qed.

Theorem ordinary_clear i :
 memory i -> Store.acc 44938%num d=zeros 3 ->
 Store.acc 7966%num d=from_nat 7 (function_code i) ->
 low (width_code i) (Store.acc 44957%num d)=zeros (width_code i) ->
 Store.acc 44972%num d=[::false] /\ Store.acc 44971%num d=[::false].
Proof.
 move=> Mem Idle Fn Low.
 have S:=size_of_function _ Idle Fn.
 apply clear_flags. apply (hit (width_code i)).
 - destruct i;cbn [memory width_code] in Mem |- *;intuition.
 - destruct i;exact S.
 - exact Low.
Qed.

Theorem byte_clear :
 Store.acc 44938%num d=zeros 3 ->
 (Store.acc 7966%num d=from_nat 7 0 \/ Store.acc 7966%num d=from_nat 7 4 \/ Store.acc 7966%num d=from_nat 7 8) ->
 Store.acc 44972%num d=[::false] /\ Store.acc 44971%num d=[::false].
Proof.
 move=> Idle Fn. apply clear_flags. apply (hit 0).
 - by left.
 - destruct Fn as [F|[F|F]];exact (size_of_function _ Idle F).
 - by rewrite low0.
Qed.
End Actual.
Print Assumptions hit.
Print Assumptions clear_flags.
Print Assumptions ordinary_clear.
Print Assumptions byte_clear.
End IMCExceptionSystemMemoryAligned.
