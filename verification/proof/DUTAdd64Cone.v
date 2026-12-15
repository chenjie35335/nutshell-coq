From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
Module DAC := LoCircuit.LoCircuit.




(* ALU.scala:87-88, selected by RVI.scala ADD and ADDI (ALUOpType.add=0x40).
   The first add has 65 bits, the carry-in add 66, and tail(1) restores 65.
   Architectural extraction is the low 64 bits, not the carry bit. *)
Definition dut_add64_cone_stmts : seq DAC.stmt :=
  [:: lo_module_0_stmt_16999; lo_module_0_stmt_17000;
      lo_module_0_stmt_17001; lo_module_0_stmt_17002;
      lo_module_0_stmt_17003; lo_module_0_stmt_17004;
      lo_module_0_stmt_17005; lo_module_0_stmt_17006].
Definition dut_add64_cone_positions : seq nat :=
  [::16999;17000;17001;17002;17003;17004;17005;17006].
Example dut_add64_cone_is_actual_ast_slice :
  map (fun n => nth (@Sskip VarOrder.T) lo_module_0_stmts n)
    dut_add64_cone_positions = dut_add64_cone_stmts.
Proof. vm_compute. reflexivity. Qed.

Definition dut_add64_node_equation choices phase path te s (st : DAC.stmt) : Prop :=
  match st with
  | Snode sink body => firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te s sink body
  | _ => False end.
Definition dut_add64_driver_equations choices phase path te s :=
  List.Forall (dut_add64_node_equation choices phase path te s) dut_add64_cone_stmts.

Lemma dut_add64_node_legacy_value choices phase path te s sink body :
  firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te s sink body ->
  firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
  TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
  Store.acc sink s = DAC.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (DAC.value body s te).
Proof.
  move=> [Typ [word [Value Sink]]] Free. split; [exact Typ|].
  rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) s te Free) in Value.
  inversion Value; subst word. exact Sink.
Qed.

Lemma dut_fit_at_width width word : size word = width -> DAC.fit (Fuint width) word = word.
Proof.
  move=> Width. rewrite /DAC.fit /= Width subnn zext0.
  apply take_oversize. by rewrite Width.
Qed.

Lemma dut_fit_uint_low width word : DAC.fit (Fuint width) word = low width word.
Proof.
  case/orP: (leq_total width (size word)) => Bounds.
  - have Sub : (width - size word = 0)%nat by apply/eqP; rewrite subn_eq0.
    by rewrite /DAC.fit /= Sub zext0 /low Sub zeros0 cats0.
  - rewrite (low_oversize Bounds) /DAC.fit /=.
    rewrite take_oversize; [reflexivity|].
    by rewrite size_zext (subnKC Bounds).
Qed.

(* Reuse the library's checked full-adder arithmetic and zero-extension facts. *)
Lemma dut_extended_add_zero word : (1 <= size word)%nat ->
  firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext word [::false] = zext 1 word.
Proof.
  move=> Nonempty. apply to_Zpos_inj_ss.
  - by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext size_zext /= (maxn_idPl Nonempty) addn1.
  - rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.to_Zpos_addB_ext to_Zpos_zext.
    change (to_Zpos word + 0 = to_Zpos word)%Z. exact: Z.add_0_r.
Qed.

Definition dut_add64_extended_path left right :=
  DAC.fit (Fuint 65)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (Fuint 66)
      (DAC.fit (Fuint 66)
        (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) [::false]))).

Lemma dut_add64_extended_path_correct left right :
  size left = 64%nat -> size right = 64%nat ->
  dut_add64_extended_path left right = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right.
Proof.
  move=> Left Right.
  have SumSize : size (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right) = 65%nat.
  { by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext Left Right. }
  have WideSize : size (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right) [::false]) = 66%nat.
  { by rewrite firrtl.Firrtl_with_implicit_widths.LoFirrtl.size_addB_ext SumSize. }
  rewrite /dut_add64_extended_path (dut_fit_at_width _ _ SumSize)
    (dut_fit_at_width _ _ WideSize) dut_extended_add_zero; last by rewrite SumSize.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op]. rewrite size_zext SumSize.
  change (DAC.fit (Fuint 65) (low 65 (zext 1 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right))) = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right).
  rewrite -SumSize low_zext. apply dut_fit_at_width. reflexivity.
Qed.

Lemma dut_add64_modular_value left right :
  to_Zpos (low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) =
    ((to_Zpos left + to_Zpos right) mod 2 ^ 64)%Z.
Proof.
  rewrite -to_Zpos_mod_pow2 firrtl.Firrtl_with_implicit_widths.LoFirrtl.to_Zpos_addB_ext. reflexivity.
Qed.

(* Local arithmetic contract only: the operand wires are already selected by
   decode/forwarding. For ADD they denote rs1/rs2; for ADDI, rs1/sign-extended imm.
   Retirement, register-file correspondence and those operand-selection bridges
   are deliberately not asserted by this theorem. *)
Theorem dut_add64_adder_contract choices phase path te s left right :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (41617%num) te = Fuint 7 ->
  TE.vtyp (41619%num) te = Fuint 64 ->
  TE.vtyp (41618%num) te = Fuint 64 ->
  Store.acc (41617%num) s = from_nat 7 64 ->
  Store.acc (41619%num) s = left -> Store.acc (41618%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (45863%num) s = [::false] /\
  Store.acc (45791%num) s = firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right /\
  to_Zpos (low 64 (Store.acc (45791%num) s)) =
    ((to_Zpos left + to_Zpos right) mod 2 ^ 64)%Z.
Proof.
  move=> Equations FuncType LeftType RightType Selected LeftValue RightValue LeftSize RightSize.
  inversion Equations as [|head0 rest0 H0 Tail0]; subst head0 rest0.
  inversion Tail0 as [|head1 rest1 H1 Tail1]; subst head1 rest1.
  inversion Tail1 as [|head2 rest2 H2 Tail2]; subst head2 rest2.
  inversion Tail2 as [|head3 rest3 H3 Tail3]; subst head3 rest3.
  inversion Tail3 as [|head4 rest4 H4 Tail4]; subst head4 rest4.
  inversion Tail4 as [|head5 rest5 H5 Tail5]; subst head5 rest5.
  inversion Tail5 as [|head6 rest6 H6 Tail6]; subst head6 rest6.
  inversion Tail6 as [|head7 rest7 H7 Tail7]; subst head7 rest7.
  cbn [dut_add64_node_equation lo_module_0_stmt_16999] in H0.
  cbn [dut_add64_node_equation lo_module_0_stmt_17000] in H1.
  cbn [dut_add64_node_equation lo_module_0_stmt_17001] in H2.
  cbn [dut_add64_node_equation lo_module_0_stmt_17002] in H3.
  cbn [dut_add64_node_equation lo_module_0_stmt_17003] in H4.
  cbn [dut_add64_node_equation lo_module_0_stmt_17004] in H5.
  cbn [dut_add64_node_equation lo_module_0_stmt_17005] in H6.
  cbn [dut_add64_node_equation lo_module_0_stmt_17006] in H7.
  have [T0 V0] := dut_add64_node_legacy_value choices phase path te s _ _ H0 (Logic.eq_refl true).
  have [T1 V1] := dut_add64_node_legacy_value choices phase path te s _ _ H1 (Logic.eq_refl true).
  have [T2 V2] := dut_add64_node_legacy_value choices phase path te s _ _ H2 (Logic.eq_refl true).
  have [T3 V3] := dut_add64_node_legacy_value choices phase path te s _ _ H3 (Logic.eq_refl true).
  have [T4 V4] := dut_add64_node_legacy_value choices phase path te s _ _ H4 (Logic.eq_refl true).
  have [T5 V5] := dut_add64_node_legacy_value choices phase path te s _ _ H5 (Logic.eq_refl true).
  have [T6 V6] := dut_add64_node_legacy_value choices phase path te s _ _ H6 (Logic.eq_refl true).
  have [T7 V7] := dut_add64_node_legacy_value choices phase path te s _ _ H7 (Logic.eq_refl true).
  change (TE.vtyp (45868%num) te = Fuint 1) in T0.
  change (Store.acc (45868%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 6 6) (TE.vtyp (41617%num) te) (Store.acc (41617%num) s))) in V0.
  rewrite FuncType Selected in V0.
  change (Store.acc (45868%num) s = [::true]) in V0.
  change (TE.vtyp (45863%num) te = Fuint 1) in T1.
  change (Store.acc (45863%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (45868%num) te) (Fuint 1)
      (Store.acc (45868%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (45863%num) s = [::false]) in V1.
  change (TE.vtyp (45867%num) te = Fuint 1) in T2.
  change (Store.acc (45867%num) s = DAC.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (45863%num) te) (Store.acc (45863%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (45867%num) s = [::false]) in V2.
  change (TE.vtyp (45866%num) te = Fuint 64) in T3.
  change (Store.acc (45866%num) s = DAC.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (45867%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (45866%num) s = zeros 64) in V3.
  change (TE.vtyp (45865%num) te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr
    (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (41618%num))
      (@Eref VarOrder.T (45866%num))) te) in T4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite RightType T3 in T4.
  change (TE.vtyp (45865%num) te = Fuint 64) in T4.
  change (Store.acc (45865%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bxor
      (@Eref VarOrder.T (41618%num)) (@Eref VarOrder.T (45866%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor (TE.vtyp (41618%num) te) (TE.vtyp (45866%num) te)
      (Store.acc (41618%num) s) (Store.acc (45866%num) s))) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4. rewrite RightType T3 RightValue V3 in V4.
  change (Store.acc (45865%num) s = DAC.fit (Fuint 64)
    (xorB (zext 0 right) (zext 0 (zeros 64)))) in V4.
  rewrite !zext0 in V4.
  have XorZero : xorB right (zeros 64) = right.
  { by rewrite -RightSize xorBC xor0B. }
  rewrite XorZero (dut_fit_at_width _ _ RightSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (45864%num) te = Fuint 65) in T5.
  change (Store.acc (45864%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (41619%num)) (@Eref VarOrder.T (45865%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (41619%num) te) (TE.vtyp (45865%num) te)
      (Store.acc (41619%num) s) (Store.acc (45865%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (45864%num) s = DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (45862%num) te = Fuint 66) in T6.
  change (Store.acc (45862%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (45864%num)) (@Eref VarOrder.T (45863%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (45864%num) te) (TE.vtyp (45863%num) te)
      (Store.acc (45864%num) s) (Store.acc (45863%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (45862%num) s = DAC.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (DAC.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)) [::false])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (45791%num) te = Fuint 65) in T7.
  change (Store.acc (45791%num) s = DAC.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (45862%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (45862%num) te) (Store.acc (45862%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (45791%num) s = dut_add64_extended_path left right) in V7.
  rewrite (dut_add64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_add64_modular_value left right).
Qed.

Print Assumptions dut_add64_cone_is_actual_ast_slice.
Print Assumptions dut_add64_extended_path_correct.
Print Assumptions dut_add64_adder_contract.

Lemma dut_add64_low_matches_word_add left right :
  size left = 64%nat -> size right = 64%nat ->
  low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right) = addB left right.
Proof.
  move=> Left Right. have EqualSize : size left = size right by rewrite Left Right.
  apply to_Zpos_inj_ss.
  - by rewrite size_low size_addB Left Right.
  - rewrite dut_add64_modular_value (to_Zpos_addB' EqualSize) Left. reflexivity.
Qed.

(* The common reference ADD/ADDI arithmetic expression is an extended addition
   followed by the 64-bit destination fit. No reference register history is
   assumed here; this connects the selected operand operation only. *)
Lemma dut_add64_reference_operation left right :
  DAC.fit (Fuint 64) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (Fuint 64) (Fuint 64) left right) =
  low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right).
Proof. exact (dut_fit_uint_low 64 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left right)). Qed.

Print Assumptions dut_add64_low_matches_word_add.
Print Assumptions dut_add64_reference_operation.
