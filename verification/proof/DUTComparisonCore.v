From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTSub64Cone.
From NutProof Require DUTSubtractAdder ALUComparisonMath ALUExtendedSubtractionMath ALUXorSignMath.
Module DUTComparisonCore.



Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17007;lo_module_0_stmt_17008;lo_module_0_stmt_17009;lo_module_0_stmt_17010;lo_module_0_stmt_17011].
Definition positions:seq nat:=[::17007;17008;17009;17010;17011].
Lemma actual_ast_slice:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Definition equations choices phase path te store:=List.Forall(dut_add64_node_equation choices phase path te store)statements.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env Store.acc.
Theorem comparison_core choices phase path te s left right function:
 dut_add64_driver_equations choices phase path te s ->equations choices phase path te s ->
 TE.vtyp 41617%num te=Fuint 7 ->TE.vtyp 41619%num te=Fuint 64 ->TE.vtyp 41618%num te=Fuint 64 ->TE.vtyp 45791%num te=Fuint 65 ->
 Store.acc 41617%num s=function ->extract 6 6 function=[::false] ->
 Store.acc 41619%num s=left ->Store.acc 41618%num s=right ->size left=64 ->size right=64 ->
 Store.acc 45801%num s=[::(to_Zpos left <?to_Zpos right)%Z] /\
 Store.acc 45803%num s=[::(to_Z left <?to_Z right)%Z].
Proof.
 move=>Driver Core FuncType LeftType RightType AdderType Function BitClear LeftValue RightValue LeftSize RightSize.
 have[Flip[Adder Mod]]:=DUTSubtractAdder.DUTSubtractAdder.actual_subtract_adder_contract choices phase path te s left right function Driver FuncType LeftType RightType Function BitClear LeftValue RightValue LeftSize RightSize.
 have Equal:size left=size right by rewrite LeftSize RightSize.
 have Raw:Store.acc 45791%num s=NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right.
 { have E:=NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract_is_carry_result left right Equal.
   rewrite /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract LeftSize in E. by rewrite Adder /dut_sub64_result65 E. }
 unfold equations,statements in Core.
 inversion Core as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 cbn[dut_add64_node_equation lo_module_0_stmt_17007]in H0.
 cbn[dut_add64_node_equation lo_module_0_stmt_17008]in H1.
 cbn[dut_add64_node_equation lo_module_0_stmt_17009]in H2.
 cbn[dut_add64_node_equation lo_module_0_stmt_17010]in H3.
 cbn[dut_add64_node_equation lo_module_0_stmt_17011]in H4.
 have[T0 V0]:=dut_add64_node_legacy_value choices phase path te s _ _ H0(Logic.eq_refl true).
 have[T1 V1]:=dut_add64_node_legacy_value choices phase path te s _ _ H1(Logic.eq_refl true).
 have[T2 V2]:=dut_add64_node_legacy_value choices phase path te s _ _ H2(Logic.eq_refl true).
 have[T3 V3]:=dut_add64_node_legacy_value choices phase path te s _ _ H3(Logic.eq_refl true).
 have[T4 V4]:=dut_add64_node_legacy_value choices phase path te s _ _ H4(Logic.eq_refl true).
 rewrite -T0 in V0. rewrite -T1 in V1. rewrite -T2 in V2. rewrite -T3 in V3. rewrite -T4 in V4.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T0. rewrite LeftType RightType in T0.
 change(TE.vtyp 45810%num te=Fuint 64)in T0.
 rewrite T0 in V0.
 change(Store.acc 45810%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor(TE.vtyp 41619%num te)(TE.vtyp 41618%num te)(Store.acc 41619%num s)(Store.acc 41618%num s)))in V0.
 rewrite LeftType RightType LeftValue RightValue in V0.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op]in V0. rewrite !zext0 in V0.
 change(Store.acc 45810%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(xorB left right))in V0.
 have XorSize:size(xorB left right)=64 by rewrite size_xorB LeftSize RightSize maxnn.
 rewrite(dut_fit_at_width _ _ XorSize)in V0.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T1.
 change(TE.vtyp 45861%num te=Fuint 1)in T1.
 rewrite T1 in V1.
 change(Store.acc 45861%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr 64 64)(TE.vtyp 45791%num te)(Store.acc 45791%num s)))in V1.
 rewrite AdderType Raw in V1.
 change(Store.acc 45861%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 64 64(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right)))in V1.
 have CarrySize:size(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right)=65 by rewrite /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result size_rcons size_adcB size_invB LeftSize RightSize.
 have CarryExtract:=extract_msb(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right). rewrite CarrySize /= in CarryExtract.
 rewrite CarryExtract /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result msb_rcons in V1.
 change(Store.acc 45861%num s=[::(adcB true left(invB right)).1])in V1.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T2.
 change(TE.vtyp 45801%num te=Fuint 1)in T2.
 rewrite T2 in V2.
 change(Store.acc 45801%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(TE.vtyp 45861%num te)(Fuint 1)(Store.acc 45861%num s)[::false]))in V2.
 rewrite T1 V1 in V2.
 have Unsigned:Store.acc 45801%num s=[:: ~~(adcB true left(invB right)).1].
 { rewrite V2. by case:(adcB true left(invB right)).1. }
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T3.
 change(TE.vtyp 45860%num te=Fuint 1)in T3.
 rewrite T3 in V3.
 change(Store.acc 45860%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr 63 63)(TE.vtyp 45810%num te)(Store.acc 45810%num s)))in V3.
 rewrite T0 V0 in V3.
 change(Store.acc 45860%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(xorB left right)))in V3.
 rewrite(ALUXorSignMath.ALUXorSignMath.sign_extract64 left right LeftSize RightSize)in V3.
 change(Store.acc 45860%num s=[::xorb(msb left)(msb right)])in V3.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T4. rewrite T3 T2 in T4.
 change(TE.vtyp 45803%num te=Fuint 1)in T4. rewrite T4 in V4.
 change(Store.acc 45803%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor(TE.vtyp 45860%num te)(TE.vtyp 45801%num te)(Store.acc 45860%num s)(Store.acc 45801%num s)))in V4.
 rewrite T3 T2 V3 Unsigned in V4.
 have Signed:Store.acc 45803%num s=[::xorb(xorb(msb left)(msb right))(~~(adcB true left(invB right)).1)].
 { rewrite V4. by case:(msb left);case:(msb right);case:(adcB true left(invB right)).1. }
 split.
 - by rewrite Unsigned(ALUComparisonMath.ALUComparisonMath.unsigned_from_subtract_carry left right Equal).
 - by rewrite Signed(ALUComparisonMath.ALUComparisonMath.signed_from_subtract_carry left right Equal).
Qed.
End DUTComparisonCore.
