From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Module ReferenceComparisonArithmetic.


Definition unsigned_statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_31400;lo_module_0_stmt_31401;lo_module_0_stmt_31402;lo_module_0_stmt_31403;lo_module_0_stmt_31404].
Definition signed_statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_31323;lo_module_0_stmt_31324;lo_module_0_stmt_31325;lo_module_0_stmt_31326;lo_module_0_stmt_31327;lo_module_0_stmt_31328;lo_module_0_stmt_31329].
Lemma unsigned_actual:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)[::31400;31401;31402;31403;31404]=unsigned_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma signed_actual:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)[::31323;31324;31325;31326;31327;31328;31329]=signed_statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env Store.acc.
Lemma uint_alias choices phase path te store sink input:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eref VarOrder.T input) ->
 TE.vtyp input te=Fuint 64 ->
 TE.vtyp sink te=Fuint 64 /\Store.acc sink store=low 64(Store.acc input store).
Proof.
 move=>Equation Typ. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(TE.vtyp sink te=TE.vtyp input te)in T. rewrite Typ in T.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(TE.vtyp input te)(Store.acc input store))in Value.
 rewrite Typ dut_fit_uint_low in Value. split;assumption.
Qed.
Lemma sint_cast choices phase path te store sink input:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Ecast VarOrder.T AsSInt(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 64 ->size(Store.acc input store)=64 ->
 TE.vtyp sink te=Fsint 64 /\Store.acc sink store=Store.acc input store.
Proof.
 move=>Equation Typ Width. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fsint 64)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc input store))in Value.
 have Fit:firrtl.LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc input store)=Store.acc input store.
 { rewrite /firrtl.LoCircuit.LoCircuit.fit /= Width subnn sext0. apply take_oversize. by rewrite Width. }
 rewrite Fit in Value. split;assumption.
Qed.
Lemma bool_mux choices phase path te store sink cond bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T(@Eref VarOrder.T cond)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false])) ->
 Store.acc cond store=[::bit] ->TE.vtyp sink te=Fuint 1 /\Store.acc sink store=[::bit].
Proof.
 move=>Equation Bit. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. change(TE.vtyp sink te=Fuint 1)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(if ~~is_zero(Store.acc cond store)then[::true]else[::false]))in Value.
 rewrite Bit in Value. split;first exact T. rewrite Value. by case bit.
Qed.
Lemma pad_bool choices phase path te store sink input bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_unop VarOrder.T(Upad 64)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 1 ->Store.acc input store=[::bit] ->Store.acc sink store=zext 63[::bit].
Proof.
 move=>Equation Typ Bit. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fuint 64)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Upad 64)(TE.vtyp input te)(Store.acc input store)))in Value.
 rewrite Typ Bit in Value. rewrite Value. by case bit.
Qed.
Theorem unsigned_result choices phase path te store:
 List.Forall(dut_add64_node_equation choices phase path te store)unsigned_statements ->
 TE.vtyp 20102%num te=Fuint 64 ->TE.vtyp 22466%num te=Fuint 64 ->
 Store.acc 33745%num store=zext 63[::(to_Zpos(low 64(Store.acc 20102%num store)) <?to_Zpos(low 64(Store.acc 22466%num store)))%Z].
Proof.
 move=>Equations LeftType RightType.
 inversion Equations as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 have[LTyp Left]:=uint_alias choices phase path te store 33749%num 20102%num H0 LeftType.
 have[RTyp Right]:=uint_alias choices phase path te store 33748%num 22466%num H1 RightType.
 cbn[dut_add64_node_equation lo_module_0_stmt_31402]in H2.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ H2(Logic.eq_refl true).
 change(Store.acc 33747%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 33749%num te)(TE.vtyp 33748%num te)(Store.acc 33749%num store)(Store.acc 33748%num store)))in Value.
 rewrite LTyp RTyp in Value.
 have LSize:size(Store.acc 33749%num store)=64 by rewrite Left size_low.
 have RSize:size(Store.acc 33748%num store)=64 by rewrite Right size_low.
 change(Store.acc 33747%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp Blt(Store.acc 33749%num store)(Store.acc 33748%num store)))in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp]in Value. rewrite LSize RSize maxnn subnn !zext0 in Value.
 change(Store.acc 33747%num store=[::ltB(Store.acc 33749%num store)(Store.acc 33748%num store)])in Value.
 rewrite Left Right to_Zpos_ltB_eqn in Value.
 have[BoolType Bool]:=bool_mux choices phase path te store 33746%num 33747%num _(H3)Value.
 exact(pad_bool choices phase path te store 33745%num 33746%num _ H4 BoolType Bool).
Qed.
Theorem signed_result choices phase path te store:
 List.Forall(dut_add64_node_equation choices phase path te store)signed_statements ->
 TE.vtyp 20102%num te=Fuint 64 ->TE.vtyp 22466%num te=Fuint 64 ->
 Store.acc 33823%num store=zext 63[::(to_Z(low 64(Store.acc 20102%num store)) <?to_Z(low 64(Store.acc 22466%num store)))%Z].
Proof.
 move=>Equations LeftType RightType.
 inversion Equations as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 inversion Tail4 as[|a5 b5 H5 Tail5];subst a5 b5.
 inversion Tail5 as[|a6 b6 H6 Tail6];subst a6 b6.
 have[LTyp Left]:=uint_alias choices phase path te store 33829%num 20102%num H0 LeftType.
 have LSize:size(Store.acc 33829%num store)=64 by rewrite Left size_low.
 have[LCast LC]:=sint_cast choices phase path te store 33827%num 33829%num H1 LTyp LSize.
 have[RTyp Right]:=uint_alias choices phase path te store 33828%num 22466%num H2 RightType.
 have RSize:size(Store.acc 33828%num store)=64 by rewrite Right size_low.
 have[RCast RC]:=sint_cast choices phase path te store 33826%num 33828%num H3 RTyp RSize.
 cbn[dut_add64_node_equation lo_module_0_stmt_31327]in H4.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ H4(Logic.eq_refl true).
 change(Store.acc 33825%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 33827%num te)(TE.vtyp 33826%num te)(Store.acc 33827%num store)(Store.acc 33826%num store)))in Value.
 rewrite LCast RCast LC RC in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op]in Value. rewrite !sext0 in Value.
 change(Store.acc 33825%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_sbcmp Blt(Store.acc 33829%num store)(Store.acc 33828%num store)))in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_sbcmp]in Value. rewrite LSize RSize maxnn subnn !sext0 in Value.
 change(Store.acc 33825%num store=[::sltB(Store.acc 33829%num store)(Store.acc 33828%num store)])in Value.
 have Equal:size(Store.acc 33829%num store)=size(Store.acc 33828%num store)by rewrite LSize RSize.
 rewrite(to_Z_sltB_eqn Equal)Left Right in Value.
 have[BoolType Bool]:=bool_mux choices phase path te store 33824%num 33825%num _ H5 Value.
 exact(pad_bool choices phase path te store 33823%num 33824%num _ H6 BoolType Bool).
Qed.
End ReferenceComparisonArithmetic.
