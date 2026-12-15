From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel X0ConnectionEquations LoExpressionFacts.
Module X0Cone.





Definition driver_equation choices phase path te store (st:firrtl.LoCircuit.LoCircuit.stmt) : Prop :=
 match st with
 | Snode sink body => firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body
 | Sfcnct sink body => NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path te store sink body
 | _ => False end.
Definition x0_cone : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_16544;lo_module_0_stmt_16637;lo_module_0_stmt_56284;lo_module_0_stmt_56630;lo_module_0_stmt_55758;lo_module_0_stmt_55878;lo_module_0_stmt_55678;lo_module_0_stmt_54602;lo_module_0_stmt_51622;lo_module_0_stmt_51717;lo_module_0_stmt_54027;lo_module_0_stmt_54454;lo_module_0_stmt_55386].
Definition x0_wire_types te : Prop :=
TE.vtyp (8209%num) te = Fuint 64 /\
TE.vtyp (7846%num) te = Fuint 64 /\
TE.vtyp (8600%num) te = Fuint 64 /\
TE.vtyp (8900%num) te = Fuint 1 /\
TE.vtyp (9772%num) te = Fuint 1 /\
TE.vtyp (9914%num) te = Fuint 64 /\
TE.vtyp (9116%num) te = Fuint 64 /\
 TE.vtyp (14783%num) te = Fuint 64.
Lemma driver_legacy choices phase path te store st :
 driver_equation choices phase path te store st ->
 match st with
 | Snode sink body => firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
   TE.vtyp sink te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\
   Store.acc sink store = firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body store te)
 | Sfcnct sink body => firrtl.LoFormalExpr.LoFormalExpr.invalid_free body = true ->
   Store.acc sink store = firrtl.LoCircuit.LoCircuit.fit (TE.vtyp sink te) (firrtl.LoCircuit.LoCircuit.value body store te)
 | _ => False end.
Proof.
 destruct st; cbn [driver_equation firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation NutProof.X0ConnectionEquations.X0ConnectionEquations.final_connection_equation]; try contradiction.
 - move=> [Typ [word [Value Sink]]] Free. split; [exact Typ|].
   rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value _ choices phase path _ store te Free) in Value.
   inversion Value; subst word. exact Sink.
 - move=> [word [Value Sink]] Free.
   rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value _ choices phase path _ store te Free) in Value.
   inversion Value; subst word. exact Sink.
Qed.
Lemma value_ref v store te : firrtl.LoCircuit.LoCircuit.value (@Eref VarOrder.T v) store te = Store.acc v store.
Proof. reflexivity. Qed.
Lemma value_mux_const c n store te :
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T c)
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T n)) store te =
 match TE.vtyp n te with
 | Fuint w => if ~~ is_zero (Store.acc c store)
 then zext (Nat.max 1 w - 1) [::false] else zext (Nat.max 1 w - w) (Store.acc n store)
 | _ => [::] end.
Proof. unfold firrtl.LoCircuit.LoCircuit.value. simpl. destruct (TE.vtyp n te); reflexivity. Qed.
Lemma x0_local_value choices phase path te store :
 List.Forall (driver_equation choices phase path te store) x0_cone ->
 x0_wire_types te -> firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8603%num) store) = [::true] ->
 Store.acc (8770%num) store = [::true].
Proof.
 move=> Equations Types Commit.
inversion Equations as [|h0 t0 E0 Tail0]; subst.
inversion Tail0 as [|h1 t1 E1 Tail1]; subst.
inversion Tail1 as [|h2 t2 E2 Tail2]; subst.
inversion Tail2 as [|h3 t3 E3 Tail3]; subst.
inversion Tail3 as [|h4 t4 E4 Tail4]; subst.
inversion Tail4 as [|h5 t5 E5 Tail5]; subst.
inversion Tail5 as [|h6 t6 E6 Tail6]; subst.
inversion Tail6 as [|h7 t7 E7 Tail7]; subst.
inversion Tail7 as [|h8 t8 E8 Tail8]; subst.
inversion Tail8 as [|h9 t9 E9 Tail9]; subst.
inversion Tail9 as [|h10 t10 E10 Tail10]; subst.
inversion Tail10 as [|h11 t11 E11 Tail11]; subst.
inversion Tail11 as [|h12 t12 E12 Tail12]; subst.
have V0 := driver_legacy choices phase path te store _ E0 Logic.eq_refl.
destruct V0 as [T0 V0].
have V1 := driver_legacy choices phase path te store _ E1 Logic.eq_refl.
have V2 := driver_legacy choices phase path te store _ E2 Logic.eq_refl.
destruct V2 as [T2 V2].
have V3 := driver_legacy choices phase path te store _ E3 Logic.eq_refl.
have V4 := driver_legacy choices phase path te store _ E4 Logic.eq_refl.
destruct V4 as [T4 V4].
have V5 := driver_legacy choices phase path te store _ E5 Logic.eq_refl.
have V6 := driver_legacy choices phase path te store _ E6 Logic.eq_refl.
have V7 := driver_legacy choices phase path te store _ E7 Logic.eq_refl.
have V8 := driver_legacy choices phase path te store _ E8 Logic.eq_refl.
destruct V8 as [T8 V8].
have V9 := driver_legacy choices phase path te store _ E9 Logic.eq_refl.
destruct V9 as [T9 V9].
have V10 := driver_legacy choices phase path te store _ E10 Logic.eq_refl.
have V11 := driver_legacy choices phase path te store _ E11 Logic.eq_refl.
have V12 := driver_legacy choices phase path te store _ E12 Logic.eq_refl.
destruct V12 as [T12 V12].
destruct Types as [W0 [W1 [W2 [W3 [W4 [W5 [W6 Now]]]]]]].
cbn [lo_module_0_stmt_16544 lo_module_0_stmt_16637 lo_module_0_stmt_56284 lo_module_0_stmt_56630 lo_module_0_stmt_55758 lo_module_0_stmt_55878 lo_module_0_stmt_55678 lo_module_0_stmt_54602 lo_module_0_stmt_51622 lo_module_0_stmt_51717 lo_module_0_stmt_54027 lo_module_0_stmt_54454 lo_module_0_stmt_55386 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in *.
rewrite W0 in T2. rewrite W1 in T4. rewrite Now in T8. rewrite T8 in T9.
change (Store.acc (46002%num) store = nseq 64 false) in V0.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V1.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V2.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V3.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V4.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V5.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V6.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V7.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V8.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V9.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V10.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V11.
cbn [firrtl.LoCircuit.LoCircuit.value firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in V12.
rewrite !value_ref in V1,V2,V3,V4,V5,V6,V7,V9,V10,V11.
rewrite value_mux_const in V8.
rewrite value_binary !value_ref in V12.
cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V12.
rewrite W0 V0 in V1.
rewrite W0 V1 in V2.
rewrite W1 V2 in V3.
rewrite W1 V3 in V4.
rewrite W2 V4 in V5.
rewrite W3 Commit in V6.
rewrite W4 V6 in V7.
rewrite Now V7 in V8.
rewrite T8 V8 in V9.
rewrite W5 V9 in V10.
rewrite W6 V10 in V11.
rewrite W2 W6 V5 V11 in V12.
exact V12.
Qed.
Print Assumptions x0_local_value.
End X0Cone.
