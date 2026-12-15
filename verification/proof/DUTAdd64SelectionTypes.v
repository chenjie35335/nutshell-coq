From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel DUTAdd64Cone X0ConnectionEquations X0TypeEnvironment OriginalX0Assertion.
Module DUTAdd64SelectionTypes.






(* Type dependencies deliberately omit mux selectors, comparison operands,
   extract payloads and right-shift amounts: the actual type evaluator ignores
   those when deriving these result types. No value equations are assumed. *)
Definition add64_type_positions : seq nat := [::17030;17010;17009;17011;17031;17032;17007;17018;17015;17019;17013;17014;17012;17021;17023;17033;17034;17035;17036;17037;17038;17059;17056;17060;17128;17129;17130;17131;17134;17135;17136;17137;17138;17002;17003;17004;17000;17005;17006;17040;17042;17044;17046;17048;17050;17052;17054;17061;17028].
Definition add64_type_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17030;lo_module_0_stmt_17010;lo_module_0_stmt_17009;lo_module_0_stmt_17011;lo_module_0_stmt_17031;lo_module_0_stmt_17032;lo_module_0_stmt_17007;lo_module_0_stmt_17018;lo_module_0_stmt_17015;lo_module_0_stmt_17019;lo_module_0_stmt_17013;lo_module_0_stmt_17014;lo_module_0_stmt_17012;lo_module_0_stmt_17021;lo_module_0_stmt_17023;lo_module_0_stmt_17033;lo_module_0_stmt_17034;lo_module_0_stmt_17035;lo_module_0_stmt_17036;lo_module_0_stmt_17037;lo_module_0_stmt_17038;lo_module_0_stmt_17059;lo_module_0_stmt_17056;lo_module_0_stmt_17060;lo_module_0_stmt_17128;lo_module_0_stmt_17129;lo_module_0_stmt_17130;lo_module_0_stmt_17131;lo_module_0_stmt_17134;lo_module_0_stmt_17135;lo_module_0_stmt_17136;lo_module_0_stmt_17137;lo_module_0_stmt_17138;lo_module_0_stmt_17002;lo_module_0_stmt_17003;lo_module_0_stmt_17004;lo_module_0_stmt_17000;lo_module_0_stmt_17005;lo_module_0_stmt_17006;lo_module_0_stmt_17040;lo_module_0_stmt_17042;lo_module_0_stmt_17044;lo_module_0_stmt_17046;lo_module_0_stmt_17048;lo_module_0_stmt_17050;lo_module_0_stmt_17052;lo_module_0_stmt_17054;lo_module_0_stmt_17061;lo_module_0_stmt_17028].
Definition add64_type_equations choices phase path te store :=
 List.Forall (dut_add64_node_equation choices phase path te store) add64_type_statements.
Definition add64_frontier_types te : Prop :=
 TE.vtyp (41619%num) te = Fuint 64 /\ TE.vtyp (41618%num) te = Fuint 64 /\ TE.vtyp (41614%num) te = Fuint 39.
Definition add64_required_types te : Prop :=
TE.vtyp (45839%num) te = Fuint 64 /\
TE.vtyp (45837%num) te = Fuint 64 /\
TE.vtyp (45834%num) te = Fuint 64 /\
TE.vtyp (45810%num) te = Fuint 64 /\
TE.vtyp (45829%num) te = Fuint 64 /\
TE.vtyp (45826%num) te = Fuint 64 /\
TE.vtyp (45823%num) te = Fuint 64 /\
TE.vtyp (45819%num) te = Fuint 64 /\
TE.vtyp (45812%num) te = Fuint 64 /\
TE.vtyp (45742%num) te = Fuint 64 /\
TE.vtyp (45791%num) te = Fuint 65 /\
TE.vtyp (45836%num) te = Fuint 65 /\
TE.vtyp (45833%num) te = Fuint 65 /\
TE.vtyp (45831%num) te = Fuint 65 /\
TE.vtyp (45828%num) te = Fuint 65 /\
TE.vtyp (45825%num) te = Fuint 65 /\
TE.vtyp (45822%num) te = Fuint 65 /\
TE.vtyp (45818%num) te = Fuint 65 /\
TE.vtyp (45811%num) te = Fuint 65 /\
TE.vtyp (45741%num) te = Fuint 65 /\
TE.vtyp (45821%num) te = Fuint 4.
Theorem add64_selection_types choices phase path te store :
 add64_frontier_types te -> add64_type_equations choices phase path te store ->
 add64_required_types te.
Proof.
 move=> [Src1 [Src2 PC]] Equations.
inversion Equations as [|head0 rest0 E0 Tail0]; subst.
inversion Tail0 as [|head1 rest1 E1 Tail1]; subst.
inversion Tail1 as [|head2 rest2 E2 Tail2]; subst.
inversion Tail2 as [|head3 rest3 E3 Tail3]; subst.
inversion Tail3 as [|head4 rest4 E4 Tail4]; subst.
inversion Tail4 as [|head5 rest5 E5 Tail5]; subst.
inversion Tail5 as [|head6 rest6 E6 Tail6]; subst.
inversion Tail6 as [|head7 rest7 E7 Tail7]; subst.
inversion Tail7 as [|head8 rest8 E8 Tail8]; subst.
inversion Tail8 as [|head9 rest9 E9 Tail9]; subst.
inversion Tail9 as [|head10 rest10 E10 Tail10]; subst.
inversion Tail10 as [|head11 rest11 E11 Tail11]; subst.
inversion Tail11 as [|head12 rest12 E12 Tail12]; subst.
inversion Tail12 as [|head13 rest13 E13 Tail13]; subst.
inversion Tail13 as [|head14 rest14 E14 Tail14]; subst.
inversion Tail14 as [|head15 rest15 E15 Tail15]; subst.
inversion Tail15 as [|head16 rest16 E16 Tail16]; subst.
inversion Tail16 as [|head17 rest17 E17 Tail17]; subst.
inversion Tail17 as [|head18 rest18 E18 Tail18]; subst.
inversion Tail18 as [|head19 rest19 E19 Tail19]; subst.
inversion Tail19 as [|head20 rest20 E20 Tail20]; subst.
inversion Tail20 as [|head21 rest21 E21 Tail21]; subst.
inversion Tail21 as [|head22 rest22 E22 Tail22]; subst.
inversion Tail22 as [|head23 rest23 E23 Tail23]; subst.
inversion Tail23 as [|head24 rest24 E24 Tail24]; subst.
inversion Tail24 as [|head25 rest25 E25 Tail25]; subst.
inversion Tail25 as [|head26 rest26 E26 Tail26]; subst.
inversion Tail26 as [|head27 rest27 E27 Tail27]; subst.
inversion Tail27 as [|head28 rest28 E28 Tail28]; subst.
inversion Tail28 as [|head29 rest29 E29 Tail29]; subst.
inversion Tail29 as [|head30 rest30 E30 Tail30]; subst.
inversion Tail30 as [|head31 rest31 E31 Tail31]; subst.
inversion Tail31 as [|head32 rest32 E32 Tail32]; subst.
inversion Tail32 as [|head33 rest33 E33 Tail33]; subst.
inversion Tail33 as [|head34 rest34 E34 Tail34]; subst.
inversion Tail34 as [|head35 rest35 E35 Tail35]; subst.
inversion Tail35 as [|head36 rest36 E36 Tail36]; subst.
inversion Tail36 as [|head37 rest37 E37 Tail37]; subst.
inversion Tail37 as [|head38 rest38 E38 Tail38]; subst.
inversion Tail38 as [|head39 rest39 E39 Tail39]; subst.
inversion Tail39 as [|head40 rest40 E40 Tail40]; subst.
inversion Tail40 as [|head41 rest41 E41 Tail41]; subst.
inversion Tail41 as [|head42 rest42 E42 Tail42]; subst.
inversion Tail42 as [|head43 rest43 E43 Tail43]; subst.
inversion Tail43 as [|head44 rest44 E44 Tail44]; subst.
inversion Tail44 as [|head45 rest45 E45 Tail45]; subst.
inversion Tail45 as [|head46 rest46 E46 Tail46]; subst.
inversion Tail46 as [|head47 rest47 E47 Tail47]; subst.
inversion Tail47 as [|head48 rest48 E48 Tail48]; subst.
have T0 := proj1 E0.
cbn [lo_module_0_stmt_17030 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0.
change (TE.vtyp (45839%num) te = Fuint 64) in T0.
have T1 := proj1 E1.
cbn [lo_module_0_stmt_17010 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1.
change (TE.vtyp (45860%num) te = Fuint 1) in T1.
have T2 := proj1 E2.
cbn [lo_module_0_stmt_17009 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2.
change (TE.vtyp (45801%num) te = Fuint 1) in T2.
have T3 := proj1 E3.
cbn [lo_module_0_stmt_17011 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3.
rewrite T1 T2 in T3.
change (TE.vtyp (45803%num) te = Fuint 1) in T3.
have T4 := proj1 E4.
cbn [lo_module_0_stmt_17031 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4.
rewrite T3 in T4.
change (TE.vtyp (45837%num) te = Fuint 64) in T4.
have T5 := proj1 E5.
cbn [lo_module_0_stmt_17032 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5.
rewrite T2 in T5.
change (TE.vtyp (45834%num) te = Fuint 64) in T5.
have T6 := proj1 E6.
cbn [lo_module_0_stmt_17007 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6.
rewrite Src1 Src2 in T6.
change (TE.vtyp (45810%num) te = Fuint 64) in T6.
have T7 := proj1 E7.
cbn [lo_module_0_stmt_17018 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7.
change (TE.vtyp (45856%num) te = Fuint 32) in T7.
have T8 := proj1 E8.
cbn [lo_module_0_stmt_17015 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T8.
change (TE.vtyp (45855%num) te = Fuint 32) in T8.
have T9 := proj1 E9.
cbn [lo_module_0_stmt_17019 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T9.
rewrite T7 T8 in T9.
change (TE.vtyp (45850%num) te = Fuint 64) in T9.
have T10 := proj1 E10.
cbn [lo_module_0_stmt_17013 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T10.
change (TE.vtyp (45859%num) te = Fuint 32) in T10.
have T11 := proj1 E11.
cbn [lo_module_0_stmt_17014 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T11.
rewrite T10 in T11.
change (TE.vtyp (45853%num) te = Fuint 64) in T11.
have T12 := proj1 E12.
cbn [lo_module_0_stmt_17012 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T12.
change (TE.vtyp (45852%num) te = Fuint 64) in T12.
have T13 := proj1 E13.
cbn [lo_module_0_stmt_17021 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T13.
rewrite T11 T12 in T13.
change (TE.vtyp (45849%num) te = Fuint 64) in T13.
have T14 := proj1 E14.
cbn [lo_module_0_stmt_17023 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T14.
rewrite T9 T13 in T14.
change (TE.vtyp (45844%num) te = Fuint 64) in T14.
have T15 := proj1 E15.
cbn [lo_module_0_stmt_17033 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T15.
rewrite T14 in T15.
change (TE.vtyp (45829%num) te = Fuint 64) in T15.
have T16 := proj1 E16.
cbn [lo_module_0_stmt_17034 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16.
rewrite Src1 Src2 in T16.
change (TE.vtyp (45826%num) te = Fuint 64) in T16.
have T17 := proj1 E17.
cbn [lo_module_0_stmt_17035 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T17.
rewrite Src1 Src2 in T17.
change (TE.vtyp (45823%num) te = Fuint 64) in T17.
have T18 := proj1 E18.
cbn [lo_module_0_stmt_17036 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T18.
rewrite T14 in T18.
change (TE.vtyp (45843%num) te = Fsint 64) in T18.
have T19 := proj1 E19.
cbn [lo_module_0_stmt_17037 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T19.
rewrite T18 in T19.
change (TE.vtyp (45841%num) te = Fsint 64) in T19.
have T20 := proj1 E20.
cbn [lo_module_0_stmt_17038 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T20.
rewrite T19 in T20.
change (TE.vtyp (45819%num) te = Fuint 64) in T20.
have T21 := proj1 E21.
cbn [lo_module_0_stmt_17059 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T21.
change (TE.vtyp (45815%num) te = Fuint 32) in T21.
have T22 := proj1 E22.
cbn [lo_module_0_stmt_17056 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T22.
change (TE.vtyp (45814%num) te = Fuint 32) in T22.
have T23 := proj1 E23.
cbn [lo_module_0_stmt_17060 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T23.
rewrite T21 T22 in T23.
change (TE.vtyp (45812%num) te = Fuint 64) in T23.
have T24 := proj1 E24.
cbn [lo_module_0_stmt_17128 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T24.
change (TE.vtyp (45753%num) te = Fuint 25) in T24.
have T25 := proj1 E25.
cbn [lo_module_0_stmt_17129 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T25.
rewrite T24 PC in T25.
change (TE.vtyp (45752%num) te = Fuint 64) in T25.
have T26 := proj1 E26.
cbn [lo_module_0_stmt_17130 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T26.
rewrite T25 in T26.
change (TE.vtyp (45751%num) te = Fuint 65) in T26.
have T27 := proj1 E27.
cbn [lo_module_0_stmt_17131 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T27.
rewrite T26 in T27.
change (TE.vtyp (45744%num) te = Fuint 64) in T27.
have T28 := proj1 E28.
cbn [lo_module_0_stmt_17134 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T28.
change (TE.vtyp (45748%num) te = Fuint 25) in T28.
have T29 := proj1 E29.
cbn [lo_module_0_stmt_17135 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T29.
rewrite T28 PC in T29.
change (TE.vtyp (45747%num) te = Fuint 64) in T29.
have T30 := proj1 E30.
cbn [lo_module_0_stmt_17136 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T30.
rewrite T29 in T30.
change (TE.vtyp (45746%num) te = Fuint 65) in T30.
have T31 := proj1 E31.
cbn [lo_module_0_stmt_17137 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T31.
rewrite T30 in T31.
change (TE.vtyp (45743%num) te = Fuint 64) in T31.
have T32 := proj1 E32.
cbn [lo_module_0_stmt_17138 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T32.
rewrite T27 T31 in T32.
change (TE.vtyp (45742%num) te = Fuint 64) in T32.
have T33 := proj1 E33.
cbn [lo_module_0_stmt_17002 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T33.
change (TE.vtyp (45866%num) te = Fuint 64) in T33.
have T34 := proj1 E34.
cbn [lo_module_0_stmt_17003 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T34.
rewrite Src2 T33 in T34.
change (TE.vtyp (45865%num) te = Fuint 64) in T34.
have T35 := proj1 E35.
cbn [lo_module_0_stmt_17004 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T35.
rewrite Src1 T34 in T35.
change (TE.vtyp (45864%num) te = Fuint 65) in T35.
have T36 := proj1 E36.
cbn [lo_module_0_stmt_17000 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T36.
change (TE.vtyp (45863%num) te = Fuint 1) in T36.
have T37 := proj1 E37.
cbn [lo_module_0_stmt_17005 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T37.
rewrite T35 T36 in T37.
change (TE.vtyp (45862%num) te = Fuint 66) in T37.
have T38 := proj1 E38.
cbn [lo_module_0_stmt_17006 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T38.
rewrite T37 in T38.
change (TE.vtyp (45791%num) te = Fuint 65) in T38.
have T39 := proj1 E39.
cbn [lo_module_0_stmt_17040 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T39.
rewrite T0 T38 in T39.
change (TE.vtyp (45836%num) te = Fuint 65) in T39.
have T40 := proj1 E40.
cbn [lo_module_0_stmt_17042 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T40.
rewrite T4 T39 in T40.
change (TE.vtyp (45833%num) te = Fuint 65) in T40.
have T41 := proj1 E41.
cbn [lo_module_0_stmt_17044 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T41.
rewrite T5 T40 in T41.
change (TE.vtyp (45831%num) te = Fuint 65) in T41.
have T42 := proj1 E42.
cbn [lo_module_0_stmt_17046 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T42.
rewrite T6 T41 in T42.
change (TE.vtyp (45828%num) te = Fuint 65) in T42.
have T43 := proj1 E43.
cbn [lo_module_0_stmt_17048 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T43.
rewrite T15 T42 in T43.
change (TE.vtyp (45825%num) te = Fuint 65) in T43.
have T44 := proj1 E44.
cbn [lo_module_0_stmt_17050 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T44.
rewrite T16 T43 in T44.
change (TE.vtyp (45822%num) te = Fuint 65) in T44.
have T45 := proj1 E45.
cbn [lo_module_0_stmt_17052 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T45.
rewrite T17 T44 in T45.
change (TE.vtyp (45818%num) te = Fuint 65) in T45.
have T46 := proj1 E46.
cbn [lo_module_0_stmt_17054 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T46.
rewrite T20 T45 in T46.
change (TE.vtyp (45811%num) te = Fuint 65) in T46.
have T47 := proj1 E47.
cbn [lo_module_0_stmt_17061 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T47.
rewrite T23 T46 in T47.
change (TE.vtyp (45741%num) te = Fuint 65) in T47.
have T48 := proj1 E48.
cbn [lo_module_0_stmt_17028 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T48.
change (TE.vtyp (45821%num) te = Fuint 4) in T48.
unfold add64_required_types. repeat split; assumption.
Qed.
Definition add64_frontier : seq (VarOrder.T * fgtyp) :=
 [::(41619%num,Fuint 64);(41618%num,Fuint 64);(41614%num,Fuint 39)].
Lemma add64_frontier_initial :
 all (fun kv => TE.vtyp kv.1 (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) add64_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma add64_frontier_node_frame :
 all (fun kv => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) add64_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_frame_pending identifier statements :
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) statements ->
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) (firrtl.LoCircuit.LoCircuit.pending statements).
Proof. unfold firrtl.LoCircuit.LoCircuit.pending. apply NutProof.X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem add64_frontier_from_settle choices phase path modules memories reads child fuel known store children
 final_store final_types final_known final_children :
 firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)
 known store (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) children =
 Some (final_store,final_types,final_known,final_children) ->
 add64_frontier_types final_types.
Proof.
 move=> Run.
 have Each identifier typ : List.In (identifier,typ) add64_frontier -> TE.vtyp identifier final_types = typ.
 { move=> Member.
   have Initial := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_frontier_initial Member.
   have Full := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ add64_frontier_node_frame Member.
   cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
   have Outside : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
   { apply node_frame_pending. exact Full. }
   have Frame : TE.find identifier final_types = TE.find identifier (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Run|exact Outside]. }
   have Typed := type_find_congruence _ _ _ Frame.
   by rewrite Typed Initial. }
 unfold add64_frontier_types. repeat split; apply Each; cbn [add64_frontier List.In]; tauto.
Qed.
Print Assumptions add64_selection_types.
Print Assumptions add64_frontier_from_settle.
End DUTAdd64SelectionTypes.
