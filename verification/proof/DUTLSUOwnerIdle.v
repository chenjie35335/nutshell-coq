From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUOwnerIdleBindings DUTLSUOwnerStateBindings RFWriteCone LoExpressionFacts DUTAdd64Cone.
Module DUTLSUOwnerIdle.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac idle_member := apply DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.member_pending;
 cbn [DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.statements List.In]; tauto.
Ltac idle_type := apply DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.wire_type;
 cbn [DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.wires List.In]; tauto.
Lemma fit_and_false word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] word)=[::false].
Proof. rewrite dut_fit_uint_low. destruct word; first reflexivity. by rewrite andB_cons low_cons low0. Qed.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Theorem idle_no_input_node choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false] ->
 Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 TE.vtyp (44937%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 Store.acc (44937%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false;false;false].
Proof.
 move=> Idle NoInput.
 have T41573:TE.vtyp (41573%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by idle_type.
 have T44938:TE.vtyp (44938%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by idle_type.
 have T45169 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45169%num) (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45169.
 rewrite ?T41573 ?T44938 in T45169.
 cbn in T45169.
 have T45168 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45168%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45170%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45168.
 rewrite ?T41573 ?T44938 ?T45169 in T45168.
 cbn in T45168.
 have T45166 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45166%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45169%num)) (@Eref VarOrder.T (45168%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45166.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 in T45166.
 cbn in T45166.
 have T45165 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45165%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45167%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45165.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 in T45165.
 cbn in T45165.
 have T45164 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45164%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45166%num)) (@Eref VarOrder.T (45165%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45164.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 in T45164.
 cbn in T45164.
 have T44968 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44968%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T44968.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 in T44968.
 cbn in T44968.
 have T45163 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45163%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45163.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 in T45163.
 cbn in T45163.
 have T44989 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44989%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45163%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T44989.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 in T44989.
 cbn in T44989.
 have T45162 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45162%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45162.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 in T45162.
 cbn in T45162.
 have T44996 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44996%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45162%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T44996.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 in T44996.
 cbn in T44996.
 have T44911 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44911%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T44911.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 in T44911.
 cbn in T44911.
 have T45148 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45148%num) (@Emux VarOrder.T (@Eref VarOrder.T (44968%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45148.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 in T45148.
 cbn in T45148.
 have T45146 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45146%num) (@Emux VarOrder.T (@Eref VarOrder.T (44989%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (45148%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45146.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 in T45146.
 cbn in T45146.
 have T45147 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45147%num) (@Emux VarOrder.T (@Eref VarOrder.T (44995%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45147.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 in T45147.
 cbn in T45147.
 have T45018 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45018%num) (@Emux VarOrder.T (@Eref VarOrder.T (44996%num)) (@Eref VarOrder.T (45147%num)) (@Eref VarOrder.T (45146%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45018.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 in T45018.
 cbn in T45018.
 have T45033 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45033%num) (@Emux VarOrder.T (@Eref VarOrder.T (45136%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45033.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 in T45033.
 cbn in T45033.
 have T45046 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45046%num) (@Emux VarOrder.T (@Eref VarOrder.T (45128%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45046.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 in T45046.
 cbn in T45046.
 have T45066 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45066%num) (@Emux VarOrder.T (@Eref VarOrder.T (45113%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45066.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 in T45066.
 cbn in T45066.
 have T45079 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45079%num) (@Emux VarOrder.T (@Eref VarOrder.T (45105%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45079.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 in T45079.
 cbn in T45079.
 have T45091 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45091%num) (@Emux VarOrder.T (@Eref VarOrder.T (45096%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45091.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 in T45091.
 cbn in T45091.
 have T45078 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45078%num) (@Emux VarOrder.T (@Eref VarOrder.T (45092%num)) (@Eref VarOrder.T (45091%num)) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45078.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 in T45078.
 cbn in T45078.
 have T45065 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45065%num) (@Emux VarOrder.T (@Eref VarOrder.T (45080%num)) (@Eref VarOrder.T (45079%num)) (@Eref VarOrder.T (45078%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45065.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 in T45065.
 cbn in T45065.
 have T45057 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45057%num) (@Emux VarOrder.T (@Eref VarOrder.T (45067%num)) (@Eref VarOrder.T (45066%num)) (@Eref VarOrder.T (45065%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45057.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 in T45057.
 cbn in T45057.
 have T45045 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45045%num) (@Emux VarOrder.T (@Eref VarOrder.T (45056%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (45057%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45045.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 in T45045.
 cbn in T45045.
 have T45032 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45032%num) (@Emux VarOrder.T (@Eref VarOrder.T (45043%num)) (@Eref VarOrder.T (45046%num)) (@Eref VarOrder.T (45045%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45032.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 in T45032.
 cbn in T45032.
 have T45017 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45017%num) (@Emux VarOrder.T (@Eref VarOrder.T (44910%num)) (@Eref VarOrder.T (45033%num)) (@Eref VarOrder.T (45032%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45017.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 in T45017.
 cbn in T45017.
 have T45012 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45012%num) (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45018%num)) (@Eref VarOrder.T (45017%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T45012.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 in T45012.
 cbn in T45012.
 have T44937 := proj1 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44937%num) (@Emux VarOrder.T (@Eref VarOrder.T (45010%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (45012%num))) ltac:(idle_member)).
 cbn [LoFirrtl.type_of_fexpr] in T44937.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 in T44937.
 cbn in T44937.
 have [_ E44968] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44968%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44968.
 cbn [LoFirrtl.type_of_fexpr] in E44968.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput  in E44968.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44968.
 change (Store.acc (44968%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] (Store.acc (45164%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E44968.
 rewrite fit_and_false in E44968.
 have [_ E44989] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44989%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45163%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44989.
 cbn [LoFirrtl.type_of_fexpr] in E44989.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 in E44989.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44989.
 change (Store.acc (44989%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] (Store.acc (45163%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E44989.
 rewrite fit_and_false in E44989.
 have [_ E44996] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44996%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45162%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44996.
 cbn [LoFirrtl.type_of_fexpr] in E44996.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 in E44996.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44996.
 change (Store.acc (44996%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] (Store.acc (45162%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E44996.
 rewrite fit_and_false in E44996.
 have [_ E44911] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44911%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44911.
 cbn [LoFirrtl.type_of_fexpr] in E44911.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 in E44911.
 cbn in E44911.
 have [_ E45148] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45148%num) (@Emux VarOrder.T (@Eref VarOrder.T (44968%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45148.
 cbn [LoFirrtl.type_of_fexpr] in E45148.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 ?E44911 in E45148.
 cbn in E45148.
 have [_ E45146] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45146%num) (@Emux VarOrder.T (@Eref VarOrder.T (44989%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (45148%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45146.
 cbn [LoFirrtl.type_of_fexpr] in E45146.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 ?E44911 ?E45148 in E45146.
 cbn in E45146.
 have [_ E45018] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45018%num) (@Emux VarOrder.T (@Eref VarOrder.T (44996%num)) (@Eref VarOrder.T (45147%num)) (@Eref VarOrder.T (45146%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45018.
 cbn [LoFirrtl.type_of_fexpr] in E45018.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 ?E44911 ?E45148 ?E45146 in E45018.
 cbn in E45018.
 have [_ E45012] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45012%num) (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45018%num)) (@Eref VarOrder.T (45017%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45012.
 cbn [LoFirrtl.type_of_fexpr] in E45012.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 ?E44911 ?E45148 ?E45146 ?E45018 in E45012.
 cbn in E45012.
 have [_ E44937] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44937%num) (@Emux VarOrder.T (@Eref VarOrder.T (45010%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (45012%num))) ltac:(idle_member)) Logic.eq_refl.
 rewrite ?value_binary ?RFWriteCone.RFWriteCone.value_mux ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44937.
 cbn [LoFirrtl.type_of_fexpr] in E44937.
 rewrite ?T41573 ?T44938 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?T44996 ?T44911 ?T45148 ?T45146 ?T45147 ?T45018 ?T45033 ?T45046 ?T45066 ?T45079 ?T45091 ?T45078 ?T45065 ?T45057 ?T45045 ?T45032 ?T45017 ?T45012 ?T44937 ?Idle ?NoInput ?E44968 ?E44989 ?E44996 ?E44911 ?E45148 ?E45146 ?E45018 ?E45012 in E44937.
 split; first exact T44937.
 destruct (is_zero (Store.acc (45010%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))); exact E44937.
Qed.
Print Assumptions idle_no_input_node.
End DUTLSUOwnerIdle.
