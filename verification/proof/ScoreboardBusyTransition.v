From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardBusyBindings ScoreboardBusyTypes RFWriteCone LoExpressionFacts
 RFInitializationBase ALUWritebackPipelineContracts.
Module ScoreboardBusyTransition.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac cmember := cbn [NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_statements List.In]; tauto.
Lemma value_unary op e store te :
 firrtl.LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T op e) store te =
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op op (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr e te) (firrtl.LoCircuit.LoCircuit.value e store te).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.value. simpl.
 have [word Eval] := expression_without_memory_preserves_register_store e Store.empty store te.
 by rewrite Eval.
Qed.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with
 | Fuint width => zext (width - size word) word
 | Fsint width => sext (width - size word) word
 | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Definition clear_low_bit word := firrtl.LoCircuit.LoCircuit.fit (Fuint 32)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bcat (Fuint 31) (Fuint 1)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 31) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 31 1) (Fuint 32) word)) [::false]).
Definition normal_update busy set clear := clear_low_bit
 (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 32) (Fuint 32)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Band (Fuint 32) (Fuint 32) busy
     (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op Unot (Fuint 32) clear)))) set)).
(* Exact lowered flush path. Its all-ones inversion and low-bit clearing are
   retained here; reducing this to zero is a separate pure bit-vector lemma. *)
Definition flush_update busy := clear_low_bit
 (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 32) (Fuint 1)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Band (Fuint 32) (Fuint 32) busy
     (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op Unot (Fuint 32) (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (nseq 32 true)))))) [::false])).
Definition transition_value store :=
 if is_zero (Store.acc (8144%num) store) then
   if is_zero (Store.acc (8013%num) store) then
     normal_update (Store.acc (45968%num) store) (Store.acc (46029%num) store) (Store.acc (46032%num) store)
   else flush_update (Store.acc (45968%num) store)
 else nseq 32 false.
Theorem busy_next_transition {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = transition_value (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have RegType : TE.vtyp (45968%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32.
 { have Types := busy_types_in_view choices phase previous inputs states view.
   exact (proj1 (List.Forall_forall _ _) Types (45968%num,Fuint 32) (or_introl Logic.eq_refl)). }
 have Member16475 : List.In lo_module_0_stmt_16475 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16475 E16475] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46041%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (46043%num))) Member16475) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16475.
 rewrite ?RegType  in T16475.
 change (TE.vtyp (46041%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16475.
 have Member16476 : List.In lo_module_0_stmt_16476 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16476 E16476] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46032%num) (@Emux VarOrder.T (@Eref VarOrder.T (46042%num)) (@Eref VarOrder.T (46041%num)) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) Member16476) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16476.
 rewrite ?RegType ?T16475 in T16476.
 change (TE.vtyp (46032%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16476.
 have Member16479 : List.In lo_module_0_stmt_16479 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16479 E16479] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46038%num) (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (46040%num))) Member16479) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16479.
 rewrite ?RegType ?T16475 ?T16476 in T16479.
 change (TE.vtyp (46038%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16479.
 have Member16480 : List.In lo_module_0_stmt_16480 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16480 E16480] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46029%num) (@Emux VarOrder.T (@Eref VarOrder.T (46039%num)) (@Eref VarOrder.T (46038%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) Member16480) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16480.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 in T16480.
 change (TE.vtyp (46029%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16480.
 have Member16481 : List.In lo_module_0_stmt_16481 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16481 E16481] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46037%num) (@Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 32) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) Member16481) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16481.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 in T16481.
 change (TE.vtyp (46037%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16481.
 rewrite RFWriteCone.RFWriteCone.value_mux in E16481.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16481.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16481.
 have Member16482 : List.In lo_module_0_stmt_16482 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16482 E16482] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46036%num) (@Eprim_unop VarOrder.T Unot (@Eref VarOrder.T (46037%num))) Member16482) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16482.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 in T16482.
 change (TE.vtyp (46036%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16482.
 rewrite value_unary in E16482.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16482.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16482.
 have Member16483 : List.In lo_module_0_stmt_16483 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16483 E16483] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46035%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45968%num)) (@Eref VarOrder.T (46036%num))) Member16483) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16483.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 in T16483.
 change (TE.vtyp (46035%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16483.
 rewrite value_binary in E16483.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16483.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16483.
 have Member16484 : List.In lo_module_0_stmt_16484 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16484 E16484] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46034%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46035%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) Member16484) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16484.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 in T16484.
 change (TE.vtyp (46034%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16484.
 rewrite value_binary in E16484.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16484.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16484.
 have Member16485 : List.In lo_module_0_stmt_16485 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16485 E16485] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46033%num) (@Eprim_unop VarOrder.T (Uextr 31 1) (@Eref VarOrder.T (46034%num))) Member16485) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16485.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 in T16485.
 change (TE.vtyp (46033%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 31) in T16485.
 rewrite value_unary in E16485.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16485.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16485.
 have Member16486 : List.In lo_module_0_stmt_16486 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16486 E16486] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46026%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (46033%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) Member16486) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16486.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 in T16486.
 change (TE.vtyp (46026%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16486.
 rewrite value_binary in E16486.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16486.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16486.
 have Member16487 : List.In lo_module_0_stmt_16487 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16487 E16487] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46031%num) (@Eprim_unop VarOrder.T Unot (@Eref VarOrder.T (46032%num))) Member16487) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16487.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 in T16487.
 change (TE.vtyp (46031%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16487.
 rewrite value_unary in E16487.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16487.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16487.
 have Member16488 : List.In lo_module_0_stmt_16488 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16488 E16488] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46030%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45968%num)) (@Eref VarOrder.T (46031%num))) Member16488) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16488.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 in T16488.
 change (TE.vtyp (46030%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16488.
 rewrite value_binary in E16488.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16488.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16488.
 have Member16489 : List.In lo_module_0_stmt_16489 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16489 E16489] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46028%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46030%num)) (@Eref VarOrder.T (46029%num))) Member16489) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16489.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 in T16489.
 change (TE.vtyp (46028%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16489.
 rewrite value_binary in E16489.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16489.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16489.
 have Member16490 : List.In lo_module_0_stmt_16490 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16490 E16490] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46027%num) (@Eprim_unop VarOrder.T (Uextr 31 1) (@Eref VarOrder.T (46028%num))) Member16490) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16490.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 in T16490.
 change (TE.vtyp (46027%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 31) in T16490.
 rewrite value_unary in E16490.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16490.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16490.
 have Member16491 : List.In lo_module_0_stmt_16491 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16491 E16491] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (46025%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (46027%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) Member16491) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16491.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 ?T16490 in T16491.
 change (TE.vtyp (46025%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16491.
 rewrite value_binary in E16491.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16491.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 ?T16490 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16491.
 have Member16492 : List.In lo_module_0_stmt_16492 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.control_equation_pending. cmember. }
 have [T16492 E16492] := RFWriteCone.RFWriteCone.node_legacy choices phase [::]
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) _ _
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45967%num) (@Emux VarOrder.T (@Eref VarOrder.T (8013%num)) (@Eref VarOrder.T (46026%num)) (@Eref VarOrder.T (46025%num))) Member16492) Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T16492.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 ?T16490 ?T16491 in T16492.
 change (TE.vtyp (45967%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 32) in T16492.
 rewrite RFWriteCone.RFWriteCone.value_mux in E16492.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16492.
 rewrite ?RegType ?T16475 ?T16476 ?T16479 ?T16480 ?T16481 ?T16482 ?T16483 ?T16484 ?T16485 ?T16486 ?T16487 ?T16488 ?T16489 ?T16490 ?T16491 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E16492.
 have [word [Driver Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (45968%num) 32 (8145%num)
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_drive_prefix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_drive_suffix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_driver_body
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_drive_split NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_reg_member NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_before NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_drive_after.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_driver_body choices phase [::]
   (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (45968%num)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Driver.
 have Word := Some_inj Driver. rewrite -Word in Next.
 unfold NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Next.
 rewrite T16492 ?RFWriteCone.RFWriteCone.value_ref ?value_constant in Next.
 rewrite Next E16492 E16491 E16490 E16489 E16488 E16487 E16486 E16485 E16484 E16483 E16482 E16481.
 unfold transition_value, normal_update, flush_update, clear_low_bit.
 case: (is_zero (Store.acc (8144%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case: (is_zero (Store.acc (8013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op];
 rewrite ?zext0 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent;
 reflexivity.
Qed.
Theorem busy_transition_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) = transition_value (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0).
Proof.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (45968%num) 32 (8145%num)
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame.
 by rewrite Carry (busy_next_transition v0).
Qed.
Theorem initial_busy_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 32 false /\
 Store.acc (45968%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 32 false.
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
 choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
 lo_module_0_ports lo_module_0_stmts (45968%num) 32 (8145%num)
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix Logic.eq_refl NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split
 NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after NutProof.ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame Run).
Qed.
Print Assumptions busy_next_transition.
Print Assumptions busy_transition_two_views.
Print Assumptions initial_busy_zero.
End ScoreboardBusyTransition.
