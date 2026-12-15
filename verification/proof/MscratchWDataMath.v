From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWDataBindings MscratchDataTypes MscratchWDataSelectors ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchWDataMath.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma or_value a b store te : TE.vtyp a te=Fuint 64 -> TE.vtyp b te=Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T Bor (Eref a) (Eref b)) store te=orB (Store.acc a store) (Store.acc b store).
Proof. move=> A B. rewrite LoExpressionFacts.value_binary. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. rewrite A B !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. change (orB (zext 0 (Store.acc a store)) (zext 0 (Store.acc b store))=orB (Store.acc a store) (Store.acc b store)). by rewrite !zext0. Qed.
Lemma and_value a b store te : TE.vtyp a te=Fuint 64 -> TE.vtyp b te=Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T Band (Eref a) (Eref b)) store te=andB (Store.acc a store) (Store.acc b store).
Proof. move=> A B. rewrite LoExpressionFacts.value_binary. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. rewrite A B !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. change (andB (zext 0 (Store.acc a store)) (zext 0 (Store.acc b store))=andB (Store.acc a store) (Store.acc b store)). by rewrite !zext0. Qed.
Lemma not_value a store te : TE.vtyp a te=Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T Unot (Eref a)) store te=invB (Store.acc a store).
Proof. move=> A. reflexivity. Qed.
Lemma mux_zero a b store te : TE.vtyp b te=Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value (@Emux VarOrder.T (Eref a) (Eref b) (@Econst VarOrder.T (Fuint 1) [::false])) store te=
 if is_zero (Store.acc a store) then zeros 64 else Store.acc b store.
Proof.
 move=> B. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. rewrite B !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 change ((if ~~is_zero (Store.acc a store) then zext 0 (Store.acc b store) else zext 63 [::false])=if is_zero (Store.acc a store) then zeros 64 else Store.acc b store).
 rewrite zext0. case:(is_zero (Store.acc a store)); reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma raw_42046 : TE.vtyp (42046%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19271 with Snode _ b=>b|_=>@Eref VarOrder.T (42046%num) end) te /\
 Store.acc (42046%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19271 with Snode _ b=>b|_=>@Eref VarOrder.T (42046%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19271 with Snode _ b=>b|_=>@Eref VarOrder.T (42046%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42046%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 2 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44073 : TE.vtyp (44073%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19272 with Snode _ b=>b|_=>@Eref VarOrder.T (44073%num) end) te /\
 Store.acc (44073%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19272 with Snode _ b=>b|_=>@Eref VarOrder.T (44073%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19272 with Snode _ b=>b|_=>@Eref VarOrder.T (44073%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44073%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 3 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44077 : TE.vtyp (44077%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19273 with Snode _ b=>b|_=>@Eref VarOrder.T (44077%num) end) te /\
 Store.acc (44077%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19273 with Snode _ b=>b|_=>@Eref VarOrder.T (44077%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19273 with Snode _ b=>b|_=>@Eref VarOrder.T (44077%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44077%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 4 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44071 : TE.vtyp (44071%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19274 with Snode _ b=>b|_=>@Eref VarOrder.T (44071%num) end) te /\
 Store.acc (44071%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19274 with Snode _ b=>b|_=>@Eref VarOrder.T (44071%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19274 with Snode _ b=>b|_=>@Eref VarOrder.T (44071%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44071%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 5 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44067 : TE.vtyp (44067%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19275 with Snode _ b=>b|_=>@Eref VarOrder.T (44067%num) end) te /\
 Store.acc (44067%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19275 with Snode _ b=>b|_=>@Eref VarOrder.T (44067%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19275 with Snode _ b=>b|_=>@Eref VarOrder.T (44067%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44067%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 6 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44076 : TE.vtyp (44076%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19276 with Snode _ b=>b|_=>@Eref VarOrder.T (44076%num) end) te /\
 Store.acc (44076%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19276 with Snode _ b=>b|_=>@Eref VarOrder.T (44076%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19276 with Snode _ b=>b|_=>@Eref VarOrder.T (44076%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44076%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 7 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44065 : TE.vtyp (44065%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19277 with Snode _ b=>b|_=>@Eref VarOrder.T (44065%num) end) te /\
 Store.acc (44065%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19277 with Snode _ b=>b|_=>@Eref VarOrder.T (44065%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19277 with Snode _ b=>b|_=>@Eref VarOrder.T (44065%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44065%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 8 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44064 : TE.vtyp (44064%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19284 with Snode _ b=>b|_=>@Eref VarOrder.T (44064%num) end) te /\
 Store.acc (44064%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19284 with Snode _ b=>b|_=>@Eref VarOrder.T (44064%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19284 with Snode _ b=>b|_=>@Eref VarOrder.T (44064%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44064%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 15 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44063 : TE.vtyp (44063%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19285 with Snode _ b=>b|_=>@Eref VarOrder.T (44063%num) end) te /\
 Store.acc (44063%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19285 with Snode _ b=>b|_=>@Eref VarOrder.T (44063%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19285 with Snode _ b=>b|_=>@Eref VarOrder.T (44063%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44063%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 16 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44061 : TE.vtyp (44061%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19286 with Snode _ b=>b|_=>@Eref VarOrder.T (44061%num) end) te /\
 Store.acc (44061%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19286 with Snode _ b=>b|_=>@Eref VarOrder.T (44061%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19286 with Snode _ b=>b|_=>@Eref VarOrder.T (44061%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44061%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 17 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44059 : TE.vtyp (44059%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19287 with Snode _ b=>b|_=>@Eref VarOrder.T (44059%num) end) te /\
 Store.acc (44059%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19287 with Snode _ b=>b|_=>@Eref VarOrder.T (44059%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19287 with Snode _ b=>b|_=>@Eref VarOrder.T (44059%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44059%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 18 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44057 : TE.vtyp (44057%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19288 with Snode _ b=>b|_=>@Eref VarOrder.T (44057%num) end) te /\
 Store.acc (44057%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19288 with Snode _ b=>b|_=>@Eref VarOrder.T (44057%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19288 with Snode _ b=>b|_=>@Eref VarOrder.T (44057%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44057%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 19 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44055 : TE.vtyp (44055%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19289 with Snode _ b=>b|_=>@Eref VarOrder.T (44055%num) end) te /\
 Store.acc (44055%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19289 with Snode _ b=>b|_=>@Eref VarOrder.T (44055%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19289 with Snode _ b=>b|_=>@Eref VarOrder.T (44055%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44055%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 20 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44062 : TE.vtyp (44062%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19290 with Snode _ b=>b|_=>@Eref VarOrder.T (44062%num) end) te /\
 Store.acc (44062%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19290 with Snode _ b=>b|_=>@Eref VarOrder.T (44062%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19290 with Snode _ b=>b|_=>@Eref VarOrder.T (44062%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44062%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 21 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44060 : TE.vtyp (44060%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19291 with Snode _ b=>b|_=>@Eref VarOrder.T (44060%num) end) te /\
 Store.acc (44060%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19291 with Snode _ b=>b|_=>@Eref VarOrder.T (44060%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19291 with Snode _ b=>b|_=>@Eref VarOrder.T (44060%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44060%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 22 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44058 : TE.vtyp (44058%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19292 with Snode _ b=>b|_=>@Eref VarOrder.T (44058%num) end) te /\
 Store.acc (44058%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19292 with Snode _ b=>b|_=>@Eref VarOrder.T (44058%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19292 with Snode _ b=>b|_=>@Eref VarOrder.T (44058%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44058%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 23 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44056 : TE.vtyp (44056%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19293 with Snode _ b=>b|_=>@Eref VarOrder.T (44056%num) end) te /\
 Store.acc (44056%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19293 with Snode _ b=>b|_=>@Eref VarOrder.T (44056%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19293 with Snode _ b=>b|_=>@Eref VarOrder.T (44056%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44056%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 24 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_44054 : TE.vtyp (44054%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19294 with Snode _ b=>b|_=>@Eref VarOrder.T (44054%num) end) te /\
 Store.acc (44054%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19294 with Snode _ b=>b|_=>@Eref VarOrder.T (44054%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19294 with Snode _ b=>b|_=>@Eref VarOrder.T (44054%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44054%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 25 right; left; reflexivity.
 - reflexivity.
Qed.
Lemma raw_43706 : TE.vtyp (43706%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19295 with Snode _ b=>b|_=>@Eref VarOrder.T (43706%num) end) te /\
 Store.acc (43706%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_19295 with Snode _ b=>b|_=>@Eref VarOrder.T (43706%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_19295 with Snode _ b=>b|_=>@Eref VarOrder.T (43706%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43706%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataBindings.MscratchWDataBindings.pending. unfold MscratchWDataBindings.MscratchWDataBindings.statements. do 26 right; left; reflexivity.
 - reflexivity.
Qed.

Lemma width_44069 : size (Store.acc (44069%num) store)=64.
Proof.
 have [Typ [word [_ Saved]]] :=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44069%num) _ ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 1 right;left;reflexivity).
 rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44069%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields; do 5 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma width_41541 : size (Store.acc (41541%num) store)=64.
Proof.
 have [word [_ Saved]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41541%num) _ ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending; unfold MscratchWDataBindings.MscratchWDataBindings.statements; do 27 right;left;reflexivity).
 rewrite Saved (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (41541%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields; do 1 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma width_42046 : size (Store.acc (42046%num) store)=64.
Proof. have [Typ Saved]:=raw_42046. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (42046%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 3 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44073 : size (Store.acc (44073%num) store)=64.
Proof. have [Typ Saved]:=raw_44073. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44073%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 7 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44077 : size (Store.acc (44077%num) store)=64.
Proof. have [Typ Saved]:=raw_44077. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44077%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 8 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44071 : size (Store.acc (44071%num) store)=64.
Proof. have [Typ Saved]:=raw_44071. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44071%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 9 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44067 : size (Store.acc (44067%num) store)=64.
Proof. have [Typ Saved]:=raw_44067. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44067%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 10 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44076 : size (Store.acc (44076%num) store)=64.
Proof. have [Typ Saved]:=raw_44076. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44076%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 11 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44065 : size (Store.acc (44065%num) store)=64.
Proof. have [Typ Saved]:=raw_44065. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44065%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 12 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44064 : size (Store.acc (44064%num) store)=64.
Proof. have [Typ Saved]:=raw_44064. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44064%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 13 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44063 : size (Store.acc (44063%num) store)=64.
Proof. have [Typ Saved]:=raw_44063. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44063%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 14 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44061 : size (Store.acc (44061%num) store)=64.
Proof. have [Typ Saved]:=raw_44061. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44061%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 15 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44059 : size (Store.acc (44059%num) store)=64.
Proof. have [Typ Saved]:=raw_44059. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44059%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 16 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44057 : size (Store.acc (44057%num) store)=64.
Proof. have [Typ Saved]:=raw_44057. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44057%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 17 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44055 : size (Store.acc (44055%num) store)=64.
Proof. have [Typ Saved]:=raw_44055. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44055%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 18 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44062 : size (Store.acc (44062%num) store)=64.
Proof. have [Typ Saved]:=raw_44062. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44062%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 19 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44060 : size (Store.acc (44060%num) store)=64.
Proof. have [Typ Saved]:=raw_44060. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44060%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 20 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44058 : size (Store.acc (44058%num) store)=64.
Proof. have [Typ Saved]:=raw_44058. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44058%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 21 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44056 : size (Store.acc (44056%num) store)=64.
Proof. have [Typ Saved]:=raw_44056. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44056%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 22 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_44054 : size (Store.acc (44054%num) store)=64.
Proof. have [Typ Saved]:=raw_44054. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44054%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 23 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_43706 : size (Store.acc (43706%num) store)=64.
Proof. have [Typ Saved]:=raw_43706. rewrite Saved -Typ (NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (43706%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 6 right;left;reflexivity)) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma value_44073 : Store.acc (44073%num) store=orB (Store.acc (42046%num) store) (Store.acc (41541%num) store).
Proof.
 have [_ Saved]:=raw_44073.
 have T42046:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (42046%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 3 right;left;reflexivity).
 have T41541:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (41541%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 1 right;left;reflexivity).
 cbn [lo_module_0_stmt_19272 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T42046 T41541 in Saved.
 rewrite (or_value _ _ _ _ T42046 T41541) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_42046 width_41541.
Qed.
Lemma value_44077 : Store.acc (44077%num) store=invB (Store.acc (41541%num) store).
Proof.
 have [_ Saved]:=raw_44077.
 have T41541:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (41541%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 1 right;left;reflexivity).
 cbn [lo_module_0_stmt_19273 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T41541 in Saved.
 rewrite (not_value _ _ _ T41541) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_invB width_41541.
Qed.
Lemma value_44071 : Store.acc (44071%num) store=andB (Store.acc (42046%num) store) (Store.acc (44077%num) store).
Proof.
 have [_ Saved]:=raw_44071.
 have T42046:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (42046%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 3 right;left;reflexivity).
 have T44077:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44077%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 8 right;left;reflexivity).
 cbn [lo_module_0_stmt_19274 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T42046 T44077 in Saved.
 rewrite (and_value _ _ _ _ T42046 T44077) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_andB width_42046 width_44077.
Qed.
Lemma value_44067 : Store.acc (44067%num) store=orB (Store.acc (42046%num) store) (Store.acc (44069%num) store).
Proof.
 have [_ Saved]:=raw_44067.
 have T42046:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (42046%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 3 right;left;reflexivity).
 have T44069:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44069%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 5 right;left;reflexivity).
 cbn [lo_module_0_stmt_19275 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T42046 T44069 in Saved.
 rewrite (or_value _ _ _ _ T42046 T44069) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_42046 width_44069.
Qed.
Lemma value_44076 : Store.acc (44076%num) store=invB (Store.acc (44069%num) store).
Proof.
 have [_ Saved]:=raw_44076.
 have T44069:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44069%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 5 right;left;reflexivity).
 cbn [lo_module_0_stmt_19276 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44069 in Saved.
 rewrite (not_value _ _ _ T44069) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_invB width_44069.
Qed.
Lemma value_44065 : Store.acc (44065%num) store=andB (Store.acc (42046%num) store) (Store.acc (44076%num) store).
Proof.
 have [_ Saved]:=raw_44065.
 have T42046:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (42046%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 3 right;left;reflexivity).
 have T44076:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44076%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 11 right;left;reflexivity).
 cbn [lo_module_0_stmt_19277 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T42046 T44076 in Saved.
 rewrite (and_value _ _ _ _ T42046 T44076) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_andB width_42046 width_44076.
Qed.
Lemma value_44064 : Store.acc (44064%num) store=if is_zero (Store.acc (44075%num) store) then zeros 64 else (Store.acc (41541%num) store).
Proof.
 have [_ Saved]:=raw_44064.
 have T41541:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (41541%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 1 right;left;reflexivity).
 cbn [lo_module_0_stmt_19284 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T41541 in Saved.
 rewrite (mux_zero _ _ _ _ T41541) in Saved.
 case:(is_zero (Store.acc (44075%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_41541.
Qed.
Lemma value_44063 : Store.acc (44063%num) store=if is_zero (Store.acc (44074%num) store) then zeros 64 else (Store.acc (44073%num) store).
Proof.
 have [_ Saved]:=raw_44063.
 have T44073:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44073%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 7 right;left;reflexivity).
 cbn [lo_module_0_stmt_19285 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44073 in Saved.
 rewrite (mux_zero _ _ _ _ T44073) in Saved.
 case:(is_zero (Store.acc (44074%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_44073.
Qed.
Lemma value_44061 : Store.acc (44061%num) store=if is_zero (Store.acc (44072%num) store) then zeros 64 else (Store.acc (44071%num) store).
Proof.
 have [_ Saved]:=raw_44061.
 have T44071:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44071%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 9 right;left;reflexivity).
 cbn [lo_module_0_stmt_19286 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44071 in Saved.
 rewrite (mux_zero _ _ _ _ T44071) in Saved.
 case:(is_zero (Store.acc (44072%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_44071.
Qed.
Lemma value_44059 : Store.acc (44059%num) store=if is_zero (Store.acc (44070%num) store) then zeros 64 else (Store.acc (44069%num) store).
Proof.
 have [_ Saved]:=raw_44059.
 have T44069:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44069%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 5 right;left;reflexivity).
 cbn [lo_module_0_stmt_19287 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44069 in Saved.
 rewrite (mux_zero _ _ _ _ T44069) in Saved.
 case:(is_zero (Store.acc (44070%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_44069.
Qed.
Lemma value_44057 : Store.acc (44057%num) store=if is_zero (Store.acc (44068%num) store) then zeros 64 else (Store.acc (44067%num) store).
Proof.
 have [_ Saved]:=raw_44057.
 have T44067:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44067%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 10 right;left;reflexivity).
 cbn [lo_module_0_stmt_19288 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44067 in Saved.
 rewrite (mux_zero _ _ _ _ T44067) in Saved.
 case:(is_zero (Store.acc (44068%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_44067.
Qed.
Lemma value_44055 : Store.acc (44055%num) store=if is_zero (Store.acc (44066%num) store) then zeros 64 else (Store.acc (44065%num) store).
Proof.
 have [_ Saved]:=raw_44055.
 have T44065:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44065%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 12 right;left;reflexivity).
 cbn [lo_module_0_stmt_19289 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44065 in Saved.
 rewrite (mux_zero _ _ _ _ T44065) in Saved.
 case:(is_zero (Store.acc (44066%num) store)) in Saved *; rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; try exact Saved; try exact (size_zeros 64); exact width_44065.
Qed.
Lemma value_44062 : Store.acc (44062%num) store=orB (Store.acc (44064%num) store) (Store.acc (44063%num) store).
Proof.
 have [_ Saved]:=raw_44062.
 have T44064:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44064%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 13 right;left;reflexivity).
 have T44063:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44063%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 14 right;left;reflexivity).
 cbn [lo_module_0_stmt_19290 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44064 T44063 in Saved.
 rewrite (or_value _ _ _ _ T44064 T44063) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_44064 width_44063.
Qed.
Lemma value_44060 : Store.acc (44060%num) store=orB (Store.acc (44062%num) store) (Store.acc (44061%num) store).
Proof.
 have [_ Saved]:=raw_44060.
 have T44062:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44062%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 19 right;left;reflexivity).
 have T44061:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44061%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 15 right;left;reflexivity).
 cbn [lo_module_0_stmt_19291 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44062 T44061 in Saved.
 rewrite (or_value _ _ _ _ T44062 T44061) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_44062 width_44061.
Qed.
Lemma value_44058 : Store.acc (44058%num) store=orB (Store.acc (44060%num) store) (Store.acc (44059%num) store).
Proof.
 have [_ Saved]:=raw_44058.
 have T44060:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44060%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 20 right;left;reflexivity).
 have T44059:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44059%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 16 right;left;reflexivity).
 cbn [lo_module_0_stmt_19292 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44060 T44059 in Saved.
 rewrite (or_value _ _ _ _ T44060 T44059) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_44060 width_44059.
Qed.
Lemma value_44056 : Store.acc (44056%num) store=orB (Store.acc (44058%num) store) (Store.acc (44057%num) store).
Proof.
 have [_ Saved]:=raw_44056.
 have T44058:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44058%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 21 right;left;reflexivity).
 have T44057:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44057%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 17 right;left;reflexivity).
 cbn [lo_module_0_stmt_19293 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44058 T44057 in Saved.
 rewrite (or_value _ _ _ _ T44058 T44057) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_44058 width_44057.
Qed.
Lemma value_44054 : Store.acc (44054%num) store=orB (Store.acc (44056%num) store) (Store.acc (44055%num) store).
Proof.
 have [_ Saved]:=raw_44054.
 have T44056:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44056%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 22 right;left;reflexivity).
 have T44055:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44055%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 18 right;left;reflexivity).
 cbn [lo_module_0_stmt_19294 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44056 T44055 in Saved.
 rewrite (or_value _ _ _ _ T44056 T44055) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite size_orB width_44056 width_44055.
Qed.
Lemma value_43706 : Store.acc (43706%num) store=(Store.acc (44054%num) store).
Proof.
 have [_ Saved]:=raw_43706.
 have T44054:=NutProof.MscratchDataTypes.MscratchDataTypes.field_type view (44054%num) (Fuint 64) ltac:(unfold NutProof.MscratchDataTypes.MscratchDataTypes.fields;do 23 right;left;reflexivity).
 cbn [lo_module_0_stmt_19295 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite T44054 in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved. by rewrite  width_44054.
Qed.

Definition operation op := match op with
 | 1=>Store.acc (41541%num) store
 | 2=>orB (Store.acc (42046%num) store) (Store.acc (41541%num) store)
 | 3=>andB (Store.acc (42046%num) store) (invB (Store.acc (41541%num) store))
 | 5=>Store.acc (44069%num) store
 | 6=>orB (Store.acc (42046%num) store) (Store.acc (44069%num) store)
 | 7=>andB (Store.acc (42046%num) store) (invB (Store.acc (44069%num) store))
 | _=>zeros 64 end.
Lemma or_zero_right word : size word=64 -> orB word (zeros 64)=word.
Proof. move=> W. rewrite -W. exact (orB0 word). Qed.
Lemma or_zero_left word : size word=64 -> orB (zeros 64) word=word.
Proof. move=> W. rewrite -W. exact (or0B word). Qed.
Theorem actual_operation op :
 List.In op MscratchWDataSelectors.MscratchWDataSelectors.classes ->
 Store.acc (41539%num) store=from_nat 7 op ->
 Store.acc (43706%num) store=operation op.
Proof.
 move=> Class Op.
 have S44075:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44075 view op Class Op.
 have S44074:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44074 view op Class Op.
 have S44072:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44072 view op Class Op.
 have S44070:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44070 view op Class Op.
 have S44068:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44068 view op Class Op.
 have S44066:=MscratchWDataSelectors.MscratchWDataSelectors.selector_44066 view op Class Op.
 rewrite value_43706 value_44054 value_44056 value_44058 value_44060 value_44062.
 rewrite value_44064 value_44063 value_44061 value_44059 value_44057 value_44055.
 rewrite S44075 S44074 S44072 S44070 S44068 S44066.
 move:Class. cbn [MscratchWDataSelectors.MscratchWDataSelectors.classes iota List.In].
 move=> Class. repeat destruct Class as [Equal|Class]; try contradiction; subst op; cbn [operation].
 all: repeat progress (rewrite ?(or_zero_left _ width_41541) ?(or_zero_left _ width_44073) ?(or_zero_left _ width_44071) ?(or_zero_left _ width_44069) ?(or_zero_left _ width_44067) ?(or_zero_left _ width_44065) ?(or_zero_left _ (size_zeros 64)) ?(or_zero_right _ width_41541) ?(or_zero_right _ width_44073) ?(or_zero_right _ width_44071) ?(or_zero_right _ width_44069) ?(or_zero_right _ width_44067) ?(or_zero_right _ width_44065) ?(or_zero_right _ (size_zeros 64))).
 all: rewrite ?value_44073 ?value_44071 ?value_44077 ?value_44067 ?value_44065 ?value_44076; reflexivity.
Qed.
Theorem csrrw : Store.acc (41539%num) store=from_nat 7 1 ->
 Store.acc (43706%num) store=Store.acc (41541%num) store.
Proof. move=> Op. exact (actual_operation 1 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
Theorem csrrs : Store.acc (41539%num) store=from_nat 7 2 ->
 Store.acc (43706%num) store=orB (Store.acc (42046%num) store) (Store.acc (41541%num) store).
Proof. move=> Op. exact (actual_operation 2 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
Theorem csrrc : Store.acc (41539%num) store=from_nat 7 3 ->
 Store.acc (43706%num) store=andB (Store.acc (42046%num) store) (invB (Store.acc (41541%num) store)).
Proof. move=> Op. exact (actual_operation 3 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
Theorem csrrwi : Store.acc (41539%num) store=from_nat 7 5 ->
 Store.acc (43706%num) store=Store.acc (44069%num) store.
Proof. move=> Op. exact (actual_operation 5 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
Theorem csrrsi : Store.acc (41539%num) store=from_nat 7 6 ->
 Store.acc (43706%num) store=orB (Store.acc (42046%num) store) (Store.acc (44069%num) store).
Proof. move=> Op. exact (actual_operation 6 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
Theorem csrrci : Store.acc (41539%num) store=from_nat 7 7 ->
 Store.acc (43706%num) store=andB (Store.acc (42046%num) store) (invB (Store.acc (44069%num) store)).
Proof. move=> Op. exact (actual_operation 7 ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto) Op). Qed.
End Actual.
Print Assumptions actual_operation.
Print Assumptions csrrw.
Print Assumptions csrrs.
Print Assumptions csrrc.
Print Assumptions csrrwi.
Print Assumptions csrrsi.
Print Assumptions csrrci.
End MscratchWDataMath.
