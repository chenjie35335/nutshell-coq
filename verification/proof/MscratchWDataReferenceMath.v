From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MscratchWDataReferenceBindings MscratchWDataMath ReferenceMscratchTypes ReferenceMscratchWriteEffects ActualFlatEdgeView ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchWDataReferenceMath.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma cat_zero_value a store te : TE.vtyp a te=Fuint 5 ->
 firrtl.LoCircuit.LoCircuit.value (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 59) (zeros 59)) (@Eref VarOrder.T a)) store te=zext 59 (Store.acc a store).
Proof.
 move=> A. rewrite LoExpressionFacts.value_binary. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr].
 rewrite A NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal size_zeros subnn zext0. reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma raw_21679 : TE.vtyp (21679%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_24367 with Snode _ b=>b|_=>@Eref VarOrder.T (21679%num) end) te /\
 Store.acc (21679%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_24367 with Snode _ b=>b|_=>@Eref VarOrder.T (21679%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_24367 with Snode _ b=>b|_=>@Eref VarOrder.T (21679%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21679%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 0 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_20102 : TE.vtyp (20102%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_24431 with Snode _ b=>b|_=>@Eref VarOrder.T (20102%num) end) te /\
 Store.acc (20102%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_24431 with Snode _ b=>b|_=>@Eref VarOrder.T (20102%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_24431 with Snode _ b=>b|_=>@Eref VarOrder.T (20102%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20102%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 1 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21956 : TE.vtyp (21956%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44445 with Snode _ b=>b|_=>@Eref VarOrder.T (21956%num) end) te /\
 Store.acc (21956%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44445 with Snode _ b=>b|_=>@Eref VarOrder.T (21956%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44445 with Snode _ b=>b|_=>@Eref VarOrder.T (21956%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21956%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 2 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21957 : TE.vtyp (21957%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44446 with Snode _ b=>b|_=>@Eref VarOrder.T (21957%num) end) te /\
 Store.acc (21957%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44446 with Snode _ b=>b|_=>@Eref VarOrder.T (21957%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44446 with Snode _ b=>b|_=>@Eref VarOrder.T (21957%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21957%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 3 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21955 : TE.vtyp (21955%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44447 with Snode _ b=>b|_=>@Eref VarOrder.T (21955%num) end) te /\
 Store.acc (21955%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44447 with Snode _ b=>b|_=>@Eref VarOrder.T (21955%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44447 with Snode _ b=>b|_=>@Eref VarOrder.T (21955%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21955%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 4 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_15509 : TE.vtyp (15509%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44448 with Snode _ b=>b|_=>@Eref VarOrder.T (15509%num) end) te /\
 Store.acc (15509%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44448 with Snode _ b=>b|_=>@Eref VarOrder.T (15509%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44448 with Snode _ b=>b|_=>@Eref VarOrder.T (15509%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15509%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 5 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21686 : TE.vtyp (21686%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44719 with Snode _ b=>b|_=>@Eref VarOrder.T (21686%num) end) te /\
 Store.acc (21686%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44719 with Snode _ b=>b|_=>@Eref VarOrder.T (21686%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44719 with Snode _ b=>b|_=>@Eref VarOrder.T (21686%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21686%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 6 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21685 : TE.vtyp (21685%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44720 with Snode _ b=>b|_=>@Eref VarOrder.T (21685%num) end) te /\
 Store.acc (21685%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44720 with Snode _ b=>b|_=>@Eref VarOrder.T (21685%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44720 with Snode _ b=>b|_=>@Eref VarOrder.T (21685%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21685%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 7 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_16439 : TE.vtyp (16439%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44721 with Snode _ b=>b|_=>@Eref VarOrder.T (16439%num) end) te /\
 Store.acc (16439%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44721 with Snode _ b=>b|_=>@Eref VarOrder.T (16439%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44721 with Snode _ b=>b|_=>@Eref VarOrder.T (16439%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16439%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 8 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_17339 : TE.vtyp (17339%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44729 with Snode _ b=>b|_=>@Eref VarOrder.T (17339%num) end) te /\
 Store.acc (17339%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_44729 with Snode _ b=>b|_=>@Eref VarOrder.T (17339%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_44729 with Snode _ b=>b|_=>@Eref VarOrder.T (17339%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17339%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 9 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21409 : TE.vtyp (21409%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45000 with Snode _ b=>b|_=>@Eref VarOrder.T (21409%num) end) te /\
 Store.acc (21409%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45000 with Snode _ b=>b|_=>@Eref VarOrder.T (21409%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45000 with Snode _ b=>b|_=>@Eref VarOrder.T (21409%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21409%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 10 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21410 : TE.vtyp (21410%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45001 with Snode _ b=>b|_=>@Eref VarOrder.T (21410%num) end) te /\
 Store.acc (21410%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45001 with Snode _ b=>b|_=>@Eref VarOrder.T (21410%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45001 with Snode _ b=>b|_=>@Eref VarOrder.T (21410%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21410%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 11 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21408 : TE.vtyp (21408%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45002 with Snode _ b=>b|_=>@Eref VarOrder.T (21408%num) end) te /\
 Store.acc (21408%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45002 with Snode _ b=>b|_=>@Eref VarOrder.T (21408%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45002 with Snode _ b=>b|_=>@Eref VarOrder.T (21408%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21408%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 12 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_18298 : TE.vtyp (18298%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45003 with Snode _ b=>b|_=>@Eref VarOrder.T (18298%num) end) te /\
 Store.acc (18298%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45003 with Snode _ b=>b|_=>@Eref VarOrder.T (18298%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45003 with Snode _ b=>b|_=>@Eref VarOrder.T (18298%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (18298%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 13 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21139 : TE.vtyp (21139%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45274 with Snode _ b=>b|_=>@Eref VarOrder.T (21139%num) end) te /\
 Store.acc (21139%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45274 with Snode _ b=>b|_=>@Eref VarOrder.T (21139%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45274 with Snode _ b=>b|_=>@Eref VarOrder.T (21139%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21139%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 14 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_21138 : TE.vtyp (21138%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45275 with Snode _ b=>b|_=>@Eref VarOrder.T (21138%num) end) te /\
 Store.acc (21138%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45275 with Snode _ b=>b|_=>@Eref VarOrder.T (21138%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45275 with Snode _ b=>b|_=>@Eref VarOrder.T (21138%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21138%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 15 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_19224 : TE.vtyp (19224%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45276 with Snode _ b=>b|_=>@Eref VarOrder.T (19224%num) end) te /\
 Store.acc (19224%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_45276 with Snode _ b=>b|_=>@Eref VarOrder.T (19224%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_45276 with Snode _ b=>b|_=>@Eref VarOrder.T (19224%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (19224%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 16 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma raw_20421 : TE.vtyp (20421%num) te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_46038 with Snode _ b=>b|_=>@Eref VarOrder.T (20421%num) end) te /\
 Store.acc (20421%num) store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (match lo_module_0_stmt_46038 with Snode _ b=>b|_=>@Eref VarOrder.T (20421%num) end) te) (firrtl.LoCircuit.LoCircuit.value (match lo_module_0_stmt_46038 with Snode _ b=>b|_=>@Eref VarOrder.T (20421%num) end) store te).
Proof.
 apply (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (20421%num) _).
 - apply (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.pending. unfold MscratchWDataReferenceBindings.MscratchWDataReferenceBindings.statements. do 17 right;left;reflexivity.
 - reflexivity.
Qed.
Lemma type_17339 : TE.vtyp (17339%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (17339%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 70 right;left;reflexivity)). Qed.
Lemma type_20102 : TE.vtyp (20102%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20102%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 73 right;left;reflexivity)). Qed.
Lemma type_15509 : TE.vtyp (15509%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (15509%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 68 right;left;reflexivity)). Qed.
Lemma type_16439 : TE.vtyp (16439%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (16439%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 69 right;left;reflexivity)). Qed.
Lemma type_18298 : TE.vtyp (18298%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (18298%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 71 right;left;reflexivity)). Qed.
Lemma type_19224 : TE.vtyp (19224%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (19224%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 72 right;left;reflexivity)). Qed.
Lemma type_20421 : TE.vtyp (20421%num) te=Fuint 64.
Proof. exact (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view (20421%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids;do 33 right;left;reflexivity)). Qed.
Lemma type_21679 : TE.vtyp (21679%num) te=Fuint 5.
Proof.
 have [T _]:=raw_17339. rewrite type_17339 in T.
 cbn [lo_module_0_stmt_44729 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T.
 destruct (TE.vtyp (21679%num) te) eqn:E; cbn in T; try discriminate.
 injection T as Width. have N:n=5 by lia. by subst n.
Qed.
Lemma type_21956 : TE.vtyp (21956%num) te=Fuint 64.
Proof. have [T _]:=raw_21956. cbn [lo_module_0_stmt_44445 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. exact T. Qed.
Lemma type_21957 : TE.vtyp (21957%num) te=Fuint 64.
Proof. have [T _]:=raw_21957. cbn [lo_module_0_stmt_44446 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_21679 in T. exact T. Qed.
Lemma type_21955 : TE.vtyp (21955%num) te=Fuint 64.
Proof. have [T _]:=raw_21955. cbn [lo_module_0_stmt_44447 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_21957 in T. exact T. Qed.
Lemma type_21686 : TE.vtyp (21686%num) te=Fuint 64.
Proof. have [T _]:=raw_21686. cbn [lo_module_0_stmt_44719 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. exact T. Qed.
Lemma type_21685 : TE.vtyp (21685%num) te=Fuint 64.
Proof. have [T _]:=raw_21685. cbn [lo_module_0_stmt_44720 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_21679 in T. exact T. Qed.
Lemma type_21409 : TE.vtyp (21409%num) te=Fuint 64.
Proof. have [T _]:=raw_21409. cbn [lo_module_0_stmt_45000 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. exact T. Qed.
Lemma type_21410 : TE.vtyp (21410%num) te=Fuint 64.
Proof. have [T _]:=raw_21410. cbn [lo_module_0_stmt_45001 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_20102 in T. exact T. Qed.
Lemma type_21408 : TE.vtyp (21408%num) te=Fuint 64.
Proof. have [T _]:=raw_21408. cbn [lo_module_0_stmt_45002 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_21410 in T. exact T. Qed.
Lemma type_21139 : TE.vtyp (21139%num) te=Fuint 64.
Proof. have [T _]:=raw_21139. cbn [lo_module_0_stmt_45274 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. exact T. Qed.
Lemma type_21138 : TE.vtyp (21138%num) te=Fuint 64.
Proof. have [T _]:=raw_21138. cbn [lo_module_0_stmt_45275 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T. rewrite type_20102 in T. exact T. Qed.
Lemma width_21679 : size (Store.acc (21679%num) store)=5.
Proof. have [T Saved]:=raw_21679. rewrite Saved -T type_21679 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_20102 : size (Store.acc (20102%num) store)=64.
Proof. have [T Saved]:=raw_20102. rewrite Saved -T type_20102 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21956 : size (Store.acc (21956%num) store)=64.
Proof. have [T Saved]:=raw_21956. rewrite Saved -T type_21956 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21957 : size (Store.acc (21957%num) store)=64.
Proof. have [T Saved]:=raw_21957. rewrite Saved -T type_21957 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21955 : size (Store.acc (21955%num) store)=64.
Proof. have [T Saved]:=raw_21955. rewrite Saved -T type_21955 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21686 : size (Store.acc (21686%num) store)=64.
Proof. have [T Saved]:=raw_21686. rewrite Saved -T type_21686 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21685 : size (Store.acc (21685%num) store)=64.
Proof. have [T Saved]:=raw_21685. rewrite Saved -T type_21685 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_17339 : size (Store.acc (17339%num) store)=64.
Proof. have [T Saved]:=raw_17339. rewrite Saved -T type_17339 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21409 : size (Store.acc (21409%num) store)=64.
Proof. have [T Saved]:=raw_21409. rewrite Saved -T type_21409 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21410 : size (Store.acc (21410%num) store)=64.
Proof. have [T Saved]:=raw_21410. rewrite Saved -T type_21410 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21408 : size (Store.acc (21408%num) store)=64.
Proof. have [T Saved]:=raw_21408. rewrite Saved -T type_21408 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21139 : size (Store.acc (21139%num) store)=64.
Proof. have [T Saved]:=raw_21139. rewrite Saved -T type_21139 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_21138 : size (Store.acc (21138%num) store)=64.
Proof. have [T Saved]:=raw_21138. rewrite Saved -T type_21138 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_15509 : size (Store.acc (15509%num) store)=64.
Proof. have [T Saved]:=raw_15509. rewrite Saved -T type_15509 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_16439 : size (Store.acc (16439%num) store)=64.
Proof. have [T Saved]:=raw_16439. rewrite Saved -T type_16439 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_18298 : size (Store.acc (18298%num) store)=64.
Proof. have [T Saved]:=raw_18298. rewrite Saved -T type_18298 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_19224 : size (Store.acc (19224%num) store)=64.
Proof. have [T Saved]:=raw_19224. rewrite Saved -T type_19224 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma width_20421 : size (Store.acc (20421%num) store)=64.
Proof. have [T Saved]:=raw_20421. rewrite Saved -T type_20421 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma value_21957 : Store.acc (21957%num) store=zext 59 (Store.acc (21679%num) store).
Proof.
 have [_ Saved]:=raw_21957.
 cbn [lo_module_0_stmt_44446 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21679 in Saved.
 rewrite (cat_zero_value _ _ _ type_21679) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_zext width_21679.
Qed.
Lemma value_21955 : Store.acc (21955%num) store=invB (Store.acc (21957%num) store).
Proof.
 have [_ Saved]:=raw_21955.
 cbn [lo_module_0_stmt_44447 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21957 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ type_21957) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_invB width_21957.
Qed.
Lemma value_21685 : Store.acc (21685%num) store=zext 59 (Store.acc (21679%num) store).
Proof.
 have [_ Saved]:=raw_21685.
 cbn [lo_module_0_stmt_44720 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21679 in Saved.
 rewrite (cat_zero_value _ _ _ type_21679) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_zext width_21679.
Qed.
Lemma value_17339 : Store.acc (17339%num) store=zext 59 (Store.acc (21679%num) store).
Proof.
 have [_ Saved]:=raw_17339.
 cbn [lo_module_0_stmt_44729 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21679 in Saved.
 rewrite (cat_zero_value _ _ _ type_21679) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_zext width_21679.
Qed.
Lemma value_21410 : Store.acc (21410%num) store=(Store.acc (20102%num) store).
Proof.
 have [_ Saved]:=raw_21410.
 cbn [lo_module_0_stmt_45001 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_20102 in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite  width_20102.
Qed.
Lemma value_21408 : Store.acc (21408%num) store=invB (Store.acc (21410%num) store).
Proof.
 have [_ Saved]:=raw_21408.
 cbn [lo_module_0_stmt_45002 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21410 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.not_value _ _ _ type_21410) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_invB width_21410.
Qed.
Lemma value_21138 : Store.acc (21138%num) store=(Store.acc (20102%num) store).
Proof.
 have [_ Saved]:=raw_21138.
 cbn [lo_module_0_stmt_45275 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_20102 in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite  width_20102.
Qed.
Lemma value_15509 : Store.acc (15509%num) store=andB (Store.acc (21956%num) store) (Store.acc (21955%num) store).
Proof.
 have [_ Saved]:=raw_15509.
 cbn [lo_module_0_stmt_44448 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21956 type_21955 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ type_21956 type_21955) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_andB width_21956 width_21955.
Qed.
Lemma value_16439 : Store.acc (16439%num) store=orB (Store.acc (21686%num) store) (Store.acc (21685%num) store).
Proof.
 have [_ Saved]:=raw_16439.
 cbn [lo_module_0_stmt_44721 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21686 type_21685 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ type_21686 type_21685) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_orB width_21686 width_21685.
Qed.
Lemma value_18298 : Store.acc (18298%num) store=andB (Store.acc (21409%num) store) (Store.acc (21408%num) store).
Proof.
 have [_ Saved]:=raw_18298.
 cbn [lo_module_0_stmt_45003 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21409 type_21408 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ type_21409 type_21408) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_andB width_21409 width_21408.
Qed.
Lemma value_19224 : Store.acc (19224%num) store=orB (Store.acc (21139%num) store) (Store.acc (21138%num) store).
Proof.
 have [_ Saved]:=raw_19224.
 cbn [lo_module_0_stmt_45276 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_21139 type_21138 in Saved.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ type_21139 type_21138) in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite size_orB width_21139 width_21138.
Qed.
Lemma value_20421 : Store.acc (20421%num) store=(Store.acc (20102%num) store).
Proof.
 have [_ Saved]:=raw_20421.
 cbn [lo_module_0_stmt_46038 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Saved.
 rewrite type_20102 in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Saved.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width in Saved; first exact Saved.
 by rewrite  width_20102.
Qed.
Theorem reference_csrrci : (Store.acc (15509%num) store)=andB (Store.acc (21956%num) store) (invB (zext 59 (Store.acc (21679%num) store))).
Proof. by rewrite value_15509 value_21955 value_21957. Qed.
Theorem align_csrrci :
 (Store.acc (41539%num) store)=from_nat 7 7 ->
 (Store.acc (42046%num) store)=(Store.acc (21956%num) store) ->
 (Store.acc (44069%num) store)=(zext 59 (Store.acc (21679%num) store)) ->
 (Store.acc (43706%num) store)=(Store.acc (15509%num) store).
Proof. move=> Op Read Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrci view Op) reference_csrrci Read Operand. Qed.
Theorem reference_csrrsi : (Store.acc (16439%num) store)=orB (Store.acc (21686%num) store) (zext 59 (Store.acc (21679%num) store)).
Proof. by rewrite value_16439 value_21685. Qed.
Theorem align_csrrsi :
 (Store.acc (41539%num) store)=from_nat 7 6 ->
 (Store.acc (42046%num) store)=(Store.acc (21686%num) store) ->
 (Store.acc (44069%num) store)=(zext 59 (Store.acc (21679%num) store)) ->
 (Store.acc (43706%num) store)=(Store.acc (16439%num) store).
Proof. move=> Op Read Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrsi view Op) reference_csrrsi Read Operand. Qed.
Theorem reference_csrrwi : (Store.acc (17339%num) store)=zext 59 (Store.acc (21679%num) store).
Proof. by rewrite value_17339. Qed.
Theorem align_csrrwi :
 (Store.acc (41539%num) store)=from_nat 7 5 ->
 (Store.acc (44069%num) store)=(zext 59 (Store.acc (21679%num) store)) ->
 (Store.acc (43706%num) store)=(Store.acc (17339%num) store).
Proof. move=> Op Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrwi view Op) reference_csrrwi Operand. Qed.
Theorem reference_csrrc : (Store.acc (18298%num) store)=andB (Store.acc (21409%num) store) (invB (Store.acc (20102%num) store)).
Proof. by rewrite value_18298 value_21408 value_21410. Qed.
Theorem align_csrrc :
 (Store.acc (41539%num) store)=from_nat 7 3 ->
 (Store.acc (42046%num) store)=(Store.acc (21409%num) store) ->
 (Store.acc (41541%num) store)=(Store.acc (20102%num) store) ->
 (Store.acc (43706%num) store)=(Store.acc (18298%num) store).
Proof. move=> Op Read Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrc view Op) reference_csrrc Read Operand. Qed.
Theorem reference_csrrs : (Store.acc (19224%num) store)=orB (Store.acc (21139%num) store) (Store.acc (20102%num) store).
Proof. by rewrite value_19224 value_21138. Qed.
Theorem align_csrrs :
 (Store.acc (41539%num) store)=from_nat 7 2 ->
 (Store.acc (42046%num) store)=(Store.acc (21139%num) store) ->
 (Store.acc (41541%num) store)=(Store.acc (20102%num) store) ->
 (Store.acc (43706%num) store)=(Store.acc (19224%num) store).
Proof. move=> Op Read Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrs view Op) reference_csrrs Read Operand. Qed.
Theorem reference_csrrw : (Store.acc (20421%num) store)=(Store.acc (20102%num) store).
Proof. by rewrite value_20421. Qed.
Theorem align_csrrw :
 (Store.acc (41539%num) store)=from_nat 7 1 ->
 (Store.acc (41541%num) store)=(Store.acc (20102%num) store) ->
 (Store.acc (43706%num) store)=(Store.acc (20421%num) store).
Proof. move=> Op Operand. by rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.csrrw view Op) reference_csrrw Operand. Qed.
Definition reference_math_value : bits :=
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (15800%num) then andB (Store.acc (21956%num) store) (invB (zext 59 (Store.acc (21679%num) store))) else
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (16729%num) then orB (Store.acc (21686%num) store) (zext 59 (Store.acc (21679%num) store)) else
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (17629%num) then zext 59 (Store.acc (21679%num) store) else
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (18588%num) then andB (Store.acc (21409%num) store) (invB (Store.acc (20102%num) store)) else
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (19514%num) then orB (Store.acc (21139%num) store) (Store.acc (20102%num) store) else
 if ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice store == (20416%num) then (Store.acc (20102%num) store) else
(Store.acc (14660%num) store).
Theorem actual_reference_math : Store.acc (9834%num) store=reference_math_value.
Proof.
 rewrite (ReferenceMscratchWriteEffects.ReferenceMscratchWriteEffects.actual_effect_value view).
 unfold ReferenceMscratchWriteEffects.ReferenceMscratchWriteEffects.effect_value,reference_math_value.
 by rewrite reference_csrrci reference_csrrsi reference_csrrwi reference_csrrc reference_csrrs reference_csrrw.
Qed.
End Actual.
Print Assumptions actual_reference_math.
Print Assumptions align_csrrci.
Print Assumptions align_csrrsi.
Print Assumptions align_csrrwi.
Print Assumptions align_csrrc.
Print Assumptions align_csrrs.
Print Assumptions align_csrrw.
End MscratchWDataReferenceMath.
