From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceCSRNop ReferenceMscratchCSRRWIZimmBindings CSRReferenceSourceFields TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.
Module CSRReferenceSourceMux.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Section Edge.
Context {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Lemma checked_types : forall id,List.In id ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5 -> TE.vtyp id te=Fuint 5.
Proof.
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.source_nodes ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier. constructor;first exact (ReferenceCSRNop.ReferenceCSRNop.instruction_wire_type view). constructor. }
 exact (TypeFlowCertificates.checked_type_targets_sound ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5 (Fuint 5) te Front Equations ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.cert5).
Qed.
Theorem actual_selected_index :
 ( is_zero(Store.acc 15276%num store)=false \/ is_zero(Store.acc 16207%num store)=false \/ is_zero(Store.acc 17133%num store)=false \/ is_zero(Store.acc 18066%num store)=false \/ is_zero(Store.acc 18992%num store)=false \/ is_zero(Store.acc 19917%num store)=false) ->
 Store.acc 21679%num store=if is_zero(Store.acc 9772%num store) then zeros 5 else extract 19 15 (Store.acc 14936%num store).
Proof.
 move=> Active.
 have [F40184 [F40186 [F40188 [F40190 [F40192 [F40194 F40196]]]]]]:=CSRReferenceSourceFields.CSRReferenceSourceFields.actual_source_fields view.
 have Fit:LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc 14936%num store))=extract 19 15 (Store.acc 14936%num store) by apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; exact (size_extract 19 15 _).
 have T40184:=checked_types (40184%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 0 right;left;reflexivity).
 have T40186:=checked_types (40186%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 1 right;left;reflexivity).
 have T40188:=checked_types (40188%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 2 right;left;reflexivity).
 have T40190:=checked_types (40190%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 3 right;left;reflexivity).
 have T40192:=checked_types (40192%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 4 right;left;reflexivity).
 have T40194:=checked_types (40194%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 5 right;left;reflexivity).
 have T40196:=checked_types (40196%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 6 right;left;reflexivity).
 have T40195:=checked_types (40195%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 176 right;left;reflexivity).
 have T40193:=checked_types (40193%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 177 right;left;reflexivity).
 have T40191:=checked_types (40191%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 178 right;left;reflexivity).
 have T40189:=checked_types (40189%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 179 right;left;reflexivity).
 have T40187:=checked_types (40187%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 180 right;left;reflexivity).
 have T40185:=checked_types (40185%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 181 right;left;reflexivity).
 have T40183:=checked_types (40183%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 182 right;left;reflexivity).
 have T40182:=checked_types (40182%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 183 right;left;reflexivity).
 have T40181:=checked_types (40181%num) ltac:(unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 184 right;left;reflexivity).
 have N40193:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40193%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 189 right;left;reflexivity).
 have [_ E40193]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40193%num) _ N40193 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40193.
 cbn [LoFirrtl.type_of_fexpr] in E40193. rewrite T40196 T40195 !zext0 F40196 in E40193.
 have N40191:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40191%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 190 right;left;reflexivity).
 have [_ E40191]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40191%num) _ N40191 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40191.
 cbn [LoFirrtl.type_of_fexpr] in E40191. rewrite T40194 T40193 !zext0 F40194 in E40191.
 have N40189:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40189%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 191 right;left;reflexivity).
 have [_ E40189]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40189%num) _ N40189 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40189.
 cbn [LoFirrtl.type_of_fexpr] in E40189. rewrite T40192 T40191 !zext0 F40192 in E40189.
 have N40187:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40187%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 192 right;left;reflexivity).
 have [_ E40187]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40187%num) _ N40187 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40187.
 cbn [LoFirrtl.type_of_fexpr] in E40187. rewrite T40190 T40189 !zext0 F40190 in E40187.
 have N40185:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40185%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 193 right;left;reflexivity).
 have [_ E40185]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40185%num) _ N40185 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40185.
 cbn [LoFirrtl.type_of_fexpr] in E40185. rewrite T40188 T40187 !zext0 F40188 in E40185.
 have N40183:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40183%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 194 right;left;reflexivity).
 have [_ E40183]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40183%num) _ N40183 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40183.
 cbn [LoFirrtl.type_of_fexpr] in E40183. rewrite T40186 T40185 !zext0 F40186 in E40183.
 have N40182:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40182%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 195 right;left;reflexivity).
 have [_ E40182]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40182%num) _ N40182 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E40182.
 cbn [LoFirrtl.type_of_fexpr] in E40182. rewrite T40184 T40183 !zext0 F40184 in E40182.
 have N40181:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (40181%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 196 right;left;reflexivity).
 have [_ E40181]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40181%num) _ N40181 Logic.eq_refl.
 have N21679:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (21679%num) _ ltac:(apply ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending;unfold ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 197 right;left;reflexivity).
 have [_ E21679]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21679%num) _ N21679 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40181.
 cbn [LoFirrtl.type_of_fexpr] in E40181. rewrite T40182 !zext0 in E40181.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E21679. cbn [LoFirrtl.type_of_fexpr] in E21679. rewrite T40181 in E21679.
 have Selected:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store).
 { destruct Active as [A|[A|[A|[A|[A|A]]]]].
 - rewrite A Fit in E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 - rewrite A Fit in E40185.
   rewrite E40185 in E40183. have E40183f:Store.acc 40183%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15276%num store)) E40183=> E;rewrite Fit in E. clear E40183;rename E40183f into E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 - rewrite A Fit in E40187.
   rewrite E40187 in E40185. have E40185f:Store.acc 40185%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 16207%num store)) E40185=> E;rewrite Fit in E. clear E40185;rename E40185f into E40185.
   rewrite E40185 in E40183. have E40183f:Store.acc 40183%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15276%num store)) E40183=> E;rewrite Fit in E. clear E40183;rename E40183f into E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 - rewrite A Fit in E40189.
   rewrite E40189 in E40187. have E40187f:Store.acc 40187%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 17133%num store)) E40187=> E;rewrite Fit in E. clear E40187;rename E40187f into E40187.
   rewrite E40187 in E40185. have E40185f:Store.acc 40185%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 16207%num store)) E40185=> E;rewrite Fit in E. clear E40185;rename E40185f into E40185.
   rewrite E40185 in E40183. have E40183f:Store.acc 40183%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15276%num store)) E40183=> E;rewrite Fit in E. clear E40183;rename E40183f into E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 - rewrite A Fit in E40191.
   rewrite E40191 in E40189. have E40189f:Store.acc 40189%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 18066%num store)) E40189=> E;rewrite Fit in E. clear E40189;rename E40189f into E40189.
   rewrite E40189 in E40187. have E40187f:Store.acc 40187%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 17133%num store)) E40187=> E;rewrite Fit in E. clear E40187;rename E40187f into E40187.
   rewrite E40187 in E40185. have E40185f:Store.acc 40185%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 16207%num store)) E40185=> E;rewrite Fit in E. clear E40185;rename E40185f into E40185.
   rewrite E40185 in E40183. have E40183f:Store.acc 40183%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15276%num store)) E40183=> E;rewrite Fit in E. clear E40183;rename E40183f into E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 - rewrite A Fit in E40193.
   rewrite E40193 in E40191. have E40191f:Store.acc 40191%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 18992%num store)) E40191=> E;rewrite Fit in E. clear E40191;rename E40191f into E40191.
   rewrite E40191 in E40189. have E40189f:Store.acc 40189%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 18066%num store)) E40189=> E;rewrite Fit in E. clear E40189;rename E40189f into E40189.
   rewrite E40189 in E40187. have E40187f:Store.acc 40187%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 17133%num store)) E40187=> E;rewrite Fit in E. clear E40187;rename E40187f into E40187.
   rewrite E40187 in E40185. have E40185f:Store.acc 40185%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 16207%num store)) E40185=> E;rewrite Fit in E. clear E40185;rename E40185f into E40185.
   rewrite E40185 in E40183. have E40183f:Store.acc 40183%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15276%num store)) E40183=> E;rewrite Fit in E. clear E40183;rename E40183f into E40183.
   rewrite E40183 in E40182. have E40182f:Store.acc 40182%num store=extract 19 15 (Store.acc 14936%num store) by case: (is_zero(Store.acc 15269%num store)) E40182=> E;rewrite Fit in E. clear E40182;rename E40182f into E40182.
   exact E40182.
 }
 rewrite Selected in E40181.
 case Valid:(is_zero(Store.acc 9772%num store)) in E40181 *;rewrite E40181 in E21679.
 - exact E21679.
 - rewrite Fit in E21679. rewrite E21679 Fit. reflexivity.
Qed.
End Edge.
Print Assumptions actual_selected_index.
End CSRReferenceSourceMux.
