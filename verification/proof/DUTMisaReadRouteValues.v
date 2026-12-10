From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchReadBindings MscratchReadTypes MscratchReadMath MscratchWDataMath UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts MisaActualWrite DUTMisaReadExtraBindings DUTMisaReadRouteGuards.
Module DUTMisaReadRouteValues.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MscratchWDataMath.MscratchWDataMath.
Module R:=MscratchReadTypes.MscratchReadTypes.
Module L:=LoFirrtl.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=C.current_values(V.view_state view).
Let te:=V.view_types view.
Lemma value_44256:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44256%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44256%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 4 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44256%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44260%num 64 ltac:(unfold R.fields;do 3 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44261 view Address)in Saved.
 change(Store.acc 44256%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44255:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44255%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44255%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 6 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44255%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44257%num 64 ltac:(unfold R.fields;do 5 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44258 view Address)in Saved.
 change(Store.acc 44255%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44251:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44251%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44251%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 7 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44251%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44256%num 64 ltac:(unfold R.fields;do 2 right;left;reflexivity). have RightType:=R.field_type view 44255%num 64 ltac:(unfold R.fields;do 4 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44256 Address)(value_44255 Address)in Saved.
 change(Store.acc 44251%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44250:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44250%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44250%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 9 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44250%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44252%num 64 ltac:(unfold R.fields;do 8 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44253 view Address)in Saved.
 change(Store.acc 44250%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44246:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44246%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44246%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 10 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44246%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44251%num 64 ltac:(unfold R.fields;do 6 right;left;reflexivity). have RightType:=R.field_type view 44250%num 64 ltac:(unfold R.fields;do 7 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44251 Address)(value_44250 Address)in Saved.
 change(Store.acc 44246%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44245:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44245%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44245%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 12 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44245%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44247%num 64 ltac:(unfold R.fields;do 11 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44248 view Address)in Saved.
 change(Store.acc 44245%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44241:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44241%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44241%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 13 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44241%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44246%num 64 ltac:(unfold R.fields;do 9 right;left;reflexivity). have RightType:=R.field_type view 44245%num 64 ltac:(unfold R.fields;do 10 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44246 Address)(value_44245 Address)in Saved.
 change(Store.acc 44241%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44240:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44240%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44240%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 15 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44240%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44242%num 64 ltac:(unfold R.fields;do 14 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44243 view Address)in Saved.
 change(Store.acc 44240%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44236:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44236%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44236%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 16 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44236%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44241%num 64 ltac:(unfold R.fields;do 12 right;left;reflexivity). have RightType:=R.field_type view 44240%num 64 ltac:(unfold R.fields;do 13 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44241 Address)(value_44240 Address)in Saved.
 change(Store.acc 44236%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44235:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44235%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44235%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 18 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44235%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44237%num 64 ltac:(unfold R.fields;do 17 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44238 view Address)in Saved.
 change(Store.acc 44235%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44231:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44231%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44231%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 19 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44231%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44236%num 64 ltac:(unfold R.fields;do 15 right;left;reflexivity). have RightType:=R.field_type view 44235%num 64 ltac:(unfold R.fields;do 16 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44236 Address)(value_44235 Address)in Saved.
 change(Store.acc 44231%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44230:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44230%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44230%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 21 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44230%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44232%num 64 ltac:(unfold R.fields;do 20 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44233 view Address)in Saved.
 change(Store.acc 44230%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44226:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44226%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44226%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 22 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44226%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44231%num 64 ltac:(unfold R.fields;do 18 right;left;reflexivity). have RightType:=R.field_type view 44230%num 64 ltac:(unfold R.fields;do 19 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44231 Address)(value_44230 Address)in Saved.
 change(Store.acc 44226%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44225:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44225%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44225%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 24 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44225%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44227%num 64 ltac:(unfold R.fields;do 23 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44228 view Address)in Saved.
 change(Store.acc 44225%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44221:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44221%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44221%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 25 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44221%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44226%num 64 ltac:(unfold R.fields;do 21 right;left;reflexivity). have RightType:=R.field_type view 44225%num 64 ltac:(unfold R.fields;do 22 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44226 Address)(value_44225 Address)in Saved.
 change(Store.acc 44221%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44220:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44220%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44220%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 27 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44220%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44222%num 64 ltac:(unfold R.fields;do 26 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44223 view Address)in Saved.
 change(Store.acc 44220%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44216:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44216%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44216%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 28 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44216%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44221%num 64 ltac:(unfold R.fields;do 24 right;left;reflexivity). have RightType:=R.field_type view 44220%num 64 ltac:(unfold R.fields;do 25 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44221 Address)(value_44220 Address)in Saved.
 change(Store.acc 44216%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44215:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44215%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44215%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 30 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44215%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44217%num 64 ltac:(unfold R.fields;do 29 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44218 view Address)in Saved.
 change(Store.acc 44215%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44211:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44211%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44211%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 31 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44211%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44216%num 64 ltac:(unfold R.fields;do 27 right;left;reflexivity). have RightType:=R.field_type view 44215%num 64 ltac:(unfold R.fields;do 28 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44216 Address)(value_44215 Address)in Saved.
 change(Store.acc 44211%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44210:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44210%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44210%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 33 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44210%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44212%num 64 ltac:(unfold R.fields;do 32 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44213 view Address)in Saved.
 change(Store.acc 44210%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44207:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44207%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44207%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 34 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44207%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44211%num 64 ltac:(unfold R.fields;do 30 right;left;reflexivity). have RightType:=R.field_type view 44210%num 64 ltac:(unfold R.fields;do 31 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44211 Address)(value_44210 Address)in Saved.
 change(Store.acc 44207%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44206:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44206%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44206%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 36 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44206%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44208%num 64 ltac:(unfold R.fields;do 35 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44209 view Address)in Saved.
 change(Store.acc 44206%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44202:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44202%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44202%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 37 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44202%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44207%num 64 ltac:(unfold R.fields;do 33 right;left;reflexivity). have RightType:=R.field_type view 44206%num 64 ltac:(unfold R.fields;do 34 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44207 Address)(value_44206 Address)in Saved.
 change(Store.acc 44202%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44201:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44201%num store=zeros 12.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44201%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 39 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44201%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44203%num 12 ltac:(unfold R.fields;do 38 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType P.value_mux in Saved.
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType !P.value_ref(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44204 view Address)in Saved.
 change(Store.acc 44201%num store=zeros 12)in Saved. exact Saved.
Qed.
Lemma value_44197:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44197%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44197%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 40 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44197%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44202%num 64 ltac:(unfold R.fields;do 36 right;left;reflexivity). have RightType:=R.field_type view 44201%num 12 ltac:(unfold R.fields;do 37 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType LoExpressionFacts.value_binary in Saved.
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType !P.value_ref(value_44202 Address)(value_44201 Address)in Saved.
 change(Store.acc 44197%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44196:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44196%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44196%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 42 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44196%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44198%num 64 ltac:(unfold R.fields;do 41 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44199 view Address)in Saved.
 change(Store.acc 44196%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44192:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44192%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44192%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 43 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44192%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44197%num 64 ltac:(unfold R.fields;do 39 right;left;reflexivity). have RightType:=R.field_type view 44196%num 64 ltac:(unfold R.fields;do 40 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44197 Address)(value_44196 Address)in Saved.
 change(Store.acc 44192%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44191:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44191%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44191%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 45 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44191%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44193%num 64 ltac:(unfold R.fields;do 44 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44194 view Address)in Saved.
 change(Store.acc 44191%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44187:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44187%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44187%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 46 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44187%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44192%num 64 ltac:(unfold R.fields;do 42 right;left;reflexivity). have RightType:=R.field_type view 44191%num 64 ltac:(unfold R.fields;do 43 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44192 Address)(value_44191 Address)in Saved.
 change(Store.acc 44187%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44186:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44186%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44186%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 48 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44186%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44188%num 64 ltac:(unfold R.fields;do 47 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44189 view Address)in Saved.
 change(Store.acc 44186%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44182:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44182%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44182%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 49 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44182%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44187%num 64 ltac:(unfold R.fields;do 45 right;left;reflexivity). have RightType:=R.field_type view 44186%num 64 ltac:(unfold R.fields;do 46 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44187 Address)(value_44186 Address)in Saved.
 change(Store.acc 44182%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44181:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44181%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44181%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 51 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44181%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44183%num 64 ltac:(unfold R.fields;do 50 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44184 view Address)in Saved.
 change(Store.acc 44181%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44177:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44177%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44177%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 52 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44177%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44182%num 64 ltac:(unfold R.fields;do 48 right;left;reflexivity). have RightType:=R.field_type view 44181%num 64 ltac:(unfold R.fields;do 49 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44182 Address)(value_44181 Address)in Saved.
 change(Store.acc 44177%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44176:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44176%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44176%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 54 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44176%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44178%num 64 ltac:(unfold R.fields;do 53 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44179 view Address)in Saved.
 change(Store.acc 44176%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44172:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44172%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44172%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 55 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44172%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44177%num 64 ltac:(unfold R.fields;do 51 right;left;reflexivity). have RightType:=R.field_type view 44176%num 64 ltac:(unfold R.fields;do 52 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44177 Address)(value_44176 Address)in Saved.
 change(Store.acc 44172%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44171:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44171%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44171%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 57 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44171%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44173%num 64 ltac:(unfold R.fields;do 56 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44174 view Address)in Saved.
 change(Store.acc 44171%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44167:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44167%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44167%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 58 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44167%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44172%num 64 ltac:(unfold R.fields;do 54 right;left;reflexivity). have RightType:=R.field_type view 44171%num 64 ltac:(unfold R.fields;do 55 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44172 Address)(value_44171 Address)in Saved.
 change(Store.acc 44167%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44170:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44170%num store=ones 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44170%num _ ltac:(apply DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.pending;unfold DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.statements;do 0 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44170%num _ Node Logic.eq_refl.
 change(Store.acc 44170%num store=ones 64)in Saved. exact Saved.
Qed.
Lemma value_44168:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44168%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44168%num _ ltac:(apply DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.pending;unfold DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.statements;do 1 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44168%num _ Node Logic.eq_refl.
 have RegType:=MisaActualWrite.MisaActualWrite.register_type view.
 have MaskType:TE.vtyp 44170%num te=Fuint 64.
 { have MaskNode:=V.view_nodes view 44170%num _ ltac:(apply DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.pending;unfold DUTMisaReadExtraBindings.DUTMisaReadExtraBindings.statements;left;reflexivity).
    have[MaskEquation _]:=P.node_legacy choices phase[::]te store 44170%num _ MaskNode Logic.eq_refl. exact MaskEquation. }
 cbn[L.type_of_fexpr]in Saved. rewrite RegType MaskType in Saved.
 rewrite(M.and_value _ _ _ _ RegType MaskType)(value_44170 Address)MscratchReadMath.MscratchReadMath.fit_and_ones in Saved. exact Saved.
Qed.
Lemma value_44166:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44166%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44166%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 60 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44166%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44168%num 64 ltac:(unfold R.fields;do 59 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44169 view Address)in Saved.
 change(Store.acc 44166%num store=C.fit(Fuint 64)(Store.acc 44168%num store))in Saved. by rewrite Saved(value_44168 Address)P.fit_idempotent.
Qed.
Lemma value_44162:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44162%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44162%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 61 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44162%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44167%num 64 ltac:(unfold R.fields;do 57 right;left;reflexivity). have RightType:=R.field_type view 44166%num 64 ltac:(unfold R.fields;do 58 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44167 Address)(value_44166 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_left _ Width)P.fit_idempotent.
Qed.
Lemma value_44161:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44161%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44161%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 63 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44161%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44163%num 64 ltac:(unfold R.fields;do 62 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44164 view Address)in Saved.
 change(Store.acc 44161%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44157:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44157%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44157%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 64 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44157%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44162%num 64 ltac:(unfold R.fields;do 60 right;left;reflexivity). have RightType:=R.field_type view 44161%num 64 ltac:(unfold R.fields;do 61 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44162 Address)(value_44161 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44156:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44156%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44156%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 66 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44156%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44158%num 64 ltac:(unfold R.fields;do 65 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44159 view Address)in Saved.
 change(Store.acc 44156%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44152:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44152%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44152%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 67 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44152%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44157%num 64 ltac:(unfold R.fields;do 63 right;left;reflexivity). have RightType:=R.field_type view 44156%num 64 ltac:(unfold R.fields;do 64 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44157 Address)(value_44156 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44151:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44151%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44151%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 69 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44151%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44153%num 64 ltac:(unfold R.fields;do 68 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44154 view Address)in Saved.
 change(Store.acc 44151%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44146:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44146%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44146%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 70 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44146%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44152%num 64 ltac:(unfold R.fields;do 66 right;left;reflexivity). have RightType:=R.field_type view 44151%num 64 ltac:(unfold R.fields;do 67 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44152 Address)(value_44151 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44145:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44145%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44145%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 72 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44145%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44147%num 64 ltac:(unfold R.fields;do 71 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44148 view Address)in Saved.
 change(Store.acc 44145%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44141:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44141%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44141%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 73 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44141%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44146%num 64 ltac:(unfold R.fields;do 69 right;left;reflexivity). have RightType:=R.field_type view 44145%num 64 ltac:(unfold R.fields;do 70 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44146 Address)(value_44145 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44140:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44140%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44140%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 75 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44140%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44142%num 64 ltac:(unfold R.fields;do 74 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44143 view Address)in Saved.
 change(Store.acc 44140%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44136:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44136%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44136%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 76 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44136%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44141%num 64 ltac:(unfold R.fields;do 72 right;left;reflexivity). have RightType:=R.field_type view 44140%num 64 ltac:(unfold R.fields;do 73 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44141 Address)(value_44140 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44135:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44135%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44135%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 78 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44135%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44137%num 64 ltac:(unfold R.fields;do 77 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44138 view Address)in Saved.
 change(Store.acc 44135%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44131:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44131%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44131%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 79 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44131%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44136%num 64 ltac:(unfold R.fields;do 75 right;left;reflexivity). have RightType:=R.field_type view 44135%num 64 ltac:(unfold R.fields;do 76 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44136 Address)(value_44135 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44130:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44130%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44130%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 81 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44130%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44132%num 64 ltac:(unfold R.fields;do 80 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44133 view Address)in Saved.
 change(Store.acc 44130%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44126:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44126%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44126%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 82 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44126%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44131%num 64 ltac:(unfold R.fields;do 78 right;left;reflexivity). have RightType:=R.field_type view 44130%num 64 ltac:(unfold R.fields;do 79 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44131 Address)(value_44130 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44125:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44125%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44125%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 84 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44125%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44127%num 64 ltac:(unfold R.fields;do 83 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44128 view Address)in Saved.
 change(Store.acc 44125%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44121:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44121%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44121%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 85 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44121%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44126%num 64 ltac:(unfold R.fields;do 81 right;left;reflexivity). have RightType:=R.field_type view 44125%num 64 ltac:(unfold R.fields;do 82 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44126 Address)(value_44125 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44120:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44120%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44120%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 87 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44120%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44122%num 64 ltac:(unfold R.fields;do 86 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44123 view Address)in Saved.
 change(Store.acc 44120%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44116:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44116%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44116%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 88 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44116%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44121%num 64 ltac:(unfold R.fields;do 84 right;left;reflexivity). have RightType:=R.field_type view 44120%num 64 ltac:(unfold R.fields;do 85 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44121 Address)(value_44120 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44115:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44115%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44115%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 90 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44115%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44117%num 64 ltac:(unfold R.fields;do 89 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44118 view Address)in Saved.
 change(Store.acc 44115%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44111:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44111%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44111%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 91 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44111%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44116%num 64 ltac:(unfold R.fields;do 87 right;left;reflexivity). have RightType:=R.field_type view 44115%num 64 ltac:(unfold R.fields;do 88 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44116 Address)(value_44115 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44110:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44110%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44110%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 93 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44110%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44112%num 64 ltac:(unfold R.fields;do 1 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44113 view Address)in Saved.
 change(Store.acc 44110%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44106:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44106%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44106%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 94 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44106%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44111%num 64 ltac:(unfold R.fields;do 90 right;left;reflexivity). have RightType:=R.field_type view 44110%num 64 ltac:(unfold R.fields;do 91 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44111 Address)(value_44110 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44105:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44105%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44105%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 96 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44105%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44107%num 64 ltac:(unfold R.fields;do 94 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44108 view Address)in Saved.
 change(Store.acc 44105%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44101:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44101%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44101%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 97 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44101%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44106%num 64 ltac:(unfold R.fields;do 92 right;left;reflexivity). have RightType:=R.field_type view 44105%num 64 ltac:(unfold R.fields;do 93 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44106 Address)(value_44105 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44100:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44100%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44100%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 99 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44100%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44102%num 64 ltac:(unfold R.fields;do 97 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44103 view Address)in Saved.
 change(Store.acc 44100%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44096:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44096%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44096%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 100 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44096%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44101%num 64 ltac:(unfold R.fields;do 95 right;left;reflexivity). have RightType:=R.field_type view 44100%num 64 ltac:(unfold R.fields;do 96 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44101 Address)(value_44100 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44095:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44095%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44095%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 102 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44095%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44097%num 64 ltac:(unfold R.fields;do 100 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44098 view Address)in Saved.
 change(Store.acc 44095%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44091:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44091%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44091%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 103 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44091%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44096%num 64 ltac:(unfold R.fields;do 98 right;left;reflexivity). have RightType:=R.field_type view 44095%num 64 ltac:(unfold R.fields;do 99 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44096 Address)(value_44095 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44090:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44090%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44090%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 105 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44090%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44092%num 64 ltac:(unfold R.fields;do 103 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44093 view Address)in Saved.
 change(Store.acc 44090%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44086:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44086%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44086%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 106 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44086%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44091%num 64 ltac:(unfold R.fields;do 101 right;left;reflexivity). have RightType:=R.field_type view 44090%num 64 ltac:(unfold R.fields;do 102 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44091 Address)(value_44090 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44085:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44085%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44085%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 108 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44085%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44087%num 64 ltac:(unfold R.fields;do 106 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44088 view Address)in Saved.
 change(Store.acc 44085%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44081:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44081%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44081%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 109 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44081%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44086%num 64 ltac:(unfold R.fields;do 104 right;left;reflexivity). have RightType:=R.field_type view 44085%num 64 ltac:(unfold R.fields;do 105 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44086 Address)(value_44085 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44080:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44080%num store=zeros 64.
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44080%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 111 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44080%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44082%num 64 ltac:(unfold R.fields;do 109 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType(M.mux_zero _ _ _ _ SourceType)(DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.guard_44083 view Address)in Saved.
 change(Store.acc 44080%num store=zeros 64)in Saved. exact Saved.
Qed.
Lemma value_44079:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44079%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44079%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 112 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44079%num _ Node Logic.eq_refl.
 have LeftType:=R.field_type view 44081%num 64 ltac:(unfold R.fields;do 107 right;left;reflexivity). have RightType:=R.field_type view 44080%num 64 ltac:(unfold R.fields;do 108 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite LeftType RightType(M.or_value _ _ _ _ LeftType RightType)(value_44081 Address)(value_44080 Address)in Saved.
 have Width:size(C.fit(Fuint 64)(Store.acc 41911%num store)) = 64 by rewrite P.fit_uint_low size_low.
 by rewrite Saved(M.or_zero_right _ Width)P.fit_idempotent.
Qed.
Lemma value_44078:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44078%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44078%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 113 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44078%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44079%num 64 ltac:(unfold R.fields;do 110 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType P.value_ref(value_44079 Address)in Saved.
 rewrite P.fit_idempotent in Saved. exact Saved.
Qed.
Lemma value_42046:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 42046%num store=C.fit(Fuint 64)(Store.acc 41911%num store).
Proof.
 move=>Address.
 have Node:=V.view_nodes view 42046%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 114 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 42046%num _ Node Logic.eq_refl.
 have SourceType:=R.field_type view 44078%num 64 ltac:(unfold R.fields;do 111 right;left;reflexivity).
 cbn[L.type_of_fexpr]in Saved. rewrite SourceType P.value_ref(value_44078 Address)in Saved.
 rewrite P.fit_idempotent in Saved. exact Saved.
Qed.
End Actual.
Print Assumptions value_42046.
End DUTMisaReadRouteValues.
