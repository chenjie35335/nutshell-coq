From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchReadBindings MscratchReadTypes MscratchReadMath MscratchWDataMath UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts MisaActualWrite DUTMisaReadExtraBindings.
Module DUTMisaReadRouteGuards.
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
Lemma address_type:TE.vtyp 43683%num te=Fuint 12.
Proof.
 have Node:=V.view_nodes view 43683%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 0 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 43683%num _ Node Logic.eq_refl.
 exact Q.
Qed.
Lemma guard_44261:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44261%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44261%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 3 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44261%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: false; true; false; false; true; false; false; false; true; true; true; true](from_nat 12 3858)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44258:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44258%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44258%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 5 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44258%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; false; false; false; false; false; false; true; true](from_nat 12 384)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44253:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44253%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44253%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 8 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44253%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; false; false; false; true; true; false; true; true; true](from_nat 12 945)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44248:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44248%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44248%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 11 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44248%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; true; false; false; false; true; false; true; true; true](from_nat 12 930)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44243:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44243%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44243%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 14 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44243%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; false; false; false; false; false; true; false; true](from_nat 12 320)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44238:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44238%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44238%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 17 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44238%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; true; false; false; false; false; false; false; true; true](from_nat 12 770)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44233:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44233%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44233%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 20 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44233%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: true; false; true; false; false; false; false; false; true](from_nat 12 261)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44228:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44228%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44228%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 23 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44228%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: true; false; false; false; false; false; true; false; true](from_nat 12 321)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44223:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44223%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44223%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 26 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44223%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; true; false; false; false; false; true; false; true; true](from_nat 12 834)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44218:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44218%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44218%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 29 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44218%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; true; true; false; false; false; false; false; true; true](from_nat 12 774)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44213:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44213%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44213%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 32 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44213%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: true; false; false; false; true; false; false; false; true; true; true; true](from_nat 12 3857)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44209:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44209%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44209%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 35 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44209%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; false; true; false; false; false; false; false; true](from_nat 12 260)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44204:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44204%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44204%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 38 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44204%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; false; true; false; false; false; true; false; true](from_nat 12 324)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44199:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44199%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44199%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 41 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44199%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; false; false; false; false; false; false; false; true](from_nat 12 256)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44194:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44194%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44194%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 44 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44194%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; false; true; false; false; false; false; false; true; true](from_nat 12 773)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44189:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44189%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44189%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 47 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44189%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; true; false; false; false; false; false; true; true](from_nat 12 772)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44184:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44184%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44184%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 50 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44184%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: true; false; false; false; false; false; false; false; true; true; false; true](from_nat 12 2817)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44179:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44179%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44179%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 53 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44179%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; true; false; false; true; true; false; true; true; true](from_nat 12 947)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44174:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44174%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44174%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 56 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44174%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: true; true; false; false; false; false; true; false; true](from_nat 12 323)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44169:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44169%num store=[::true].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44169%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 59 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44169%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; false; false; false; false; false; false; false; true; true](from_nat 12 769)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44164:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44164%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44164%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 62 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44164%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; false; false; false; false; false; false; true; true](from_nat 12 768)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44159:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44159%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44159%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 65 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44159%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: false; false; false; false; false; false; false; false; true; true; false; true](from_nat 12 2816)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44154:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44154%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44154%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 68 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44154%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; false; false; true; true; false; true; true; true](from_nat 12 944)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44148:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44148%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44148%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 71 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44148%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; true; false; false; false; true; false; true; true](from_nat 12 836)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44143:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44143%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44143%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 74 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44143%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: false; true; false; false; false; false; false; false; true; true; false; true](from_nat 12 2818)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44138:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44138%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44138%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 77 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44138%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; true; false; false; false; true; false; true; true; true](from_nat 12 931)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44133:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44133%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44133%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 80 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44133%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; true; false; false; false; false; false; false; true; true](from_nat 12 771)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44128:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44128%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44128%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 83 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44128%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; true; false; false; true; true; false; true; true; true](from_nat 12 946)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44123:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44123%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44123%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 86 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44123%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: true; true; false; false; true; false; false; false; true; true; true; true](from_nat 12 3859)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44118:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44118%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44118%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 89 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44118%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; false; false; false; false; true; false; true; true; true](from_nat 12 929)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44113:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44113%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44113%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 92 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44113%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; false; false; false; false; true; false; true; true](from_nat 12 832)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44108:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44108%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44108%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 95 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44108%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 12 [:: false; false; true; false; true; false; false; false; true; true; true; true](from_nat 12 3860)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44103:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44103%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44103%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 98 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44103%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; false; false; false; false; false; true; false; true; true](from_nat 12 833)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44098:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44098%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44098%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 101 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44098%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: true; true; false; false; false; false; true; false; true; true](from_nat 12 835)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44093:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44093%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44093%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 104 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44093%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; true; true; false; false; false; false; false; true](from_nat 12 262)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44088:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44088%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44088%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 107 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44088%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 10 [:: false; false; false; false; false; true; false; true; true; true](from_nat 12 928)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
Lemma guard_44083:Store.acc 43683%num store=from_nat 12 769 ->Store.acc 44083%num store=[::false].
Proof.
 move=>Address.
 have Node:=V.view_nodes view 44083%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 110 right;left;reflexivity).
 have[Q Saved]:=P.node_legacy choices phase[::]te store 44083%num _ Node Logic.eq_refl.
 have Width:size(Store.acc 43683%num store) = 12 by rewrite Address size_from_nat.
 rewrite(UIntLiteralComparison.UIntLiteralComparison.normalized 43683%num 12 9 [:: false; true; false; false; false; false; true; false; true](from_nat 12 322)store te address_type Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Saved.
 rewrite Address in Saved. exact Saved.
Qed.
End Actual.
End DUTMisaReadRouteGuards.
