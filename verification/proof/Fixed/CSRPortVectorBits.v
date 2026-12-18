From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import CSRPortFaultTypes CSRPortVectorWires CSRPortFaultMath.
From NutFixed Require CSRPortFaultWiring.
Module CSRPortVectorBits.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortFaultTypes.CSRPortFaultTypes
 CSRPortVectorWires.CSRPortVectorWires EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma single x:size x = 1 -> x=[::~~is_zero x].
Proof. by case:x=>[|[|][|b z]]. Qed.
Definition fields s:=Mask
 (active s 76029%num)
 (active s 76028%num)
 ((active s 78525%num) || (active s 76027%num))
 ((active s 78526%num) || (active s 76026%num))
 (active s 76025%num)
 (active s 76023%num)
 (active s 76022%num)
 (active s 76020%num)
 ((active s 78517%num) || (active s 76019%num))
 ((active s 78518%num) || (active s 76018%num))
 (active s 76017%num)
 ((active s 78516%num) || (active s 76016%num))
 (active s 76015%num)
 ((active s 78344%num) || (active s 76014%num))
 (active s 76013%num)
 ((active s 78342%num) || (active s 76012%num)).
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma b78438: Store.acc 78438%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20761 ltac:(do 118 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78439: Store.acc 78439%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20760 ltac:(do 117 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78436: Store.acc 78436%num s=[::(active s 78525%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20764 ltac:(do 115 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20759 ltac:(do 114 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78525%num s) = 1 by rewrite U -T (t78525 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78525 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78437: Store.acc 78437%num s=[::(active s 78526%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20763 ltac:(do 45 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20745 ltac:(do 44 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78526%num s) = 1 by rewrite U -T (t78526 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78526 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78432: Store.acc 78432%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20768 ltac:(do 36 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78433: Store.acc 78433%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20767 ltac:(do 35 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78430: Store.acc 78430%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20771 ltac:(do 33 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78431: Store.acc 78431%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20770 ltac:(do 32 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78424: Store.acc 78424%num s=[::(active s 78517%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20776 ltac:(do 28 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20754 ltac:(do 27 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78517%num s) = 1 by rewrite U -T (t78517 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78517 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78425: Store.acc 78425%num s=[::(active s 78518%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20775 ltac:(do 24 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20751 ltac:(do 23 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78518%num s) = 1 by rewrite U -T (t78518 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78518 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78422: Store.acc 78422%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20779 ltac:(do 19 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78423: Store.acc 78423%num s=[::(active s 78516%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20778 ltac:(do 18 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20748 ltac:(do 17 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78516%num s) = 1 by rewrite U -T (t78516 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78516 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78418: Store.acc 78418%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20783 ltac:(do 6 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78419: Store.acc 78419%num s=[::(active s 78344%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20782 ltac:(do 5 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20418 ltac:(do 4 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78344%num s) = 1 by rewrite U -T (t78344 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78344 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma b78416: Store.acc 78416%num s=[::false].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20786 ltac:(do 2 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma b78417: Store.acc 78417%num s=[::(active s 78342%num)].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20785 ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T U]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20420 ltac:(do 0 right;by left))) Logic.eq_refl.
 have Width:size (Store.acc 78342%num s) = 1 by rewrite U -T (t78342 snap) fit_uint_low size_low.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t78342 snap) in V.
 by rewrite V (CSRPortFaultMath.CSRPortFaultMath.fixed _ _ Width) /active;apply single.
Qed.
Lemma pack78493:Store.acc 78493%num s=[::false;false;(active s 78525%num);(active s 78526%num);false;false;false;false;(active s 78517%num);(active s 78518%num);false;(active s 78516%num);false;(active s 78344%num);false;(active s 78342%num)].
Proof.
 rewrite (n78493 snap) (n78509 snap) (n78511 snap) (n78513 snap) (n78512 snap) (n78510 snap) (n78515 snap) (n78514 snap) (n78508 snap) (n78520 snap) (n78522 snap) (n78521 snap) (n78519 snap) (n78524 snap) (n78523 snap).
 rewrite b78438 b78439 b78436 b78437 b78432 b78433 b78430 b78431 b78424 b78425 b78422 b78423 b78418 b78419 b78416 b78417.
 reflexivity.
Qed.
Lemma pack78492:Store.acc 78492%num s=[::(active s 76029%num);(active s 76028%num);(active s 76027%num);(active s 76026%num);(active s 76025%num);(active s 76023%num);(active s 76022%num);(active s 76020%num);(active s 76019%num);(active s 76018%num);(active s 76017%num);(active s 76016%num);(active s 76015%num);(active s 76014%num);(active s 76013%num);(active s 76012%num)].
Proof.
 rewrite (n78492 snap) (n78495 snap) (n78497 snap) (n78499 snap) (n78498 snap) (n78496 snap) (n78501 snap) (n78500 snap) (n78494 snap) (n78503 snap) (n78505 snap) (n78504 snap) (n78502 snap) (n78507 snap) (n78506 snap).
 rewrite (single _ (l76029 snap)) (single _ (l76028 snap)) (single _ (l76027 snap)) (single _ (l76026 snap)) (single _ (l76025 snap)) (single _ (l76023 snap)) (single _ (l76022 snap)) (single _ (l76020 snap)) (single _ (l76019 snap)) (single _ (l76018 snap)) (single _ (l76017 snap)) (single _ (l76016 snap)) (single _ (l76015 snap)) (single _ (l76014 snap)) (single _ (l76013 snap)) (single _ (l76012 snap)).
 reflexivity.
Qed.
Theorem pack:Store.acc 78466%num s=vector (fields s).
Proof.
 rewrite (CSRPortFaultWiring.CSRPortFaultWiring.n78466 snap) pack78493 pack78492.
 reflexivity.
Qed.
End Snap.
Print Assumptions pack.
End CSRPortVectorBits.
