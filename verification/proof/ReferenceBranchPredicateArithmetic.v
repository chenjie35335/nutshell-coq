From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMSequentialPCTypes ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCSequentialControl ReferencePCInstructionLength RFWriteCone SLLWArithmeticFacts.
From NutProof Require ReferenceRFIndexedRead ReferenceComparisonArithmetic ReferenceImmediateMuxSemantics.

From NutProof Require DUTBranchTakenArithmetic ReferenceBranchActualComparison.

Module ReferenceBranchPredicateArithmetic.
Module R:=ReferenceBranchActualComparison.ReferenceBranchActualComparison.
Module D:=DUTBranchTakenArithmetic.DUTBranchTakenArithmetic.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Lemma ge_not_lt a b:(a>=?b)%Z=~~(a<?b)%Z.
Proof. rewrite Z.geb_leb. apply Bool.eq_true_iff_eq. rewrite Z.leb_le Bool.negb_true_iff Z.ltb_ge. reflexivity. Qed.
Lemma compare_0 left right:R.compare 0 left right=[::D.predicate 0(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(low 64 left)(low 64 right))=[::D.predicate 0(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 reflexivity.
Qed.
Lemma compare_1 left right:R.compare 1 left right=[::D.predicate 1(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_bcmp Bneq(low 64 left)(low 64 right))=[::D.predicate 1(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 reflexivity.
Qed.
Lemma compare_2 left right:R.compare 2 left right=[::D.predicate 2(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_sbcmp Blt(sext 0(low 64 left))(sext 0(low 64 right)))=[::D.predicate 2(low 64 left)(low 64 right)]).
 rewrite !sext0.
 cbn[LoFirrtl.binop_sbcmp].
 rewrite !size_low maxnn subnn !sext0.
 change([::sltB(low 64 left)(low 64 right)]=[::(to_Z(low 64 left)<?to_Z(low 64 right))%Z]).
 rewrite(@to_Z_sltB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low)). reflexivity.
Qed.
Lemma compare_3 left right:R.compare 3 left right=[::D.predicate 3(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_sbcmp Bgeq(sext 0(low 64 left))(sext 0(low 64 right)))=[::D.predicate 3(low 64 left)(low 64 right)]).
 rewrite !sext0.
 cbn[LoFirrtl.binop_sbcmp].
 rewrite !size_low maxnn subnn !sext0.
 change([::sgeB(low 64 left)(low 64 right)]=[::~~(to_Z(low 64 left)<?to_Z(low 64 right))%Z]).
 rewrite(@to_Z_sgeB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low))ge_not_lt. reflexivity.
Qed.
Lemma compare_4 left right:R.compare 4 left right=[::D.predicate 4(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_bcmp Blt(low 64 left)(low 64 right))=[::D.predicate 4(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 change([::ltB(low 64 left)(low 64 right)]=[::(to_Zpos(low 64 left)<?to_Zpos(low 64 right))%Z]).
 by rewrite to_Zpos_ltB_eqn.
Qed.
Lemma compare_5 left right:R.compare 5 left right=[::D.predicate 5(low 64 left)(low 64 right)].
Proof.
 change(C.fit(Fuint 1)(LoFirrtl.binop_bcmp Bgeq(low 64 left)(low 64 right))=[::D.predicate 5(low 64 left)(low 64 right)]).
 cbn[LoFirrtl.binop_bcmp].
 rewrite !size_low maxnn subnn !zext0.
 change([::geB(low 64 left)(low 64 right)]=[::~~(to_Zpos(low 64 left)<?to_Zpos(low 64 right))%Z]).
 rewrite(@to_Zpos_geB_eqn (low 64 left)(low 64 right) ltac:(by rewrite !size_low))ge_not_lt. reflexivity.
Qed.
Theorem compare_math n left right:n<6 ->R.compare n left right=[::D.predicate n(low 64 left)(low 64 right)].
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound.
 - exact(compare_0 left right).
 - exact(compare_1 left right).
 - exact(compare_2 left right).
 - exact(compare_3 left right).
 - exact(compare_4 left right).
 - exact(compare_5 left right).
Qed.
Theorem actual_taken {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)n:
 n<6 ->Store.acc(R.taken_node n)(A.lane_store view)=[::D.predicate n(low 64(Store.acc 20102%num(A.lane_store view)))(low 64(Store.acc 22466%num(A.lane_store view)))].
Proof. move=>Bound. by rewrite(R.actual_taken view n Bound)(compare_math n _ _ Bound). Qed.
Print Assumptions actual_taken.
End ReferenceBranchPredicateArithmetic.
