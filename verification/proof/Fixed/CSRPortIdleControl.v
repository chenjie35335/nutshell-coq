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
From NutFixed Require Import CSRPortFaultWiring CSRPortFaultMath CSRPortIdleWiring.
Module CSRPortIdleControl.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortIdleWiring.CSRPortIdleWiring
 CSRPortFaultWiring.CSRPortFaultWiring.
Lemma load:chain S.table S.base regs 1 78342%num 4300%num [::20420;23589;94115;102456;99298;98513].
Proof. vm_compute;reflexivity. Qed.
Lemma store:chain S.table S.base regs 1 78344%num 4302%num [::20418;23588;94114;102455;99297;98512].
Proof. vm_compute;reflexivity. Qed.
Definition vacant s :=
 Store.acc 4300%num s=[::false] /\ Store.acc 4302%num s=[::false] /\
 (active s 80126%num=false -> active s 76022%num=false /\ active s 76025%num=false).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma units : active s 75994%num=false ->
 active s 76041%num=false /\ active s 76071%num=false.
Proof.
 rewrite (n75994 snap) (n75993 snap) (n76497 snap) (n76041 snap) (n76040 snap)
   (n76486 snap) (n76511 snap) (n76510 snap) (n76071 snap) (n76070 snap)
   (n76490 snap) (n76517 snap) (n76516 snap).
 by case:(active s 8409%num);case:(active s 8351%num);case:(active s 76512%num);case:(active s 76518%num).
Qed.
Lemma lsu : active s 76071%num=false -> active s 80126%num=true ->
 active s 76022%num=false /\ active s 76025%num=false.
Proof.
 move=> D A.
 have Off:active s 80174%num=false by rewrite (n80174 snap) (n80173 snap) A (n80244 snap) D.
 by rewrite (n76022 snap) (n76025 snap) (n80462 snap) (n80463 snap) (n80506 snap) (n80512 snap) (n80515 snap) Off.
Qed.
Theorem clear : active s 75994%num=false -> vacant s ->
 active s 78833%num=false /\ active s 78813%num=false.
Proof.
 move=> Valid [L [W Rest]].
 have [CSR LSU]:=units Valid.
 have Both:active s 76022%num=false /\ active s 76025%num=false.
 { case A:(active s 80126%num);first exact (lsu LSU A). exact (Rest A). }
 have Off:run_binop Band 1 1 (Store.acc 76015%num s) [::false]=[::false].
 { have F:=l76015 snap. move:F. generalize (Store.acc 76015%num s). by move=> [|[|][|u us]]. }
 rewrite /active (n78833 snap) (n78868 snap) (n78345 snap) (n78869 snap)
   (n78813 snap) (n78340 snap) (n78338 snap) (b76041 snap) CSR Off
   (b76022 snap) (b76025 snap) (proj1 Both) (proj2 Both)
   (path_value snap _ _ _ _ load) (path_value snap _ _ _ _ store) L W.
 split;reflexivity.
Qed.
End Run.
Print Assumptions units.
Print Assumptions clear.
End CSRPortIdleControl.
