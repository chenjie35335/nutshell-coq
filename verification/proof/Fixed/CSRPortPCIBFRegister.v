From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCIBFTypes CSRPortPCIBFCells CSRPortPCFIFO.
Module CSRPortPCIBFRegister.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCIBFCells.CSRPortPCIBFCells CSRPortPCFIFO.CSRPortPCFIFO.
Lemma reset:chain S.table S.base regs 1 81786%num 2%num [::15848;102309].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base R.eval_module.
Definition registers x y:=
 Store.acc 86762%num y=(if cold x then zeros 2 else C.fit (Fuint 2) (Store.acc 86761%num x)) /\
 Store.acc 86760%num y=(if cold x then zeros 3 else C.fit (Fuint 3) (Store.acc 86759%num x)) /\
 Store.acc 86756%num y=C.fit (Fuint 39) (Store.acc 86755%num x) /\
 Store.acc 86754%num y=C.fit (Fuint 39) (Store.acc 86753%num x).
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma step b:Store.acc (reg b) y=C.fit (Fuint (width b)) (C.value (body b) x (view_types v)).
Proof. by rewrite (carry w b _ (view_root v)) (next v b). Qed.
Theorem observed:Store.acc 2%num x=[::cold x] -> registers x y.
Proof.
 move=> Cold.
 have R0:=path_value (ActualEdgeSnapshot.snap v) _ _ _ _ reset.
 rewrite Cold in R0.
 have Reg:Store.acc 81786%num x=[::cold x] by rewrite R0;case:(cold x).
 have A:=step Phase. have B:=step Offset. have D:=step Saved. have E:=step Destination.
 change (Store.acc 86762%num y=C.fit (Fuint 2) (C.value (@Emux VarOrder.T (@Eref VarOrder.T 81786%num)
 (@Econst VarOrder.T (Fuint 2) [::false;false]) (@Eref VarOrder.T 86761%num)) x (view_types v))) in A.
 change (Store.acc 86760%num y=C.fit (Fuint 3) (C.value (@Emux VarOrder.T (@Eref VarOrder.T 81786%num)
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T 86759%num)) x (view_types v))) in B.
 change (Store.acc 86756%num y=C.fit (Fuint 39) (C.value (@Eref VarOrder.T 86755%num) x (view_types v))) in D.
 change (Store.acc 86754%num y=C.fit (Fuint 39) (C.value (@Eref VarOrder.T 86753%num) x (view_types v))) in E.
 rewrite value_mux !value_ref value_literal in A.
 rewrite value_mux !value_ref value_literal in B.
 rewrite value_ref in D. rewrite value_ref in E.
 have X:=ActualEdgeSnapshot.snap v.
 have TA:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths X 86761%num 2 ltac:(vm_compute;reflexivity).
 have TB:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths X 86759%num 3 ltac:(vm_compute;reflexivity).
 cbn [L.type_of_fexpr] in A,B.
 rewrite TA Reg in A. rewrite TB Reg in B.
 change (Store.acc 86762%num y=C.fit (Fuint 2)
  (if ~~is_zero [::cold x] then [::false;false] else zext 0 (Store.acc 86761%num x))) in A.
 change (Store.acc 86760%num y=C.fit (Fuint 3)
  (if ~~is_zero [::cold x] then [::false;false;false] else zext 0 (Store.acc 86759%num x))) in B.
 rewrite zext0 in A. rewrite zext0 in B.
 unfold registers. rewrite A B D E. by case:(cold x);repeat split.
Qed.
End Pair.
Print Assumptions observed.
End CSRPortPCIBFRegister.
