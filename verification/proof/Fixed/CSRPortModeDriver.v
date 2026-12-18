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
From NutFixed Require Import CSRPortData.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortModeRegisters CSRPortModeTypes
 CSRPortModeNodes CSRPortModeLogic CSRPortCursorBase.
Module CSRPortModeDriver.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeLogic.CSRPortModeLogic CSRPortModeNodes.CSRPortModeNodes
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Nodes.
Context {choices phase states st te} (a:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma current : Store.acc 19164%num s=narrow (Store.acc 11535%num s).
Proof. by rewrite (n19164 a) (path_value a _ _ _ _ wire11536) fitted_twice. Qed.
Lemma preset : Store.acc 12085%num s=three.
Proof. by rewrite (n12085 a) (n13500 a) (n13501 a). Qed.
Lemma delegated : Store.acc 19317%num s=destination (active s 19320%num).
Proof.
 have Lower:Store.acc 19325%num s=[::true].
 { rewrite (n19325 a) (n19453 a) (n19452 a) (n19458 a) (n19457 a).
   by case:(active s 19449%num);case:(active s 19455%num). }
 have Higher:Store.acc 19324%num s=three.
 { rewrite (n19324 a) (n19332 a) (n19331 a) (n19338 a) (n19337 a).
   by case:(active s 19328%num);case:(active s 19334%num). }
 by rewrite (n19317 a) Lower Higher;case:(active s 19320%num).
Qed.
Lemma restored : Store.acc 19316%num s=normal s.
Proof.
 have S0:Store.acc 45357%num s=spp (Store.acc 21061%num s).
 { by rewrite (n45357 a) (n50420 a) (n50421 a) (n50422 a) (n50424 a) !fitted_twice. }
 have M0:Store.acc 45131%num s=mpp (Store.acc 21061%num s).
 { by rewrite (n45131 a) (n45132 a) (n45133 a) (n45339 a) !fitted_twice. }
 rewrite (n19316 a) (n45123 a) (n45122 a) (n45349 a) S0 M0 /normal /ss /ms /spp /mpp /narrow.
 case:(active s 45115%num);case:(active s 45128%num);case:(active s 45344%num);
   case:(active s 45354%num);cbn [negb andb];by rewrite ?fitted_twice.
Qed.
Lemma ref_body : active s 10444%num=false -> Store.acc 12084%num s=reference s.
Proof.
 move=> Clear.
 have Sync:active s 10430%num=false by rewrite /active (CSRPortCursorBase.CSRPortCursorBase.no_sync a).
 rewrite (n12084 a) Sync (path_value a _ _ _ _ wire12591) (n13771 a) (n19154 a) !fitted_twice.
 rewrite (n19165 a) delegated restored /reference Clear.
 case:(active s 11610%num);last reflexivity. rewrite fitted_twice.
 case:(active s 19315%num);first by case:(active s 19320%num).
 by rewrite /normal /mpp /spp /narrow;case:(ms s);[|case:(ss s)];rewrite fitted_twice.
Qed.
Lemma normalized_ref : narrow (reference s)=reference s.
Proof.
 have H:=S.root a. rewrite /reference /normal /spp /mpp /narrow.
 case:(active s 10444%num);first reflexivity.
 case:(active s 11610%num);last exact (fitted_twice _ _).
 case:(active s 19315%num);first by case:(active s 19320%num).
 by case:(ms s);[|case:(ss s)];rewrite fitted_twice.
Qed.
Lemma dut_body : active s 76042%num=false -> Store.acc 76657%num s=dut s.
Proof.
 move=> Clear.
 have S0:Store.acc 78135%num s=spp (Store.acc 76599%num s).
 { by rewrite (n78135 a) (n78227 a) (n78228 a) (n78229 a) (n78231 a) !fitted_twice. }
 have M0:Store.acc 78236%num s=mpp (Store.acc 76599%num s).
 { by rewrite (n78236 a) (n78237 a) (n78238 a) (n78331 a) !fitted_twice. }
 rewrite (n76657 a) (n77905 a) (n77904 a) (n78034 a) (n78134 a) S0 M0 /dut Clear /mpp /spp /narrow.
 case:(active s 77895%num);first by case:(active s 77999%num).
 case:(active s 78033%num);first reflexivity.
 by case:(active s 78131%num);[|case:(active s 78233%num)];rewrite !fitted_twice.
Qed.
End Nodes.
Section Edge.
Context {choices phase prev i states} (v:edge_view choices phase prev i states).
Local Notation x:=(lane_store v).
Lemma dut_next : Store.acc 76658%num (C.next_registers (view_state v)) = dut x.
Proof.
 have a:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have D:=CSRPortModeRegisters.CSRPortModeRegisters.next v CSRPortModeRegisters.CSRPortModeRegisters.Dut.
 change (Store.acc 76658%num (C.next_registers (view_state v)) =
   C.fit (Fuint 2) (C.value (@Emux VarOrder.T (@Eref VarOrder.T 76042%num) (@Econst VarOrder.T (Fuint 2) [::true;true]) (@Eref VarOrder.T 76657%num)) x (view_types v))) in D.
 rewrite value_mux !value_ref value_literal in D. cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite (M.t76657 a) in D.
 change (Store.acc 76658%num (C.next_registers (view_state v)) =
   narrow (if active x 76042%num then three else zext 0 (Store.acc 76657%num x))) in D.
 rewrite D zext0. case R:(active x 76042%num);first by rewrite /dut R.
 rewrite /lane_store (dut_body a R). exact (normalized x).
Qed.
Lemma spec_next : Store.acc 11535%num (C.next_registers (view_state v)) = reference x.
Proof.
 have a:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have D:=CSRPortModeRegisters.CSRPortModeRegisters.next v CSRPortModeRegisters.CSRPortModeRegisters.Spec.
 change (Store.acc 11535%num (C.next_registers (view_state v)) =
   C.fit (Fuint 2) (C.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12085%num) (@Eref VarOrder.T 12084%num)) x (view_types v))) in D.
 rewrite value_mux !value_ref in D. cbn [LoFirrtl.type_of_fexpr] in D.
 rewrite (M.t12085 a) (M.t12084 a) in D.
 change (Store.acc 11535%num (C.next_registers (view_state v)) =
   narrow (if active x 10444%num then zext 0 (Store.acc 12085%num x) else zext 0 (Store.acc 12084%num x))) in D.
 rewrite D !zext0. case R:(active x 10444%num).
 - by rewrite /reference R /lane_store (preset a).
 rewrite /lane_store (ref_body a R). exact (normalized_ref a).
Qed.
End Edge.
Print Assumptions spec_next.
Print Assumptions dut_next.
End CSRPortModeDriver.
