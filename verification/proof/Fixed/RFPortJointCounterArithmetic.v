From NutFixed Require Import RFPortJointCounterEdges DUTAdd64Cone.
From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import CheckerRows CheckerWiring PCPortRegisters CSRTypePath
 CSRPortCursorBase RFPortRun RFPortObservation CSRPortData CSRZero.
From NutFixed Require LatestVisibleWrite.
Module RFJointCounterArithmetic.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointCounterEdges RFJointCounterPins CSRPortData.CSRPortData ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition targets:=[::76656%num;76652%num;40941%num;40940%num;40949%num;40948%num;40957%num;40956%num;40964%num;40963%num;
 40972%num;40971%num;40979%num;21073%num;40827%num;40826%num;40835%num;40834%num;40843%num;40842%num;
 40850%num;40849%num;40858%num;40857%num;40865%num;21070%num].
Definition steps:=[::21496;21497;21506;21507;64119;64113;64107;64102;64096;64090;
 64245;64239;64233;64228;64222;64216].
Definition bodies:=[::lo_module_0_stmt_21496;lo_module_0_stmt_21497;lo_module_0_stmt_21506;lo_module_0_stmt_21507;lo_module_0_stmt_64119;lo_module_0_stmt_64113;lo_module_0_stmt_64107;lo_module_0_stmt_64102;lo_module_0_stmt_64096;lo_module_0_stmt_64090;
 lo_module_0_stmt_64245;lo_module_0_stmt_64239;lo_module_0_stmt_64233;lo_module_0_stmt_64228;lo_module_0_stmt_64222;lo_module_0_stmt_64216].
Lemma extent: all (fun i=>i<size lo_module_0_stmts) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma found:CheckerWiring.select steps=bodies.
Proof. vm_compute. reflexivity. Qed.
Lemma wide:let actual:=CSRTypePath.CSRTypePath.infer S.base ts in
 all (fun i=>TE.vtyp i actual==Fuint 64) targets.
Proof. vm_compute. reflexivity. Qed.
Lemma available:let ids:=CSRTypePath.CSRTypePath.outputs leaves ts in
 all (fun i=>i \in ids) targets.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Lemma in_nodes st:List.In st bodies -> List.In st lo_module_0_stmts.
Proof.
 rewrite -found. apply (selected_nth_member (@Sskip VarOrder.T) _ steps).
 move=> i M. exact (N.all_list_member _ _ _ _ extent M).
Qed.
Lemma value_unary op e x te: C.value (@Eprim_unop VarOrder.T op e) x te=
 LoFirrtl.eunop_op op (LoFirrtl.type_of_fexpr e te) (C.value e x te).
Proof.
 unfold C.value. simpl.
 destruct (expression_without_memory_preserves_register_store e Store.empty x te) as [word Value].
 by rewrite Value.
Qed.
Definition increment a:=nbits.NBitsDef.low 64 (LoFirrtl.addB_ext a [::true]).
Lemma modular a:to_Zpos (increment a)=((to_Zpos a+1) mod 2^64)%Z.
Proof. exact (dut_add64_modular_value a [::true]). Qed.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma widths i:List.In i targets -> TE.vtyp i te=Fuint 64.
Proof.
 move=> M.
 have A:CSRTypePath.CSRTypePath.agrees leaves te S.base.
 { move=> j In. exact (S.frame snap j (elimT eqP (N.all_list_member _ _ _ _ frame In))). }
 have T:forall v e,List.In (@Snode VarOrder.T v e) ts -> TE.vtyp v te=LoFirrtl.type_of_fexpr e te.
 { move=> v e H. exact (proj1 (S.nodes snap _ _ (in_ts _ H))). }
 have Agree:=CSRTypePath.CSRTypePath.infer_sound te ts leaves S.base T ready A.
 rewrite (Agree i (CSRTypePath.CSRTypePath.available _ _ (N.all_list_member _ _ _ _ available M))).
 exact (elimT eqP (N.all_list_member _ _ _ _ wide M)).
Qed.
Lemma t76656:TE.vtyp 76656%num te=Fuint 64.
Proof. exact (widths 76656%num ltac:(left;reflexivity)). Qed.
Lemma t76652:TE.vtyp 76652%num te=Fuint 64.
Proof. exact (widths 76652%num ltac:(do 1 right; left;reflexivity)). Qed.
Lemma t40941:TE.vtyp 40941%num te=Fuint 64.
Proof. exact (widths 40941%num ltac:(do 2 right; left;reflexivity)). Qed.
Lemma t40940:TE.vtyp 40940%num te=Fuint 64.
Proof. exact (widths 40940%num ltac:(do 3 right; left;reflexivity)). Qed.
Lemma t40949:TE.vtyp 40949%num te=Fuint 64.
Proof. exact (widths 40949%num ltac:(do 4 right; left;reflexivity)). Qed.
Lemma t40948:TE.vtyp 40948%num te=Fuint 64.
Proof. exact (widths 40948%num ltac:(do 5 right; left;reflexivity)). Qed.
Lemma t40957:TE.vtyp 40957%num te=Fuint 64.
Proof. exact (widths 40957%num ltac:(do 6 right; left;reflexivity)). Qed.
Lemma t40956:TE.vtyp 40956%num te=Fuint 64.
Proof. exact (widths 40956%num ltac:(do 7 right; left;reflexivity)). Qed.
Lemma t40964:TE.vtyp 40964%num te=Fuint 64.
Proof. exact (widths 40964%num ltac:(do 8 right; left;reflexivity)). Qed.
Lemma t40963:TE.vtyp 40963%num te=Fuint 64.
Proof. exact (widths 40963%num ltac:(do 9 right; left;reflexivity)). Qed.
Lemma t40972:TE.vtyp 40972%num te=Fuint 64.
Proof. exact (widths 40972%num ltac:(do 10 right; left;reflexivity)). Qed.
Lemma t40971:TE.vtyp 40971%num te=Fuint 64.
Proof. exact (widths 40971%num ltac:(do 11 right; left;reflexivity)). Qed.
Lemma t40979:TE.vtyp 40979%num te=Fuint 64.
Proof. exact (widths 40979%num ltac:(do 12 right; left;reflexivity)). Qed.
Lemma t21073:TE.vtyp 21073%num te=Fuint 64.
Proof. exact (widths 21073%num ltac:(do 13 right; left;reflexivity)). Qed.
Lemma t40827:TE.vtyp 40827%num te=Fuint 64.
Proof. exact (widths 40827%num ltac:(do 14 right; left;reflexivity)). Qed.
Lemma t40826:TE.vtyp 40826%num te=Fuint 64.
Proof. exact (widths 40826%num ltac:(do 15 right; left;reflexivity)). Qed.
Lemma t40835:TE.vtyp 40835%num te=Fuint 64.
Proof. exact (widths 40835%num ltac:(do 16 right; left;reflexivity)). Qed.
Lemma t40834:TE.vtyp 40834%num te=Fuint 64.
Proof. exact (widths 40834%num ltac:(do 17 right; left;reflexivity)). Qed.
Lemma t40843:TE.vtyp 40843%num te=Fuint 64.
Proof. exact (widths 40843%num ltac:(do 18 right; left;reflexivity)). Qed.
Lemma t40842:TE.vtyp 40842%num te=Fuint 64.
Proof. exact (widths 40842%num ltac:(do 19 right; left;reflexivity)). Qed.
Lemma t40850:TE.vtyp 40850%num te=Fuint 64.
Proof. exact (widths 40850%num ltac:(do 20 right; left;reflexivity)). Qed.
Lemma t40849:TE.vtyp 40849%num te=Fuint 64.
Proof. exact (widths 40849%num ltac:(do 21 right; left;reflexivity)). Qed.
Lemma t40858:TE.vtyp 40858%num te=Fuint 64.
Proof. exact (widths 40858%num ltac:(do 22 right; left;reflexivity)). Qed.
Lemma t40857:TE.vtyp 40857%num te=Fuint 64.
Proof. exact (widths 40857%num ltac:(do 23 right; left;reflexivity)). Qed.
Lemma t40865:TE.vtyp 40865%num te=Fuint 64.
Proof. exact (widths 40865%num ltac:(do 24 right; left;reflexivity)). Qed.
Lemma t21070:TE.vtyp 21070%num te=Fuint 64.
Proof. exact (widths 21070%num ltac:(do 25 right; left;reflexivity)). Qed.
Lemma m21496:List.In lo_module_0_stmt_21496 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21496 ltac:(left;reflexivity)). Qed.
Lemma m21497:List.In lo_module_0_stmt_21497 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21497 ltac:(do 1 right; left;reflexivity)). Qed.
Lemma m21506:List.In lo_module_0_stmt_21506 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21506 ltac:(do 2 right; left;reflexivity)). Qed.
Lemma m21507:List.In lo_module_0_stmt_21507 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21507 ltac:(do 3 right; left;reflexivity)). Qed.
Lemma m64119:List.In lo_module_0_stmt_64119 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64119 ltac:(do 4 right; left;reflexivity)). Qed.
Lemma m64113:List.In lo_module_0_stmt_64113 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64113 ltac:(do 5 right; left;reflexivity)). Qed.
Lemma m64107:List.In lo_module_0_stmt_64107 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64107 ltac:(do 6 right; left;reflexivity)). Qed.
Lemma m64102:List.In lo_module_0_stmt_64102 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64102 ltac:(do 7 right; left;reflexivity)). Qed.
Lemma m64096:List.In lo_module_0_stmt_64096 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64096 ltac:(do 8 right; left;reflexivity)). Qed.
Lemma m64090:List.In lo_module_0_stmt_64090 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64090 ltac:(do 9 right; left;reflexivity)). Qed.
Lemma m64245:List.In lo_module_0_stmt_64245 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64245 ltac:(do 10 right; left;reflexivity)). Qed.
Lemma m64239:List.In lo_module_0_stmt_64239 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64239 ltac:(do 11 right; left;reflexivity)). Qed.
Lemma m64233:List.In lo_module_0_stmt_64233 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64233 ltac:(do 12 right; left;reflexivity)). Qed.
Lemma m64228:List.In lo_module_0_stmt_64228 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64228 ltac:(do 13 right; left;reflexivity)). Qed.
Lemma m64222:List.In lo_module_0_stmt_64222 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64222 ltac:(do 14 right; left;reflexivity)). Qed.
Lemma m64216:List.In lo_module_0_stmt_64216 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64216 ltac:(do 15 right; left;reflexivity)). Qed.
Lemma add76656: Store.acc 77888%num x=increment (Store.acc 76656%num x).
Proof.
 have [T A]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21496) Logic.eq_refl.
 have [_ D]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21497) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in A. rewrite value_unary value_ref in D.
 cbn [LoFirrtl.type_of_fexpr] in T,A,D.
 rewrite t76656 in T A. rewrite T A in D.
 change (Store.acc 77888%num x=C.fit (Fuint 64)
   (nbits.NBitsDef.low (size (C.fit (Fuint 65) (LoFirrtl.addB_ext (Store.acc 76656%num x) [::true]))-1)
    (C.fit (Fuint 65) (LoFirrtl.addB_ext (Store.acc 76656%num x) [::true])))) in D.
 rewrite D !dut_fit_uint_low size_low.
 rewrite (low_low _ (leqnn 64)).
 exact (low_low _ (leqnSn 64)).
Qed.
Lemma add76652: Store.acc 77880%num x=increment (Store.acc 76652%num x).
Proof.
 have [T A]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21506) Logic.eq_refl.
 have [_ D]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21507) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in A. rewrite value_unary value_ref in D.
 cbn [LoFirrtl.type_of_fexpr] in T,A,D.
 rewrite t76652 in T A. rewrite T A in D.
 change (Store.acc 77880%num x=C.fit (Fuint 64)
   (nbits.NBitsDef.low (size (C.fit (Fuint 65) (LoFirrtl.addB_ext (Store.acc 76652%num x) [::true]))-1)
    (C.fit (Fuint 65) (LoFirrtl.addB_ext (Store.acc 76652%num x) [::true])))) in D.
 rewrite D !dut_fit_uint_low size_low.
 rewrite (low_low _ (leqnn 64)).
 exact (low_low _ (leqnSn 64)).
Qed.
End Edge.
Definition reference x (c:bool):option bits:=
 if c then
  if active x 19553%num then Some (Store.acc 40941%num x) else
  if active x 21887%num then Some (Store.acc 40949%num x) else
  if active x 24051%num then Some (Store.acc 40957%num x) else
  if active x 26247%num then Some (Store.acc 40964%num x) else
  if active x 28418%num then Some (Store.acc 40972%num x) else
  if active x 30588%num then Some (Store.acc 40979%num x) else
  None
 else
  if active x 19553%num then Some (Store.acc 40827%num x) else
  if active x 21887%num then Some (Store.acc 40835%num x) else
  if active x 24051%num then Some (Store.acc 40843%num x) else
  if active x 26247%num then Some (Store.acc 40850%num x) else
  if active x 28418%num then Some (Store.acc 40858%num x) else
  if active x 30588%num then Some (Store.acc 40865%num x) else
  None.
Section Muxes.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma select40939: norm (Store.acc 40939%num x)=
 norm (resolve (reference x true) (Store.acc 11327%num x)).
Proof.
 rewrite /reference.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64119) (t40941 snap) (t40940 snap)).
 case:(active x 19553%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64113) (t40949 snap) (t40948 snap)).
 case:(active x 21887%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64107) (t40957 snap) (t40956 snap)).
 case:(active x 24051%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64102) (t40964 snap) (t40963 snap)).
 case:(active x 26247%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64096) (t40972 snap) (t40971 snap)).
 case:(active x 28418%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64090) (t40979 snap) (t21073 snap)).
 case:(active x 30588%num);first exact (twice _).
 rewrite twice.
 rewrite (path_value snap _ _ _ _ p21073). exact (twice _).
Qed.
Lemma select40825: norm (Store.acc 40825%num x)=
 norm (resolve (reference x false) (Store.acc 11325%num x)).
Proof.
 rewrite /reference.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64245) (t40827 snap) (t40826 snap)).
 case:(active x 19553%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64239) (t40835 snap) (t40834 snap)).
 case:(active x 21887%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64233) (t40843 snap) (t40842 snap)).
 case:(active x 24051%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64228) (t40850 snap) (t40849 snap)).
 case:(active x 26247%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64222) (t40858 snap) (t40857 snap)).
 case:(active x 28418%num);first exact (twice _).
 rewrite twice.
 rewrite (RFJointCounterPins.gate _ _ _ _ (S.nodes snap _ _ m64216) (t40865 snap) (t21070 snap)).
 case:(active x 30588%num);first exact (twice _).
 rewrite twice.
 rewrite (path_value snap _ _ _ _ p21070). exact (twice _).
Qed.
End Muxes.
Definition evolve b x old:=
 if active x (match b with DCycle|DInstret=>76042%num|_=>10444%num end) then zeros 64
 else match b with
 | DCycle=>increment old
 | DInstret=>if active x 77881%num then increment old
    else if active x 79083%num then norm (Store.acc 79082%num x) else old
 | RCycle=>if active x 11610%num then norm (resolve (reference x true) old) else old
 | RInstret=>if active x 11610%num then norm (resolve (reference x false) old) else old
 end.
Fixpoint count b (past:seq Store.t):bits:=
 match past with [::]=>zeros 64 | x::older=>evolve b x (count b older) end.
Fixpoint elapsed (past:seq Store.t):nat:=
 match past with [::]=>0 | x::older=>if active x 76042%num then 0 else (elapsed older).+1 end.
Lemma elapsed_count past:to_Zpos (count DCycle past)=(Z.of_nat (elapsed past) mod 2^64)%Z.
Proof.
 elim:past=>[|x older IH];first reflexivity.
 cbn [elapsed count]. unfold evolve. case:(active x 76042%num);first reflexivity.
 rewrite modular IH Nat2Z.inj_succ -Z.add_1_r.
 apply Z.add_mod_idemp_l. discriminate.
Qed.
Lemma fit_increment a:norm (increment a)=increment a.
Proof. unfold norm. apply dut_fit_at_width. exact (size_low _ _). Qed.
Lemma step {choices phase states state te} (snap:S.snapshot choices phase states state te) b old:
 Store.acc (reg b) (C.current_values state)=old ->
 (match issued b (C.current_values state) with Some d=>norm d|None=>old end)=
 evolve b (C.current_values state) old.
Proof.
 move=> <-. set x:=C.current_values state.
 destruct b;unfold issued,evolve;cbn [reg].
 - case:(active x 76042%num);first reflexivity.
   rewrite (add76656 snap). exact (fit_increment _).
 - case:(active x 76042%num);first reflexivity.
   case:(active x 77881%num);last by case:(active x 79083%num).
   rewrite (add76652 snap). exact (fit_increment _).
 - case:(active x 10444%num);first reflexivity.
   case:(active x 11610%num);last reflexivity. exact (select40939 snap).
 - case:(active x 10444%num);first reflexivity.
   case:(active x 11610%num);last reflexivity. exact (select40825 snap).
Qed.
Theorem counts choices input initial xs final past b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 replay b past=count b past.
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [old [Top Held]]:=history _ _ _ _ _ _ b Init Log.
 have Read:=Logic.eq_trans (carry v b old Top) Held.
 cbn [count]. rewrite -IH.
 exact (step (PCPortRegisters.PCPortRegisters.snap v) b _ Read).
Qed.
End RFJointCounterArithmetic.

Definition counter_arithmetic_audit :=
 (@RFJointCounterArithmetic.modular,
  @RFJointCounterArithmetic.add76656,
  @RFJointCounterArithmetic.add76652,
  @RFJointCounterArithmetic.select40939,
  @RFJointCounterArithmetic.select40825,
  @RFJointCounterArithmetic.step,
  @RFJointCounterArithmetic.counts,
  @RFJointCounterArithmetic.elapsed_count).
Print Assumptions counter_arithmetic_audit.
