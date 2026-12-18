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
From NutFixed Require Import PCPortQueue RFPortJointWBQueueRead.
Module RFPortJointWBQueueBanks.
Import PCPortQueue.PCPortQueue RFPortJointWBQueueRead.RFPortJointWBQueueRead.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
Definition bank := (field * slot)%type.
Definition reg (b:bank) := lane b.1 b.2.
Definition width (b:bank) := bits_of b.1.
Definition clock (_:bank) := 60%num.
Definition rst (_:bank) := 2%num.
Definition initial (b:bank) := match b with | (WriteEnable,A)=>838%num | (WriteEnable,B)=>673%num | (WriteEnable,D)=>508%num | (WriteEnable,E)=>343%num | (WriteDest,A)=>835%num | (WriteDest,B)=>670%num | (WriteDest,D)=>505%num | (WriteDest,E)=>340%num end.
Definition data (b:bank) := match b with | (WriteEnable,A)=>837%num | (WriteEnable,B)=>672%num | (WriteEnable,D)=>507%num | (WriteEnable,E)=>342%num | (WriteDest,A)=>834%num | (WriteDest,B)=>669%num | (WriteDest,D)=>504%num | (WriteDest,E)=>339%num end.
Definition decl (b:bank) := match b with | (WriteEnable,A)=>99646 | (WriteEnable,B)=>99701 | (WriteEnable,D)=>99756 | (WriteEnable,E)=>99811 | (WriteDest,A)=>99647 | (WriteDest,B)=>99702 | (WriteDest,D)=>99757 | (WriteDest,E)=>99812 end.
Definition drive (b:bank) := match b with | (WriteEnable,A)=>102541 | (WriteEnable,B)=>102596 | (WriteEnable,D)=>102651 | (WriteEnable,E)=>102706 | (WriteDest,A)=>102542 | (WriteDest,B)=>102597 | (WriteDest,D)=>102652 | (WriteDest,E)=>102707 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := @Emux VarOrder.T (ref (rst b)) (ref (initial b)) (ref (data b)).
Definition banks := [::(WriteEnable,A);(WriteEnable,B);(WriteEnable,D);(WriteEnable,E);(WriteDest,A);(WriteDest,B);(WriteDest,D);(WriteDest,E)].
Lemma listed b : List.In b banks.
Proof. destruct b as [z f]; destruct z,f; repeat (first [by left|right]). Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (G.reg_outside (reg b)) (take (decl b) ss) &&
 (all (G.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 TE.vtyp (initial b) (view_types v) = Fuint (width b) ->
 TE.vtyp (data b) (view_types v) = Fuint (width b) ->
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (if is_zero (Store.acc (rst b) (lane_store v))
 then Store.acc (data b) (lane_store v) else Store.acc (initial b) (lane_store v)).
Proof.
 move=> I D.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Logic.eq_refl) in Ev.
 rewrite Eq -(Some_inj Ev). unfold body,ref.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite I D ?Nat.max_id ?maxnn ?subnn ?zext0. by case: (is_zero _).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
End RFPortJointWBQueueBanks.
