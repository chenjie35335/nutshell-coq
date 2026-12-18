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
From NutFixed Require Import PCPortQueue CSRPortQueueRead.
Module CSRPortQueueBanks.
Import PCPortQueue.PCPortQueue CSRPortQueueRead.CSRPortQueueRead.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
Definition bank := (field * slot)%type.
Definition reg (b:bank) := lane b.1 b.2.
Definition width (b:bank) := bits_of b.1.
Definition clock (_:bank) := 60%num.
Definition rst (_:bank) := 2%num.
Definition initial (b:bank) := match b with | (Instruction,A)=>973%num | (Instruction,B)=>808%num | (Instruction,D)=>643%num | (Instruction,E)=>478%num | (Op,A)=>847%num | (Op,B)=>682%num | (Op,D)=>517%num | (Op,E)=>352%num | (FunctionalUnit,A)=>850%num | (FunctionalUnit,B)=>685%num | (FunctionalUnit,D)=>520%num | (FunctionalUnit,E)=>355%num | (Immediate,A)=>811%num | (Immediate,B)=>646%num | (Immediate,D)=>481%num | (Immediate,E)=>316%num | (SrcKind,A)=>853%num | (SrcKind,B)=>688%num | (SrcKind,D)=>523%num | (SrcKind,E)=>358%num | (RfSrc,A)=>841%num | (RfSrc,B)=>676%num | (RfSrc,D)=>511%num | (RfSrc,E)=>346%num end.
Definition data (b:bank) := match b with | (Instruction,A)=>972%num | (Instruction,B)=>807%num | (Instruction,D)=>642%num | (Instruction,E)=>477%num | (Op,A)=>846%num | (Op,B)=>681%num | (Op,D)=>516%num | (Op,E)=>351%num | (FunctionalUnit,A)=>849%num | (FunctionalUnit,B)=>684%num | (FunctionalUnit,D)=>519%num | (FunctionalUnit,E)=>354%num | (Immediate,A)=>810%num | (Immediate,B)=>645%num | (Immediate,D)=>480%num | (Immediate,E)=>315%num | (SrcKind,A)=>852%num | (SrcKind,B)=>687%num | (SrcKind,D)=>522%num | (SrcKind,E)=>357%num | (RfSrc,A)=>840%num | (RfSrc,B)=>675%num | (RfSrc,D)=>510%num | (RfSrc,E)=>345%num end.
Definition decl (b:bank) := match b with | (Instruction,A)=>99601 | (Instruction,B)=>99656 | (Instruction,D)=>99711 | (Instruction,E)=>99766 | (Op,A)=>99643 | (Op,B)=>99698 | (Op,D)=>99753 | (Op,E)=>99808 | (FunctionalUnit,A)=>99642 | (FunctionalUnit,B)=>99697 | (FunctionalUnit,D)=>99752 | (FunctionalUnit,E)=>99807 | (Immediate,A)=>99655 | (Immediate,B)=>99710 | (Immediate,D)=>99765 | (Immediate,E)=>99820 | (SrcKind,A)=>99641 | (SrcKind,B)=>99696 | (SrcKind,D)=>99751 | (SrcKind,E)=>99806 | (RfSrc,A)=>99645 | (RfSrc,B)=>99700 | (RfSrc,D)=>99755 | (RfSrc,E)=>99810 end.
Definition drive (b:bank) := match b with | (Instruction,A)=>102496 | (Instruction,B)=>102551 | (Instruction,D)=>102606 | (Instruction,E)=>102661 | (Op,A)=>102538 | (Op,B)=>102593 | (Op,D)=>102648 | (Op,E)=>102703 | (FunctionalUnit,A)=>102537 | (FunctionalUnit,B)=>102592 | (FunctionalUnit,D)=>102647 | (FunctionalUnit,E)=>102702 | (Immediate,A)=>102550 | (Immediate,B)=>102605 | (Immediate,D)=>102660 | (Immediate,E)=>102715 | (SrcKind,A)=>102536 | (SrcKind,B)=>102591 | (SrcKind,D)=>102646 | (SrcKind,E)=>102701 | (RfSrc,A)=>102540 | (RfSrc,B)=>102595 | (RfSrc,D)=>102650 | (RfSrc,E)=>102705 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := @Emux VarOrder.T (ref (rst b)) (ref (initial b)) (ref (data b)).
Definition banks := [::(Instruction,A);(Instruction,B);(Instruction,D);(Instruction,E);(Op,A);(Op,B);(Op,D);(Op,E);(FunctionalUnit,A);(FunctionalUnit,B);(FunctionalUnit,D);(FunctionalUnit,E);(Immediate,A);(Immediate,B);(Immediate,D);(Immediate,E);(SrcKind,A);(SrcKind,B);(SrcKind,D);(SrcKind,E);(RfSrc,A);(RfSrc,B);(RfSrc,D);(RfSrc,E)].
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
End CSRPortQueueBanks.
