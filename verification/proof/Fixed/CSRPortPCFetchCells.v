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
Module CSRPortPCFetchCells.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
Inductive bank := Put | Take | Full | PC0 | PC1 | PC2 | PC3 | PN0 | PN1 | PN2 | PN3.
Definition clock (_:bank):=81615%num.
Definition decl b:=match b with
 | Put=>13768
 | Take=>13769
 | Full=>13770
 | PC0=>13613
 | PC1=>13652
 | PC2=>13691
 | PC3=>13730
 | PN0=>13614
 | PN1=>13653
 | PN2=>13692
 | PN3=>13731
 end.
Definition drive b:=match b with
 | Put=>14854
 | Take=>14855
 | Full=>14856
 | PC0=>14699
 | PC1=>14738
 | PC2=>14777
 | PC3=>14816
 | PN0=>14700
 | PN1=>14739
 | PN2=>14778
 | PN3=>14817
 end.
Definition reg b:=match b with
 | Put=>82731%num
 | Take=>82729%num
 | Full=>82727%num
 | PC0=>83196%num
 | PC1=>83079%num
 | PC2=>82962%num
 | PC3=>82845%num
 | PN0=>83193%num
 | PN1=>83076%num
 | PN2=>82959%num
 | PN3=>82842%num
 end.
Definition width b:=match b with
 | Put=>2
 | Take=>2
 | Full=>1
 | PC0=>39
 | PC1=>39
 | PC2=>39
 | PC3=>39
 | PN0=>39
 | PN1=>39
 | PN2=>39
 | PN3=>39
 end.
Definition body b:=match b with
 | Put=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (82730%num)))
 | Take=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]) (@Eref VarOrder.T (82728%num)))
 | Full=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (82726%num)))
 | PC0=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83195%num)) (@Eref VarOrder.T (83194%num)))
 | PC1=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83078%num)) (@Eref VarOrder.T (83077%num)))
 | PC2=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82961%num)) (@Eref VarOrder.T (82960%num)))
 | PC3=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82844%num)) (@Eref VarOrder.T (82843%num)))
 | PN0=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83192%num)) (@Eref VarOrder.T (83191%num)))
 | PN1=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (83075%num)) (@Eref VarOrder.T (83074%num)))
 | PN2=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82958%num)) (@Eref VarOrder.T (82957%num)))
 | PN3=>(@Emux VarOrder.T (@Eref VarOrder.T (81614%num)) (@Eref VarOrder.T (82841%num)) (@Eref VarOrder.T (82840%num)))
 end.
Definition banks:=[::Put;Take;Full;PC0;PC1;PC2;PC3;PN0;PN1;PN2;PN3].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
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
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Lemma initial choices sample states b :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\ Store.acc (reg b) (C.next_registers st)=zeros (width b).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [st [Root [_ Cold]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] 0%num
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared b) Q Frame Init.
 exists st. split;first exact Root. by destruct b.
Qed.
Print Assumptions initial.
Print Assumptions carry.
End CSRPortPCFetchCells.
