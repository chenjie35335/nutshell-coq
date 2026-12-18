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
Module CSRPortPCBrIdxRegisters.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
(* Four dispatch entries and the architectural PC are all inactive-self
   registers. Their actual reset muxes live in the drivers. *)
Inductive bank := Q0 | Q1 | Q2 | Q3 | Arch.
Definition reg b := match b with Q0=>872%num | Q1=>707%num | Q2=>542%num | Q3=>377%num | Arch=>11601%num end.
Definition width b := match b with Arch=>64|_=>4 end.
Definition clock b := match b with Arch=>10445%num|_=>60%num end.
Definition rst b := match b with Arch=>10444%num|_=>2%num end.
Definition initial b := match b with Q0=>871%num | Q1=>706%num | Q2=>541%num | Q3=>376%num | Arch=>12151%num end.
Definition data b := match b with Q0=>870%num | Q1=>705%num | Q2=>540%num | Q3=>375%num | Arch=>12150%num end.
Definition decl b := match b with Q0=>99635 | Q1=>99690 | Q2=>99745 | Q3=>99800 | Arch=>88856 end.
Definition drive b := match b with Q0=>102530 | Q1=>102585 | Q2=>102640 | Q3=>102695 | Arch=>90747 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := @Emux VarOrder.T (ref (rst b)) (ref (initial b)) (ref (data b)).
Definition banks := [::Q0;Q1;Q2;Q3;Arch].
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
Lemma snap : S.snapshot choices phase states (view_state v) (view_types v).
Proof.
 constructor;first exact (view_root v).
 - move=> x Absent. apply S.find_type.
   have Frame:=S.no_node x Absent. unfold nut_pending in Frame.
   unfold S.base. exact (S.X.x0_settle_type_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (view_settle v) Frame).
 - move=> x e H. exact (view_nodes v _ _ (snode_is_pending _ _ _ H)).
 - exact (view_connections v).
Qed.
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
End CSRPortPCBrIdxRegisters.
