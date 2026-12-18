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
Module EventPortRegisters.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
(* Two event delay stages and the normal instruction path into the checker. *)
Inductive bank := I0|I1|P0|P1|C0|C1|V0|V1|WB|Commit.
Definition reg b := match b with I0=>76611%num|I1=>76612%num|P0=>76613%num|P1=>76614%num|C0=>76616%num|C1=>76617%num|V0=>76622%num|V1=>76623%num|WB=>7566%num|Commit=>8989%num end.
Definition width b := match b with I0=>64|I1=>64|P0=>64|P1=>64|C0=>4|C1=>4|V0=>1|V1=>1|WB=>64|Commit=>64 end.
Definition clock b := match b with I0=>76043%num|I1=>76043%num|P0=>76043%num|P1=>76043%num|C0=>76043%num|C1=>76043%num|V0=>76043%num|V1=>76043%num|WB=>1298%num|Commit=>8323%num end.
Definition data b := match b with I0=>76035%num|I1=>76611%num|P0=>76615%num|P1=>76613%num|C0=>76618%num|C1=>76616%num|V0=>76624%num|V1=>76622%num|WB=>7565%num|Commit=>8320%num end.
Definition decl b := match b with I0=>21584|I1=>21585|P0=>21582|P1=>21583|C0=>21576|C1=>21577|V0=>21567|V1=>21568|WB=>93488|Commit=>92718 end.
Definition drive b := match b with I0=>22878|I1=>22879|P0=>22876|P1=>22877|C0=>22874|C1=>22875|V0=>22870|V1=>22871|WB=>94555|Commit=>93360 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := match b with V0|V1=>@Emux VarOrder.T (ref 76042%num) (@Econst VarOrder.T (Fuint 1) [::false]) (ref (data b))|_=>ref (data b) end.
Definition banks := [::I0;I1;P0;P1;C0;C1;V0;V1;WB;Commit].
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
Lemma direct b : body b=ref (data b) ->
 Store.acc (reg b) (C.next_registers (view_state v)) = C.fit (Fuint (width b)) (Store.acc (data b) (lane_store v)).
Proof. move=> D. by rewrite next D /ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Theorem transfer {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) b {p j st} (u:edge_view choices p states j st) : body b=ref (data b) ->
 Store.acc (reg b) (lane_store u)=C.fit (Fuint (width b)) (Store.acc (data b) (lane_store v)).
Proof. move=> D. by rewrite (carry u b _ (view_root v)) (direct v b D). Qed.
End EventPortRegisters.
