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
Module TLBAddressCold.
Import ActualFlatEdgeView ActualRegisterLane.
Export SharedCircuitAliases.ExportNodes.
Inductive bank:=State|Q0|Q1|Q2.
Definition reg b:=match b with State=>4298%num|Q0=>10855%num|Q1=>10784%num|Q2=>10713%num end.
Definition decl b:=match b with State=>97478|Q0=>91480|Q1=>91564|Q2=>91648 end.
Definition width b:=match b with State=>3|_=>1 end.
Definition clock b:=match b with State=>3624%num|Q0=>10143%num|Q1=>10134%num|Q2=>10125%num end.
Definition banks:=[::State;Q0;Q1;Q2].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss pending n b :=
 (decl b < n) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending).
Lemma checked : all (valid lo_module_0_stmts nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma initial choices sample states b :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\ Store.acc (reg b) (C.current_values st)=zeros (width b).
Proof.
 move=> Init.
 have /andP[_ /andP[Q Frame]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [st [Root [Cold _]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] 0%num
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared b) Q Frame Init.
 exists st. split;first exact Root. by destruct b.
Qed.
Print Assumptions initial.

End TLBAddressCold.
