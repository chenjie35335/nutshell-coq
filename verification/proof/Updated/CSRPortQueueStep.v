From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import PCPortQueue.
From NutUpdated Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
From NutUpdated Require Import CSRPortQueuePush.
Module CSRPortQueueStep.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueueBanks.CSRPortQueueBanks.
Import CSRPortQueuePush.CSRPortQueuePush.
Definition constant f := match f with A=>1740%num|B=>1685%num|D=>1630%num|E=>1575%num end.
Definition positions f := match f with A=>[::101707;101927]|B=>[::101762;101982]|D=>[::101817;102037]|E=>[::101872;102092] end.
Definition statements f := [:: @Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 64) (zeros 64));
 @Snode VarOrder.T (initial (Instruction,f)) (ref (constant f))].
Lemma locations f : CheckerWiring.select (positions f) = statements f.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma reset {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 Store.acc (initial (Instruction,f)) (C.current_values state) = zeros 64.
Proof.
 have [T U] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 64) (zeros 64))) ltac:(by left))) Logic.eq_refl.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (initial (Instruction,f)) (@Eref VarOrder.T (constant f))) ltac:(right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite V T U value_literal. reflexivity.
Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma transition b :
 Store.acc (reg b) y = C.fit (Fuint (width b))
   (if is_zero (Store.acc 2%num x) then result b x (view_types v) else Store.acc (initial b) x).
Proof.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have Ini := typed Snap b (initial b) ltac:(by left).
 have Next := typed Snap b (data b) ltac:(right;by left).
 rewrite (carry u b _ (view_root v)) (next v b Ini Next).
 unfold lane_store. rewrite (advance Snap b). reflexivity.
Qed.
Lemma cleared f : is_zero (Store.acc 2%num x) = false -> retained (Instruction,f) y = zeros 64.
Proof.
 move=> Rst. rewrite /retained /fitted transition Rst /lane_store (reset (PCPortRegisters.PCPortRegisters.snap v)).
 reflexivity.
Qed.
Lemma step f : is_zero (Store.acc 2%num x) = true -> forall z,
 retained (z,f) y = match select_source f x (view_types v) with
 | Some p => decoded z p x | None => retained (z,f) x end.
Proof.
 move=> Rst z. unfold retained,fitted. rewrite transition Rst.
 unfold result,decoded,retained,fitted,width. cbn [fst snd].
 case:(select_source f x (view_types v)) => [p|]; by rewrite !fitted_twice.
Qed.
End Edges.
Print Assumptions cleared.
Print Assumptions step.
End CSRPortQueueStep.
