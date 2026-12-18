From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage.
From NutFixed Require Import RFPortJoint.
From NutFixed Require Import ForwardNodes RegisterEdge CSRRegister X0Certificate X0Assertion
 CSRPortZeroRead CSRPortRS1Bank CSRPortRS1Prior RFPortZeroRead2 RFPortRS2Bank CSRPortLog.
Module RFJointReads.
Module B:=CSRPortRS1Bank.CSRPortRS1Bank.
Module H:=CSRPortRS1Prior.CSRPortRS1Prior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
Lemma carry choices phase previous sample states st :
 (match C.state_at [::] previous with
  | None => True | Some p => Store.acc 11599%num (C.next_registers p) = zeros 64 end) ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 C.state_at [::] states=Some st ->
 Store.acc 11599%num (C.current_values st)=zeros 64.
Proof.
 move=> Prev Eval State.
 have [actual [Root [start [initial [env [Init [Frame [_ Next]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 rewrite State in Root. have Eq := Some_inj Root. subst actual.
 have [AtStart _] := CSRRegister.CSRRegister.initialize_zero choices phase [::]
   lo_module_0_stmts (C.state_at [::] previous)
   _ _ _ start initial _ _ _ _ _ _ X0Certificate.X0Certificate.bound Prev Init.
 exact (Logic.eq_trans (Frame _ X0Certificate.X0Certificate.preserved) AtStart).
Qed.
Lemma zero choices input initial xs states st :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true = Some initial ->
 RFTrace.history choices initial xs states st ->
 Store.acc 11599%num (C.next_registers st)=zeros 64 /\
 (xs<>[::] -> Store.acc 11599%num (C.current_values st)=zeros 64).
Proof.
 move=> Init Hist. induction Hist as [st Root Zero|prefix prev old sample states st Hist IH Eval Root Update].
 - have [actual [State [Next _]]]:=X0History.evaluation choices F.Initial [::] input true initial Logic.I Init.
   rewrite Root in State. have Eq:=Some_inj State. subst actual. split;first exact Next.
   by move=> Bad;exfalso;apply Bad.
 - have Old:C.state_at [::] prev=Some old.
   { by destruct Hist. }
   have [actual [State [Next _]]]:=X0History.evaluation choices (F.Cycle (size prefix)) prev sample false states ltac:(by rewrite Old; exact (proj1 IH)) Eval.
   rewrite Root in State. have Eq:=Some_inj State. subst actual. split;first exact Next.
   move=> _. exact (carry choices (F.Cycle (size prefix)) prev sample states st ltac:(by rewrite Old;exact (proj1 IH)) Eval Root).
Qed.
Definition addr (right:bool):=if right then 50496%num else 26367%num.
Definition data (right:bool):=if right then 50550%num else 30773%num.
Lemma widths {choices phase states st te} (snap:S.snapshot choices phase states st te) right :
 size (Store.acc (addr right) (C.current_values st)) = 5.
Proof.
 destruct right.
 - have H:=RFPortZeroRead2.RFPortZeroRead2.widths snap 50496%num 5 Logic.eq_refl.
   have M:List.In (@Snode VarOrder.T 50496%num (@Eref VarOrder.T 70473%num)) lo_module_0_stmts.
   { apply ForwardNodes.ForwardNodes.find_member. vm_compute. reflexivity. }
   have [Ty [value [_ Eq]]]:=S.nodes snap _ _ M.
   by rewrite /addr Eq -Ty H P.fit_uint_low size_low.
 - have H:=CSRPortZeroRead.CSRPortZeroRead.widths snap 26367%num 5 Logic.eq_refl.
   have M:List.In (@Snode VarOrder.T 26367%num (@Eref VarOrder.T 73775%num)) lo_module_0_stmts.
   { apply ForwardNodes.ForwardNodes.find_member. vm_compute. reflexivity. }
   have [Ty [value [_ Eq]]]:=S.nodes snap _ _ M.
   by rewrite /addr Eq -Ty H P.fit_uint_low size_low.
Qed.
Theorem read accept (Valid:RFJoint.proved accept) choices initial input xs states st stores
 phase te (snap:S.snapshot choices phase states st te) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true = Some initial ->
 RFTrace.history choices initial xs states st ->
 logged choices initial xs states stores ->
 xs<>[::] -> H.earlier accept stores ->
 forall right, Store.acc (data right) (C.current_values st) =
 B.select (H.values stores) (Store.acc (addr right) (C.current_values st)).
Proof.
 move=> Init Hist Log Nonempty Earlier right.
 have Bank:=H.prior _ Valid _ _ _ _ _ _ _ Init Hist Log Earlier.
 have X:=(proj2 (zero _ _ _ _ _ _ Init Hist)) Nonempty.
 have W:=widths snap right. destruct right.
 - exact (RFPortRS2Bank.RFPortRS2Bank.indexed snap _ Bank X W).
 - exact (B.indexed snap _ Bank X W).
Qed.
Print Assumptions read.
End RFJointReads.
