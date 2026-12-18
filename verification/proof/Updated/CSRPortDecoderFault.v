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
Module CSRPortDecoderFault.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition intr (p:bool) := if p then (83799%num) else (83754%num).
Definition page (p:bool) := if p then (83822%num) else (83777%num).
Definition access (p:bool) := if p then (83947%num) else (83891%num).
Definition vec (p:bool) := if p then (85416%num) else (84031%num).
Definition any_bit (p:bool) := if p then (86111%num) else (84726%num).
Definition irq (p:bool) := if p then (85414%num) else (84029%num).
Definition kpre (p:bool) := if p then (86110%num) else (84725%num).
Definition kflag (p:bool) := if p then (86109%num) else (84724%num).
Definition fpre (p:bool) := if p then (86104%num) else (84719%num).
Definition fflag (p:bool) := if p then (86103%num) else (84718%num).
Definition ref i := @Eref VarOrder.T i.
Definition or_node i j k := @Snode VarOrder.T i (@Eprim_binop VarOrder.T Bor (ref j) (ref k)).
Definition statements p :=
 [::@Snode VarOrder.T (vec p) (ref (intr p));
 @Snode VarOrder.T (any_bit p) (@Eprim_unop VarOrder.T Uorr (ref (vec p)));
 @Snode VarOrder.T (irq p) (ref (any_bit p));
 or_node (kpre p) (irq p) (page p); or_node (kflag p) (kpre p) (access p);
 or_node (fpre p) (irq p) (page p); or_node (fflag p) (fpre p) (access p)].
Definition positions (p:bool) := if p then [::10950;10951;10952;10953;10954;10959;10960] else [::12497;12498;12499;12500;12501;12506;12507].
Lemma locations p : CheckerWiring.select (positions p) = statements p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma paths p : check_wire S.table S.base (intr p) 12 &&
 check_wire S.table S.base (page p) 1 && check_wire S.table S.base (access p) 1.
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member p st : List.In st (statements p) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations p). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions p)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds p) M).
Qed.
Definition clear p s := Store.acc (intr p) s = zeros 12 /\
 Store.acc (page p) s = [::false] /\ Store.acc (access p) s = [::false].
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma idle p i j k : List.In (or_node i j k) (statements p) ->
 TE.vtyp j te = Fuint 1 -> TE.vtyp k te = Fuint 1 ->
 Store.acc j s = [::false] -> Store.acc k s = [::false] ->
 TE.vtyp i te = Fuint 1 /\ Store.acc i s = [::false].
Proof.
 move=> M J K A B. unfold or_node,ref in M.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ M)) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn [L.type_of_fexpr] in T,V. rewrite J K in T,V.
 split;first exact T. by rewrite V A B.
Qed.
Lemma normal p : clear p s -> is_zero (Store.acc (kflag p) s) = true /\ is_zero (Store.acc (fflag p) s) = true.
Proof.
 move=> [I [P A]]. have /andP[/andP[X Y] Z]:=paths p.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (vec p) (ref (intr p))) ltac:(by left))) Logic.eq_refl.
 unfold ref in V. rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite (wire snap _ _ X) I in V.
 have [U W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (any_bit p) (@Eprim_unop VarOrder.T Uorr (ref (vec p)))) ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc (any_bit p) s = C.fit (Fuint 1) [::foldr orb false (Store.acc (vec p) s)]) in W.
 rewrite V in W.
 have [R Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (irq p) (ref (any_bit p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 unfold ref in Q. rewrite value_ref in Q. cbn [L.type_of_fexpr ref] in R,Q. rewrite U in R,Q. rewrite W in Q.
 have R1:TE.vtyp (irq p) te = Fuint 1 := R.
 have Q1:Store.acc (irq p) s = [::false] := Q.
 have [T1 E1]:=idle p (kpre p) (irq p) (page p) ltac:(do 3 right;by left) R1 (wire snap _ _ Y) Q1 P.
 have [_ E2]:=idle p (kflag p) (kpre p) (access p) ltac:(do 4 right;by left) T1 (wire snap _ _ Z) E1 A.
 have [T3 E3]:=idle p (fpre p) (irq p) (page p) ltac:(do 5 right;by left) R1 (wire snap _ _ Y) Q1 P.
 have [_ E4]:=idle p (fflag p) (fpre p) (access p) ltac:(do 6 right;by left) T3 (wire snap _ _ Z) E3 A.
 by rewrite E2 E4.
Qed.
End Runtime.
Print Assumptions normal.
End CSRPortDecoderFault.
