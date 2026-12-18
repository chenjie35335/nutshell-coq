From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderFault CSRPortDecoderOverride CSRPortEventPacket CSRPortEventQueueRead.
Module CSRPortCommandFlag.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortDecoderFault.CSRPortDecoderFault.
Definition positions:=[::11672;11673;11674;11675].
Definition ss:=[::lo_module_0_stmt_11672;lo_module_0_stmt_11673;lo_module_0_stmt_11674;lo_module_0_stmt_11675].
Lemma enable :check_wire S.table S.base 83859%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma found st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma quiet p:clear p s ->
 TE.vtyp (irq p) te=Fuint 1 /\ Store.acc (irq p) s=[::false].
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
 exact (conj R1 Q1).
Qed.
Import CSRPortDecoderOverride.CSRPortDecoderOverride CSRPortDecoderTable.CSRPortDecoderTable.
Lemma kind_type p:TE.vtyp (kind p) te=Fuint 4.
Proof.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr ref zero] in T0. rewrite TK in T0. exact T0.
Qed.
Import CSRPortEventPacket.CSRPortEventPacket CSRPortEventQueueRead.CSRPortEventQueueRead.
Theorem flag (b:bool):clear true s -> Store.acc 83859%num s=[::true] ->
 Store.acc 85433%num s=(if b then zeros 4 else from_nat 4 4) ->
 value Flag25 (Some (s,true))=b.
Proof.
 move=> Clear Live K.
 have [I V]:=quiet true Clear.
 change (TE.vtyp 85432%num te=Fuint 1) in I.
 change (Store.acc 85432%num s=[::false]) in V.
 have T:TE.vtyp 85433%num te=Fuint 4:=kind_type true.
 have [T0 E0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (found lo_module_0_stmt_11672 ltac:(by left))) Logic.eq_refl.
 have [T1 E1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (found lo_module_0_stmt_11673 ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (found lo_module_0_stmt_11674 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (found lo_module_0_stmt_11675 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E0. rewrite value_binary value_ref value_literal in E1.
 rewrite value_binary !value_ref in E2. rewrite value_binary !value_ref in E3.
 cbn [L.type_of_fexpr] in T0,T1,T2,E0,E1,E2,E3.
 rewrite T K in E0. rewrite I V in E1.
 rewrite T0 T1 in T2. rewrite T0 T1 E0 E1 in E2.
 rewrite T2 (wire snap _ _ enable) E2 Live in E3.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc 85392%num s))=b).
 rewrite E3. destruct b;reflexivity.
Qed.
End Runtime.
Print Assumptions flag.
End CSRPortCommandFlag.
