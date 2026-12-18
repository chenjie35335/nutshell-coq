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
From NutUpdated Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
Module CSRPortDecoderOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.
Definition kind (p:bool) := if p then (85415%num) else (84030%num).
Definition kctl (p:bool) := if p then (86109%num) else (84724%num).
Definition fctl (p:bool) := if p then (86103%num) else (84718%num).
Definition uctl (p:bool) := if p then (86106%num) else (84721%num).
Definition kbase (p:bool) := if p then (86108%num) else (84723%num).
Definition fbase (p:bool) := if p then (86102%num) else (84717%num).
Definition ubase (p:bool) := if p then (86105%num) else (84720%num).
Definition tmp (p:bool) := if p then (85402%num) else (84017%num).
Definition alt (p:bool) := if p then (85440%num) else (84055%num).
Definition alu (p:bool) := if p then (85441%num) else (84056%num).
Definition ref i := @Eref VarOrder.T i.
Definition zero := @Econst VarOrder.T (Fuint 1) [::false].
Definition statements p :=
 [::@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)));
 @Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)));
 @Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)));
 @Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero);
 @Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))].
Definition positions (p:bool) := if p then [::10955;10958;10961;11614;11631] else [::12502;12505;12508;13161;13178].
Lemma locations p : CheckerWiring.select (positions p) = statements p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member p st : List.In st (statements p) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations p). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions p)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds p) M).
Qed.
Definition ordinary p s := is_zero (Store.acc (kctl p) s) = true /\ is_zero (Store.acc (fctl p) s) = true.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma bases p f : pattern f (Store.acc (word p) s) ->
 Store.acc (kbase p) s = from_nat 4 4 /\ Store.acc (ubase p) s = from_nat 3 3 /\ Store.acc (fbase p) s = from_nat 7 (f3 f).
Proof.
 move=> H. have K:=selected snap p Kind f H. have U:=selected snap p FU f H. have F:=selected snap p Function f H.
 destruct p; exact (conj K (conj U F)).
Qed.
Lemma overrides p f : pattern f (Store.acc (word p) s) ->
 decoded FunctionalUnit p s = from_nat 3 3 /\
 (ordinary p s -> Store.acc (kind p) s = from_nat 4 4 /\ decoded Op p s = from_nat 7 (f3 f)).
Proof.
 move=> H. have [K [U F]] := bases p f H.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = from_nat 3 3.
 { rewrite E1 U. by case:(is_zero (Store.acc (uctl p) s)). }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.
 split; first by rewrite (unit_value snap) Unit.
 move=> [OrdK OrdF]. split; first by rewrite E0 OrdK K.
 rewrite (function_value snap) E4 E3 E2 OrdF F.
 by destruct f.
Qed.
End Runtime.
Print Assumptions overrides.
End CSRPortDecoderOverride.
