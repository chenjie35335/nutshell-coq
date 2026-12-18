From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import PCPortQueue.
Module CSRPortPCFetchRead.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 PCPortQueue.PCPortQueue.
Inductive field:=Current | Predicted.
Definition bits_of (_:field):=39.
Definition output z:=match z with Current=>81781%num|Predicted=>81779%num end.
Definition alias_node z:=match z with Current=>83239%num|Predicted=>83238%num end.
Definition route z:=match z with Current=>[::15851;14659]|Predicted=>[::15852;14660] end.
Definition positions z:=match z with Current=>[::14146;14147;14148;14149;14618]|Predicted=>[::14150;14151;14152;14153;14619] end.
Definition regA z:=match z with Current=>83196%num|Predicted=>83193%num end.
Definition regB z:=match z with Current=>83079%num|Predicted=>83076%num end.
Definition regD z:=match z with Current=>82962%num|Predicted=>82959%num end.
Definition regE z:=match z with Current=>82845%num|Predicted=>82842%num end.
Definition base_node z:=match z with Current=>83558%num|Predicted=>83555%num end.
Definition second z:=match z with Current=>83557%num|Predicted=>83554%num end.
Definition third z:=match z with Current=>83556%num|Predicted=>83553%num end.
Definition fourth z:=match z with Current=>83280%num|Predicted=>83279%num end.
Lemma pointer:check_wire S.table S.base 82729%num 2.
Proof. vm_compute;reflexivity. Qed.
Definition lane z f := match f with A=>regA z|B=>regB z|D=>regD z|E=>regE z end.
Definition select_node out f l r := @Snode VarOrder.T out
 (@Emux VarOrder.T (cond f 82729%num) (ref l) (ref r)).
Definition statements z :=
 [:: @Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 82729%num) (ref (regA z)));
  select_node (second z) B (regB z) (base_node z);
  select_node (third z) D (regD z) (second z);
  select_node (fourth z) E (regE z) (third z);
  @Snode VarOrder.T (alias_node z) (ref (fourth z))].
Lemma locations z : CheckerWiring.select (positions z) = statements z.
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma bounds z : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma path z : chain S.table S.base CheckerWiring.regs (bits_of z) (output z) (alias_node z) (route z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma widths z f : check_wire S.table S.base (lane z f) (bits_of z).
Proof. destruct z,f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member z st : List.In st (statements z) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations z). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions z)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds z) M).
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma select_field z d k l r :
 List.In (select_node d k l r) (statements z) ->
 TE.vtyp l te = Fuint (bits_of z) -> TE.vtyp r te = Fuint (bits_of z) ->
 TE.vtyp d te = Fuint (bits_of z) /\
 Store.acc d s = C.fit (Fuint (bits_of z)) (if is_zero (C.value (cond k 82729%num) s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> M X Y. unfold select_node,ref in M. have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr ref] in T,V.
 rewrite X Y in T,V. split; first by rewrite T maxnn.
 rewrite V ?Nat.max_id ?maxnn ?subnn ?zext0. by case:(is_zero _).
Qed.
Lemma joint f : Store.acc 82729%num s = index f -> forall z,
 Store.acc (output z) s = C.fit (Fuint (bits_of z)) (Store.acc (lane z f) s).
Proof.
 move=> Pos z. have X:=pointer.
 have [T [word [Eval Eq]]] := S.nodes snap _ _ (member z
   (@Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 82729%num) (ref (regA z)))) ltac:(by left)).
 have TA : TE.vtyp (regA z) te = Fuint (bits_of z) := wire snap _ _ (widths z A).
 cbn [L.type_of_fexpr ref] in T,Eq. rewrite TA in T,Eq.
 have [U J] := select_field z (second z) B (regB z) (base_node z) ltac:(right;by left) (wire snap _ _ (widths z B)) T.
 have [V K] := select_field z (third z) D (regD z) (second z) ltac:(do 2 right;by left) (wire snap _ _ (widths z D)) U.
 have [W M] := select_field z (fourth z) E (regE z) (third z) ltac:(do 3 right;by left) (wire snap _ _ (widths z E)) V.
 have [_ H] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member z
   (@Snode VarOrder.T (alias_node z) (ref (fourth z))) ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_ref in H. cbn [L.type_of_fexpr ref] in H. rewrite W in H.
 rewrite (path_value snap _ _ _ _ (path z)) H M K J !(equal_slot _ _ f (wire snap _ _ X) Pos).
 destruct f.
 - cbn [F.formal_value F.formal_value_at L.type_of_fexpr ref cond] in Eval.
   rewrite Pos (wire snap _ _ X) in Eval.
   change (Some (Store.acc (regA z) s)=Some word) in Eval.
   rewrite Eq -(Some_inj Eval). cbn [index lane]. by rewrite !fitted_twice.
 all: cbn [index lane]; by rewrite !fitted_twice.
Qed.
End Snapshot.
Print Assumptions joint.
End CSRPortPCFetchRead.
