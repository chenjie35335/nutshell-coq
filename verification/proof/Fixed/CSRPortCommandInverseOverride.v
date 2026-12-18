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
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderFault CSRPortDecoderOverride.
From NutFixed Require Import CSRPortCommandInverse CSRPortCommandInverseTable.
Module CSRPortCommandInverseOverride.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.

Import CSRPortDecoderFault.CSRPortDecoderFault.
Definition upre (p:bool) := if p then 86125%num else 84740%num.
Definition uflag (p:bool) := if p then 86124%num else 84739%num.
Definition extra p := [::or_node (upre p) (irq p) (page p);or_node (uflag p) (upre p) (access p)].
Definition ids (p:bool) := if p then [::10956;10957] else [::12503;12504].
Lemma locations p : CheckerWiring.select (ids p) = extra p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p : all (fun i=>i<size lo_module_0_stmts) (ids p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma extra_member p st : List.In st (extra p) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations p). apply (selected_nth_member (@Sskip VarOrder.T) _ (ids p)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds p) M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma twins p : Store.acc (uflag p) s = Store.acc (fflag p) s.
Proof.
 have [T1 E1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (extra_member p
  (or_node (upre p) (irq p) (page p)) ltac:(by left))) Logic.eq_refl.
 have [T2 E2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
  (or_node (fpre p) (irq p) (page p)) ltac:(do 5 right;by left))) Logic.eq_refl.
 have [T3 E3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (extra_member p
  (or_node (uflag p) (upre p) (access p)) ltac:(right;by left))) Logic.eq_refl.
 have [T4 E4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
  (or_node (fflag p) (fpre p) (access p)) ltac:(do 6 right;by left))) Logic.eq_refl.
 have VA:=Logic.eq_trans E1 (Logic.eq_sym E2).
 have TA:=Logic.eq_trans T1 (Logic.eq_sym T2).
 unfold ref in E3,E4.
 rewrite value_binary !value_ref in E3.
 rewrite value_binary !value_ref in E4.
 cbn [L.type_of_fexpr] in E3,E4. rewrite TA VA in E3.
 exact (Logic.eq_trans E3 (Logic.eq_sym E4)).
Qed.
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Theorem classified p :
 C.fit (Fuint 3) (decoded FunctionalUnit p s) = from_nat 3 3 ->
 C.fit (Fuint 7) (decoded Op p s) = zeros 7 -> clear p s ->
 CSRPortCommandInverse.CSRPortCommandInverse.decoded (Store.acc (word p) s) \/ Store.acc (kind p) s=zeros 4.
Proof.
 move=> OpUnit Silent Clear.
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
 { rewrite (unit_value snap) in OpUnit.
   change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit p) s)) = from_nat 3 3) in OpUnit.
   rewrite E1 !fitted_twice in OpUnit. exact (Logic.eq_trans E1 OpUnit). }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.

 have Normal:is_zero (Store.acc (fctl p) s)=true:=proj2 (CSRPortDecoderFault.CSRPortDecoderFault.normal snap p Clear).
 have Sync:is_zero (Store.acc (uctl p) s) = true.
 { change (is_zero (Store.acc (uflag p) s) = true). rewrite twins. exact Normal. }
 have Base:low 3 (Store.acc (ubase p) s) = from_nat 3 3.
 { rewrite E1 Sync zext0 fit_uint_low in Unit. exact Unit. }
 have Z:low 7 (Store.acc (fbase p) s) = zeros 7.
 { rewrite (function_value snap) E4 E3 E2 Normal in Silent.
   change (C.fit (Fuint 7) (C.fit (Fuint 7) (C.fit (Fuint 7) (zext 0 (C.fit (Fuint 7) (zext 0 (Store.acc (fbase p) s))))))=zeros 7) in Silent.
   by rewrite !zext0 !fitted_twice fit_uint_low in Silent. }
 have [Good|Empty]:=CSRPortCommandInverseTable.CSRPortCommandInverseTable.invert snap p Base Z.
 - by left.
 - right. rewrite E0 Empty. by case:(~~is_zero (Store.acc (kctl p) s)).
Qed.
End Runtime.
Print Assumptions classified.
End CSRPortCommandInverseOverride.
