From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRTypePath CSRPortTrapEdges EventPortVector.
Module CSRPortCauseInput.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortTrapWriteCertificate EventPortVector.EventPortVector.
Module P:=CSRTypePath.CSRTypePath.
Definition boundary:seq VarOrder.T := [::77856%num;77853%num].
Lemma available : all (fun i=>i \in P.outputs leaves type_slice) boundary.
Proof. vm_compute;reflexivity. Qed.
Lemma checked : let e:=P.infer initial type_slice in TE.vtyp 77856%num e=Fuint 1 /\ TE.vtyp 77853%num e=Fuint 4.
Proof. vm_compute;split;reflexivity. Qed.
Definition loc:= [::20836;20837].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc =
 [::lo_module_0_stmt_20836;lo_module_0_stmt_20837].
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Lemma outside : all (fun i=>S.lookup i S.table == None) leaves.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env type_slice leaves S.table TE.vtyp.
Lemma member st : List.In st [::lo_module_0_stmt_20836;lo_module_0_stmt_20837] ->
 List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Lemma type_member st : List.In st type_slice -> List.In st lo_module_0_stmts.
Proof.
 move=> Inside.
 have H:List.In st statements.
 { unfold statements. apply List.in_or_app. left. exact Inside. }
 rewrite -actual_positions in H.
 apply (selected_nth_member (@Sskip VarOrder.T) _ CSRPortTrapWriteCertificate.positions);last exact H.
 move=> i M. exact (N.all_list_member _ _ _ _ actual_bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma widths : TE.vtyp 77856%num te=Fuint 1 /\ TE.vtyp 77853%num te=Fuint 4.
Proof.
 have Nodes v e (H:List.In (@Snode VarOrder.T v e) type_slice) := proj1 (S.nodes snap v e (type_member _ H)).
 have Agree:P.agrees leaves te initial.
 { move=> i M. apply (S.frame snap). have A:=outside.
   exact (eqP (N.all_list_member _ _ _ _ A M)). }
 have Ag:=P.infer_sound te type_slice leaves initial Nodes type_ready Agree.
 have Width i : List.In i boundary -> TE.vtyp i te=TE.vtyp i (P.infer initial type_slice).
 { move=> M. exact (Ag i (P.available _ _ (N.all_list_member _ _ _ _ available M))). }
 rewrite (Width 77856%num ltac:(by left)) (Width 77853%num ltac:(right;by left)).
 exact checked.
Qed.
Theorem actual m : Store.acc 78466%num s=vector m -> Store.acc 77856%num s=[::false] ->
 Store.acc 78463%num s=zeros 64 /\ Store.acc 78462%num s=from_nat 4 (cause m).
Proof.
 move=> Bits Quiet.
 have [Ty Priority]:=priority snap m Bits.
 have [T1 T4]:=widths.
 have [_ Left]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20836 ltac:(by left))) Logic.eq_refl.
 have [_ Right]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20837 ltac:(right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in Left. cbn [L.type_of_fexpr] in Left.
 rewrite T1 Quiet in Left.
 rewrite value_mux !value_ref in Right. cbn [L.type_of_fexpr] in Right.
 rewrite T4 Ty Quiet Priority in Right.
 split;first exact Left.
 rewrite Right. change (C.fit (Fuint 4) (from_nat 4 (cause m)) = from_nat 4 (cause m)).
 apply fit_at_width. exact (size_from_nat _ _).
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortCauseInput.
