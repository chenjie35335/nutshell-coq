From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution MemoryDataRequest PCPortTypes PCPortRegisters.
Module PCPortReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module T:=PCPortTypes.PCPortTypes.
Module G:=PCPortRegisters.PCPortRegisters.
Module Req:=MemoryDataRequest.MemoryDataRequest.
Definition boot := zeros 31 ++ [::true] ++ zeros 32.
Definition inc s := if is_zero (Store.acc 19533%num s) then [::false;true;false] else [::false;false;true].
Definition sequential pc s := C.fit (Fuint 64) (LoFirrtl.addB_ext (C.fit (Fuint 64) pc) (inc s)).
Definition retire pc s :=
 if is_zero (Store.acc 11610%num s) then C.fit (Fuint 64) pc else
 if is_zero (Store.acc 19315%num s) then
   if is_zero (Store.acc 19530%num s) then C.fit (Fuint 64) (Store.acc 19528%num s)
   else sequential pc s
 else C.fit (Fuint 64) (Store.acc 19314%num s).
Definition step pc s :=
 if is_zero (Store.acc 10444%num s) then
   if is_zero (Store.acc 10430%num s) then retire pc s else C.fit (Fuint 64) (Store.acc 10428%num s)
 else boot.
Definition ref v := @Eref VarOrder.T v.
Definition mux c l r := @Emux VarOrder.T (ref c) (ref l) (ref r).
Definition positions := [::89394;89125;85704;85583;32493;85536;85331;85330;85329;85328].
Definition all_nodes := [::lo_module_0_stmt_89394;lo_module_0_stmt_89125;lo_module_0_stmt_85704;
 lo_module_0_stmt_85583;lo_module_0_stmt_32493;lo_module_0_stmt_85536;lo_module_0_stmt_85331;
 lo_module_0_stmt_85330;lo_module_0_stmt_85329;lo_module_0_stmt_85328].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma output_chain : chain S.table S.base regs 64 12625%num 13804%num [::88527].
Proof. vm_compute. reflexivity. Qed.
Lemma arch_chain : chain S.table S.base regs 64 11602%num 11601%num [::91027].
Proof. vm_compute. reflexivity. Qed.
Lemma wires : all (fun k=> check_wire S.table S.base k 64) [::10428%num;12625%num;11602%num].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma choose d c l r : List.In (@Snode VarOrder.T d (mux c l r)) all_nodes ->
 TE.vtyp l te = Fuint 64 -> TE.vtyp r te = Fuint 64 ->
 TE.vtyp d te = Fuint 64 /\ Store.acc d s =
 C.fit (Fuint 64) (if is_zero (Store.acc c s) then Store.acc r s else Store.acc l s).
Proof.
 move=> H A B. unfold mux,ref in H.
 have [T1 V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T l) (@Eref VarOrder.T r) s te A B) !value_ref in V.
 cbn [L.type_of_fexpr] in T1,V. rewrite A B in T1,V. by split.
Qed.
Lemma stride : TE.vtyp 19532%num te = Fuint 3 /\ Store.acc 19532%num s = inc s.
Proof.
 have [T1 V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_85328 ltac:(do 9 right;by left))) Logic.eq_refl.
 split; first exact T1.
 rewrite value_mux value_ref !value_literal in V. rewrite V /inc. by case: (is_zero _).
Qed.
Lemma addition :
 TE.vtyp 19529%num te = Fuint 64 /\ Store.acc 19529%num s =
 C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (inc s)).
Proof.
 have Base := T.typed snap 19147%num ltac:(do 4 right;by left).
 have [Offset O] := stride.
 have [Ta A] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_85329 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [T W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_85330 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base Offset O in A. rewrite Base Offset in Ta.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 split; first exact T.
 rewrite W A. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma source :
 TE.vtyp 12151%num te = Fuint 64 /\ Store.acc 12151%num s = boot /\
 TE.vtyp 12150%num te = Fuint 64 /\ Store.acc 12150%num s =
 (if is_zero (Store.acc 10430%num s) then retire (Store.acc 11601%num s) s else C.fit (Fuint 64) (Store.acc 10428%num s)).
Proof.
 have [Ti Vi] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_89394 ltac:(by left))) Logic.eq_refl.
 split;first exact Ti. split;first exact Vi.
 have /andP[A /andP[B /andP[D _]]] := wires.
 have [Td Vd] := choose 12150%num 10430%num 10428%num 12625%num ltac:(right;by left)
  (wire snap _ _ A) (wire snap _ _ B).
 split; first exact Td.
 have [Tx X] := addition.
 have [Tu U] := choose 19313%num 19530%num 19529%num 19528%num ltac:(do 6 right;by left)
  Tx (T.typed snap _ ltac:(do 3 right;by left)).
 have [Ty Y] := choose 19223%num 19315%num 19314%num 19313%num ltac:(do 5 right;by left)
  (T.typed snap _ ltac:(do 2 right;by left)) Tu.
 have [Tz Z] := choose 19143%num 11610%num 19223%num 19147%num ltac:(do 3 right;by left)
  Ty (T.typed snap _ ltac:(do 4 right;by left)).
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_85704 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [_ W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
  (member lo_module_0_stmt_32493 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. rewrite value_ref in W. cbn [L.type_of_fexpr] in V,W.
 rewrite Vd (path_value snap _ _ _ _ output_chain) V Tz Z Y U X W (wire snap _ _ D)
  (path_value snap _ _ _ _ arch_chain) /retire /sequential.
 by case: (is_zero (Store.acc 10430%num s)); last done;
    case: (is_zero (Store.acc 11610%num s)); [rewrite !fit_idempotent |
    case: (is_zero (Store.acc 19315%num s));case: (is_zero (Store.acc 19530%num s)); rewrite !fit_idempotent].
Qed.
End Runtime.
Lemma fit_retire pc s : C.fit (Fuint 64) (retire pc s)=retire pc s.
Proof.
 unfold retire,sequential.
 case: (is_zero _); first exact (fit_idempotent _ _).
 case: (is_zero _); last exact (fit_idempotent _ _).
 by case: (is_zero _); rewrite fit_idempotent.
Qed.
Lemma next {choices phase previous inputs states} (v:edge_view choices phase previous inputs states):
 Store.acc 11601%num (C.next_registers (view_state v)) = step (Store.acc 11601%num (lane_store v)) (lane_store v).
Proof.
 have [I [Init [D Data]]] := source (G.snap v).
 rewrite (G.next v G.Arch I D). cbn [G.width G.data G.rst G.initial lane_store].
 rewrite Init Data /step /lane_store.
 case: (is_zero (Store.acc 10444%num _)); last by [].
 case: (is_zero (Store.acc 10430%num _)); [exact (fit_retire _ _)|exact (fit_idempotent _ _)].
Qed.
End PCPortReference.
