From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone LoRFRegisterFacts X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes MemoryAssertion.
Module EventPortGuard.
Import CheckerRows.CheckerRows.
(* IMEventCanonicalORType specialized to the updated event-valid wires. *)
Definition prefix:=take 92051 lo_module_0_stmts.
Definition suffix:=drop 92052 lo_module_0_stmts.
Definition node:=lo_module_0_stmt_92051.
Lemma node_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 92051=node.
Proof. vm_compute;reflexivity. Qed.
Lemma node_bound:92051<size lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma suffix_frame:all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside 9948%num)suffix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wires : check_wire S.table S.base 9669%num 1 && check_wire S.table S.base 10460%num 1.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp LoVerification.LoVerification.complete_types.
Lemma split:lo_module_0_stmts=prefix++node::suffix.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _ node_bound)node_nth. reflexivity. Qed.
Lemma node_types_append before after te:LoVerification.LoVerification.node_types(before++after)te=LoVerification.LoVerification.node_types after(LoVerification.LoVerification.node_types before te).
Proof. unfold LoVerification.LoVerification.node_types. rewrite List.fold_left_app. reflexivity. Qed.
Lemma node_types_cons sink body after te:LoVerification.LoVerification.node_types(@Snode VarOrder.T sink body::after)te=LoVerification.LoVerification.node_types after(TE.add sink(LoFirrtl.type_of_fexpr body te)te).
Proof. reflexivity. Qed.
Lemma before_or id n : check_wire S.table S.base id 1 ->
 TE.vtyp id (S.V.node_types prefix (S.V.complete_types n lo_module_0_stmts S.base))=Fuint 1.
Proof.
 move/andP=>[/eqP Absent /eqP Ty]. unfold S.table in Absent.
 have [Frame _] := S.scan_absent id lo_module_0_stmts (S.M.empty bool) Absent.
 have Prefix : all (S.X.type_node_outside id) prefix.
 { rewrite split all_cat in Frame. exact (proj1 (andP Frame)). }
 by rewrite (MemoryAssertion.MemoryAssertion.node_types_frame _ _ Prefix)
  (MemoryAssertion.MemoryAssertion.complete_types_frame _ _ Frame).
Qed.
Lemma canonical_or : TE.vtyp 9948%num S.canonical=Fuint 1.
Proof.
 unfold S.canonical. have Positive:=S.nonempty.
 destruct (size lo_module_0_stmts) as [|n];first discriminate.
 have /andP[A B]:=wires. rewrite S.complete_last.
 rewrite {1}split node_types_append node_types_cons
   (MemoryAssertion.MemoryAssertion.node_types_frame _ _ suffix_frame)
   (TE.vtyp_add_eq (eqxx 9948%num)).
 cbn [L.type_of_fexpr]. by rewrite (before_or _ n A) (before_or _ n B).
Qed.
Lemma member : List.In node lo_module_0_stmts.
Proof. rewrite split. apply List.in_or_app. right. by left. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma off : Store.acc 76623%num s=[::false] -> Store.acc 13846%num s=[::false] ->
 Store.acc 9948%num s=[::false].
Proof.
 move=> D R. have M : List.In route_event_valid routes by do 4 right;left.
 have [Left Right] := routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked M).
 change (Store.acc 9669%num s=C.fit (Fuint 1) (Store.acc 76623%num s)) in Left.
 change (Store.acc 10460%num s=C.fit (Fuint 1) (Store.acc 13846%num s)) in Right.
 have /andP[A B]:=wires.
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ member) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V.
 cbn [L.type_of_fexpr] in V. by rewrite V Left Right D R (wire snap _ _ A) (wire snap _ _ B).
Qed.
End Runtime.
Lemma disabled choices phase state r guard : enable r=MemoryAssertion.MemoryAssertion.enable 9948%num guard ->
 Store.acc 9948%num (C.current_values state)=[::false] -> enabled r choices phase state -> False.
Proof.
 move=> Shape Zero [_ Value].
 change (F.formal_value choices phase [::] (F.PropertyEnable (number r)) (enable r) (C.current_values state) S.canonical=Some [::true]) in Value.
 rewrite Shape (F.invalid_free_value (MemoryAssertion.MemoryAssertion.enable 9948%num guard) choices phase [::] (F.PropertyEnable (number r))
   (C.current_values state) S.canonical Logic.eq_refl) in Value.
 exact (MemoryAssertion.MemoryAssertion.inactive _ _ _ guard canonical_or Zero (Some_inj Value)).
Qed.
End EventPortGuard.
