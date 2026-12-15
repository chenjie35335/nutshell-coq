From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates DUTAdd64Membership OriginalX0Assertion.
From NutProof Require ParameterizedRFTransitionCone ActualRegisterLane NutCoreValidIfEdgeTypes
 MscratchWriteOwnerSignal MscratchWriteOwnerZero.
From NutProof Require DUTMemoryRequestAddress DUTMemoryRequestRouting.
Module IMCExceptionFaultAddressWire.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_19812;lo_module_0_stmt_22040;lo_module_0_stmt_21738;lo_module_0_stmt_18091;lo_module_0_stmt_17775;lo_module_0_stmt_17538].
Definition positions : seq nat := [::19812;22040;21738;18091;17775;17538].
Definition fields : seq (VarOrder.T*fgtyp) := [::(41453%num,Fuint 64);(41723%num,Fuint 64);(44967%num,Fuint 64);(44957%num,Fuint 64)].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all (fun f=>TE.find f.1 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table==Some f.2) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>i Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Ltac member := apply pending;cbn[statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation env := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Lemma field_type id w : (id,Fuint w) \in fields -> TE.vtyp id env=Fuint w.
Proof.
 move=>Member. apply(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view).
 apply/eqP. apply(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint w) initial_types).
 move:Member. clear. elim:fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.

Lemma node_word dst src :
 List.In (@Snode VarOrder.T dst (@Eref VarOrder.T src)) statements ->
 (src,Fuint 64) \in fields ->
 Store.acc dst wires=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc src wires).
Proof.
 move=>In Field.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In)) Logic.eq_refl.
 rewrite value_ref in Value.
 change(Store.acc dst wires=LoCircuit.LoCircuit.fit (TE.vtyp src env)(Store.acc src wires))in Value.
 by rewrite (field_type _ _ Field) in Value.
Qed.

Theorem full : Store.acc 43615%num wires=low 64 (Store.acc 44957%num wires).
Proof.
 rewrite(node_word 43615%num 41453%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl).
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41453%num 41452%num 64 ltac:(member) (field_type 41453%num 64 Logic.eq_refl)).
 rewrite(node_word 41452%num 41723%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl).
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41723%num 44967%num 64 ltac:(member) (field_type 41723%num 64 Logic.eq_refl)).
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44967%num 44957%num 64 ltac:(member) (field_type 44967%num 64 Logic.eq_refl)).
 by rewrite !fit_idempotent fit_uint_low.
Qed.

(* This equality is a combinational identity. The request-valid line may
   be low on the very edge on which the misalignment trap is recorded. *)
Theorem address_bus :
 low 39 (Store.acc 43615%num wires)=Store.acc 103%num wires.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num
     (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T 44957%num)) ltac:(member)) Logic.eq_refl.
 change(Store.acc 45254%num wires=LoCircuit.LoCircuit.fit (Fuint 39)(extract 38 0 (Store.acc 44957%num wires)))in V.
 rewrite full (low_low _ (Logic.eq_refl true:39<=64))
   (DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view) V
   DUTMemoryRequestAddress.DUTMemoryRequestAddress.extract_low39.
 by rewrite !fit_idempotent fit_uint_low.
Qed.

Theorem idle :
 Store.acc 44938%num wires=zeros 3 ->
 low 39 (Store.acc 43615%num wires)=low 39
   (LoFirrtl.addB_ext (low 64(Store.acc 7574%num wires))(low 64(Store.acc 7570%num wires))).
Proof.
 move=>Idle. by rewrite address_bus (DUTMemoryRequestAddress.DUTMemoryRequestAddress.idle_request_address view Idle)
    !fit_uint_low.
Qed.
End Actual.
Print Assumptions full.
Print Assumptions address_bus.
Print Assumptions idle.
End IMCExceptionFaultAddressWire.
