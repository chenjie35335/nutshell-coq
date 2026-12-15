From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require NutCoreValidIfEdgeTypes ReferenceImmediateMuxSemantics.
From NutProof Require DUTTValCSRBindings MscratchWriteOwnerSignal.
From NutProof Require Import TypeFlowCertificates DUTAdd64Membership.
From NutProof Require IMCExceptionTrapNext.
Module IMCExceptionTvalFields.
(* The validity table only covers a subset of CSR nodes. Continue
   concrete type propagation through the missing data dependencies. *)
Definition positions:seq nat:=[::19042;19468;19469;19470;19471;19472;19790;19808;20741;20758;20838;19763;19764;19765;19767;19809;19810].
Definition extra:seq (fstmt VarOrder.T):=[::lo_module_0_stmt_19042;lo_module_0_stmt_19468;lo_module_0_stmt_19469;lo_module_0_stmt_19470;lo_module_0_stmt_19471;lo_module_0_stmt_19472;lo_module_0_stmt_19790;lo_module_0_stmt_19808;lo_module_0_stmt_20741;lo_module_0_stmt_20758;lo_module_0_stmt_20838;lo_module_0_stmt_19763;lo_module_0_stmt_19764;lo_module_0_stmt_19765;lo_module_0_stmt_19767;lo_module_0_stmt_19809;lo_module_0_stmt_19810].
Definition fields:seq (VarOrder.T*fgtyp):=[::(43909%num,Fuint 64);(41871%num,Fuint 64);(43617%num,Fuint 64);(43616%num,Fuint 64);(42796%num,Fuint 64);(42687%num,Fuint 64);(42688%num,Fuint 64);(41968%num,Fuint 64);(43130%num,Fuint 1);(43129%num,Fuint 1);(43127%num,Fuint 1);(43125%num,Fuint 1);(43123%num,Fuint 1);(42657%num,Fuint 1)].
Definition nodes:=IMCExceptionTrapBindings.IMCExceptionTrapBindings.nodes ++ extra.
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = extra.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n=>n<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) extra=true.
Proof. vm_compute. reflexivity. Qed.
Definition result := propagate_node_types nodes NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Definition checked := match result with
 | Some table=>all (fun f=>TE.find f.1 table==Some f.2) fields
 | None=>false end.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts extra TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Lemma pending st : List.In st extra -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>n Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - destruct st;try discriminate;reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations : List.Forall (type_node_equation (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) nodes.
Proof.
 unfold nodes. apply List.Forall_app. split;first exact(IMCExceptionTrapBindings.IMCExceptionTrapBindings.equations view).
 apply List.Forall_forall. move=>st In.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 destruct st;try discriminate. exact(proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In))).
Qed.
(* The concatenation has served its purpose in equations. Protect the
   315-node graph from reduction while abstracting the table below. *)
Local Opaque nodes.
Theorem field_type id w : (id,Fuint w) \in fields ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint w.
Proof.
 move=>Member. have Check:=certificate. unfold checked in Check.
 case Run:result=>[table|] in Check;last discriminate.
 unfold result in Run.
 have Agree:=propagated_types_agree nodes (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) equations
   NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table table
   (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view) Run.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint w) Check.
 apply Agree. apply/eqP. apply Found.
 move:Member. clear. elim: fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.
End Actual.
End IMCExceptionTvalFields.

Module IMCExceptionSupervisorTval.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionTrapNext.IMCExceptionTrapNext.
Definition wires:seq VarOrder.T:=[::43909%num;41871%num;43617%num;43616%num;42796%num;42687%num;42688%num;41968%num].
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).

Lemma wire_type id : List.In id wires -> TE.vtyp id (view_types view)=Fuint 64.
Proof.
 move=>Member. apply (IMCExceptionTvalFields.field_type view id 64).
 cbn [wires List.In] in Member. destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|Empty]]]]]]]];try contradiction;subst id;reflexivity.
Qed.

Lemma mux p dst guard a b :
 reference_type_position_statement p=@Snode VarOrder.T dst
   (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position p=true ->
 List.In a wires -> List.In b wires ->
 Store.acc dst s=low 64 (if is_zero (Store.acc guard s) then Store.acc b s else Store.acc a s).
Proof.
 move=>Shape Bound A B.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view p dst _ Shape Bound) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (wire_type _ A) (wire_type _ B) Nat.max_id maxnn subnn !zext0 in Value.
 rewrite Value. case:(is_zero (Store.acc guard s));apply fit_uint_low.
Qed.
Ltac member:=apply DUTTValCSRBindings.DUTTValCSRBindings.pending;
 cbn[DUTTValCSRBindings.DUTTValCSRBindings.statements List.In];tauto.

(* STVAL is preserved in nondelegated machine traps even if an
   address-misalignment bit is set. The page-fault input is separate. *)
Theorem preserve :
 is_zero (Store.acc 41544%num s)=true ->
 is_zero (Store.acc 43804%num s)=true ->
 is_zero (Store.acc 43618%num s)=true ->
 is_zero (Store.acc 42784%num s)=true ->
 Store.acc 41871%num (LoCircuit.LoCircuit.next_registers (view_state view))=low 64 (Store.acc 41871%num s).
Proof.
 move=>Reset NoWrite NoPF Nondeleg.
 have Guard:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left
   view 43910%num 43804%num 43915%num ltac:(member) NoWrite.
 have Soft:=mux (152,16) 43616%num 43910%num 43909%num 41871%num Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;left;reflexivity) ltac:(unfold wires;right;left;reflexivity).
 have Page:=mux (154,96) 42687%num 43618%num 43617%num 43616%num Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 2 right;left;reflexivity) ltac:(unfold wires;do 3 right;left;reflexivity).
 have Trap:=mux (162,22) 42688%num 42784%num 42796%num 42687%num Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 4 right;left;reflexivity) ltac:(unfold wires;do 5 right;left;reflexivity).
 have Select:=mux (162,102) 41968%num 42680%num 42688%num 42687%num Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 6 right;left;reflexivity) ltac:(unfold wires;do 5 right;left;reflexivity).
 have Next:=update_next view 41968%num 41871%num Reset
   (wire_type 41968%num ltac:(unfold wires;do 7 right;left;reflexivity))
   (ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (DUTTValCSRBindings.DUTTValCSRBindings.target DUTTValCSRBindings.DUTTValCSRBindings.STVal false) 64 41545%num
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_prefix DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_suffix DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.driver DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_split DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_split DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.is_reg DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_before DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.decl_after DUTTValCSRBindings.DUTTValCSRBindings.STVal false)
   (DUTTValCSRBindings.DUTTValCSRBindings.drive_after DUTTValCSRBindings.DUTTValCSRBindings.STVal false)).
 rewrite Next Select Trap Nondeleg Page NoPF Soft Guard.
 by case:(is_zero (Store.acc 42680%num s));rewrite !(low_low _ (leqnn 64)).
Qed.
End Actual.
End IMCExceptionSupervisorTval.
