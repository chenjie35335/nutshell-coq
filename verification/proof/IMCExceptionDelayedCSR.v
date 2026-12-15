From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require NutCoreValidIfEdgeTypes ReferenceImmediateMuxSemantics.
From NutProof Require IMCExceptionEventComparison.
Module IMCExceptionDelayedCSR.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Definition wires := [::8491%num;7716%num;8231%num;41638%num;41872%num;8503%num;7728%num;8237%num;41644%num;41882%num;8505%num;7730%num;8238%num;41645%num;41884%num;8507%num;7732%num;8239%num;41646%num;41886%num].
Definition valid := match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table=>all (fun id=>TE.find id table == Some (Fuint 64)) wires
 | None=>false end.
Lemma checked_wires : valid=true.
Proof. vm_compute;reflexivity. Qed.
Definition destinations := [::8491%num;7716%num;8231%num;41638%num;8503%num;7728%num;8237%num;41644%num;8505%num;7730%num;8238%num;41645%num;8507%num;7732%num;8239%num;41646%num].
Lemma outside_regs : all (fun id=> ~~(id \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)) destinations=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).

Lemma wire_type id : List.In id wires -> TE.vtyp id (view_types view)=Fuint 64.
Proof.
 move=>Member.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=checked_wires. unfold valid in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id (Fuint 64) Found).
Qed.

Lemma alias p a b :
 reference_type_position_statement p=@Snode VarOrder.T a (@Eref VarOrder.T b) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position p=true ->
 List.In b wires ->
 Store.acc a s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc b s).
Proof.
 move=>Shape Bound Typed.
 have [_ V]:=node_legacy _ _ _ _ _ _ _
   (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view p a _ Shape Bound) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in V. by rewrite (wire_type b Typed) value_ref in V.
Qed.
Lemma connection p a b :
 reference_type_position_statement p=@Sfcnct VarOrder.T a (@Eref VarOrder.T b) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position p=true ->
 List.In a wires -> List.In a destinations ->
 Store.acc a s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc b s).
Proof.
 move=>Shape Bound Typed Dest.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member p Bound.
 rewrite Shape in Member. apply (lane_reference_connection view a b 64);last exact(wire_type a Typed).
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact Member.
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ outside_regs Dest).
Qed.

Theorem route_8491 :
 Store.acc 8491%num s=low 64 (Store.acc 41872%num s).
Proof.
 rewrite
   (connection (436,125) 8491%num 8490%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;left;reflexivity) ltac:(unfold destinations;left;reflexivity))
   (alias (436,36) 8490%num 7716%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 1 right;left;reflexivity))
   (connection (442,125) 7716%num 7715%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 1 right;left;reflexivity) ltac:(unfold destinations;do 1 right;left;reflexivity))
   (alias (439,70) 7715%num 8231%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 2 right;left;reflexivity))
   (connection (170,119) 8231%num 41638%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 2 right;left;reflexivity) ltac:(unfold destinations;do 2 right;left;reflexivity))
   (connection (167,57) 41638%num 42009%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 3 right;left;reflexivity) ltac:(unfold destinations;do 3 right;left;reflexivity))
   (alias (166,122) 42009%num 41872%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 4 right;left;reflexivity))
   !fit_idempotent fit_uint_low. reflexivity.
Qed.

Theorem route_8503 :
 Store.acc 8503%num s=low 64 (Store.acc 41882%num s).
Proof.
 rewrite
   (connection (436,119) 8503%num 8502%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 5 right;left;reflexivity) ltac:(unfold destinations;do 4 right;left;reflexivity))
   (alias (436,30) 8502%num 7728%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 6 right;left;reflexivity))
   (connection (442,119) 7728%num 7727%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 6 right;left;reflexivity) ltac:(unfold destinations;do 5 right;left;reflexivity))
   (alias (439,64) 7727%num 8237%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 7 right;left;reflexivity))
   (connection (170,113) 8237%num 41644%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 7 right;left;reflexivity) ltac:(unfold destinations;do 6 right;left;reflexivity))
   (connection (167,51) 41644%num 42015%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 8 right;left;reflexivity) ltac:(unfold destinations;do 7 right;left;reflexivity))
   (alias (166,116) 42015%num 41882%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 9 right;left;reflexivity))
   !fit_idempotent fit_uint_low. reflexivity.
Qed.

Theorem route_8505 :
 Store.acc 8505%num s=low 64 (Store.acc 41884%num s).
Proof.
 rewrite
   (connection (436,118) 8505%num 8504%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 10 right;left;reflexivity) ltac:(unfold destinations;do 8 right;left;reflexivity))
   (alias (436,29) 8504%num 7730%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 11 right;left;reflexivity))
   (connection (442,118) 7730%num 7729%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 11 right;left;reflexivity) ltac:(unfold destinations;do 9 right;left;reflexivity))
   (alias (439,63) 7729%num 8238%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 12 right;left;reflexivity))
   (connection (170,112) 8238%num 41645%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 12 right;left;reflexivity) ltac:(unfold destinations;do 10 right;left;reflexivity))
   (connection (167,50) 41645%num 42016%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 13 right;left;reflexivity) ltac:(unfold destinations;do 11 right;left;reflexivity))
   (alias (166,115) 42016%num 41884%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 14 right;left;reflexivity))
   !fit_idempotent fit_uint_low. reflexivity.
Qed.

Theorem route_8507 :
 Store.acc 8507%num s=low 64 (Store.acc 41886%num s).
Proof.
 rewrite
   (connection (436,117) 8507%num 8506%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 15 right;left;reflexivity) ltac:(unfold destinations;do 12 right;left;reflexivity))
   (alias (436,28) 8506%num 7732%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 16 right;left;reflexivity))
   (connection (442,117) 7732%num 7731%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 16 right;left;reflexivity) ltac:(unfold destinations;do 13 right;left;reflexivity))
   (alias (439,62) 7731%num 8239%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 17 right;left;reflexivity))
   (connection (170,111) 8239%num 41646%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 17 right;left;reflexivity) ltac:(unfold destinations;do 14 right;left;reflexivity))
   (connection (167,49) 41646%num 42017%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 18 right;left;reflexivity) ltac:(unfold destinations;do 15 right;left;reflexivity))
   (alias (166,114) 42017%num 41886%num Logic.eq_refl Logic.eq_refl
     ltac:(unfold wires;do 19 right;left;reflexivity))
   !fit_idempotent fit_uint_low. reflexivity.
Qed.

Definition delayed k := match k with
 | STVal=>41872%num | MTVal=>41882%num | MCause=>41884%num | MEPC=>41886%num
 | _=>0%num end.
Definition csr_rows := [::STVal;MTVal;MCause;MEPC].
Theorem from_delayed k : List.In k csr_rows ->
 low 64 (Store.acc (delayed k) s)=Store.acc (reference k) s ->
 original k choices phase states.
Proof.
 move=>Member Equal. apply (original_from_enabled view k). move=>_.
 have Route:Store.acc (dut k) s=low 64 (Store.acc (delayed k) s).
 { destruct k;try exact route_8491;try exact route_8503;try exact route_8505;try exact route_8507;
   cbn [csr_rows List.In] in Member;intuition discriminate. }
 exact(Logic.eq_trans Route Equal).
Qed.
End Actual.
End IMCExceptionDelayedCSR.
