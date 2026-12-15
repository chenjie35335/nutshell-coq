From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel X0ConnectionEquations ActualFlatEdgeView ActualRegisterLane.
Module TLBObservationTypes.
Definition fields : seq (VarOrder.T * nat) := [::(8842%num,7);(8844%num,64);(8846%num,64);(8848%num,1);(8850%num,7);(8852%num,64);(8854%num,64);(8856%num,1);(8860%num,64);(8862%num,64);(8864%num,1)].
Lemma field_types : all (fun entry =>
 TE.vtyp (fst entry) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)
 == Fuint (snd entry)) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_frames : all (fun entry =>
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (fst entry))
 lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env.
Lemma actual_type {choices phase previous inputs states}
 (view : ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 reg width : List.In (reg,width) fields ->
 TE.vtyp reg (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 intro Member.
 apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - have Typ := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_types Member.
   apply/eqP. exact Typ.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_frames Member).
Qed.
End TLBObservationTypes.
