From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel X0ConnectionEquations ActualFlatEdgeView ActualRegisterLane.
Module ProtocolTypes.
Definition fields : seq (VarOrder.T * nat) := [::(4227%num,1);(4274%num,64);(4276%num,64);(4277%num,32);(4279%num,64);(4281%num,1);(5929%num,1);(5976%num,64);(5978%num,64);(5979%num,32);(5981%num,64);(5983%num,1);(4298%num,3);(6000%num,3);(3605%num,64);(5747%num,64);(3649%num,32);(5789%num,32);(3644%num,1);(5784%num,1);(3607%num,1);(5749%num,1)].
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
End ProtocolTypes.
