From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates FastLoSegments NutCoreSegmentCertificates.
From NutProof Require IBF101ProtocolBindings MemoryWidthInitialInactiveSnapshot NutCoreValidIfEdgeTypes NutCoreValidIfTypeTable NutCoreValidIfTypeBindings X0ConnectionEquations.
Module IBF101ProtocolInitialTypes.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.nodes.
Lemma field_type {choices inputs states}(view:NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.initial_view choices inputs states)id typ:
 List.In(id,typ)IBF101ProtocolBindings.IBF101ProtocolBindings.fields ->TE.vtyp id(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=typ.
Proof.
 apply IBF101ProtocolBindings.IBF101ProtocolBindings.fields_sound.
 - apply List.Forall_forall. move=>[key value]In.
   have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ IBF101ProtocolBindings.IBF101ProtocolBindings.initial_frontier In.
   move/eqP:Initial=>Initial.
   have Full:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ IBF101ProtocolBindings.IBF101ProtocolBindings.frame_frontier In.
   have Outside:=DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.node_frame_pending key lo_module_0_stmts Full.
   have Frame:TE.find key(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=TE.find key(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
   { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame;[exact(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.settle view)|exact Outside]. }
   unfold TE.vtyp. rewrite Frame type_env_filter nut_segment_declarations_correct. exact Initial.
 - apply List.Forall_forall. move=>st In.
   have Tag:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node IBF101ProtocolBindings.IBF101ProtocolBindings.type_nodes=true by reflexivity.
   have One:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tag In.
   destruct st;try discriminate One.
   exact(proj1(NutProof.MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view s f(IBF101ProtocolBindings.IBF101ProtocolBindings.type_pending _ In))).
Qed.
End IBF101ProtocolInitialTypes.
Print Assumptions IBF101ProtocolInitialTypes.field_type.
