From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion NutCoreSegmentCertificates LoRFRegisterFacts FastLoSegments.
From NutProof Require DUTEventValidBindings X0TypeEnvironment X0ConnectionEquations.
Module IMEventCanonicalORType.





Definition prefix:=take 55654 lo_module_0_stmts.
Definition suffix:=drop 55655 lo_module_0_stmts.
Definition node:fstmt VarOrder.T:=@Snode VarOrder.T 8629%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 8462%num)(@Eref VarOrder.T 8918%num)).
Lemma node_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 55654=node.
Proof. vm_compute;reflexivity. Qed.
Lemma node_bound:55654<size lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma suffix_frame:all(NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside 8629%num)suffix=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp firrtl.LoVerification.LoVerification.complete_types.
Lemma split:lo_module_0_stmts=prefix++node::suffix.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _(@Sskip VarOrder.T)_ _ node_bound)node_nth. reflexivity. Qed.
Lemma node_types_append before after te:firrtl.LoVerification.LoVerification.node_types(before++after)te=firrtl.LoVerification.LoVerification.node_types after(firrtl.LoVerification.LoVerification.node_types before te).
Proof. unfold firrtl.LoVerification.LoVerification.node_types. rewrite List.fold_left_app. reflexivity. Qed.
Lemma node_types_cons sink body after te:firrtl.LoVerification.LoVerification.node_types(@Snode VarOrder.T sink body::after)te=firrtl.LoVerification.LoVerification.node_types after(TE.add sink(LoFirrtl.type_of_fexpr body te)te).
Proof. reflexivity. Qed.
Lemma full_frame id:List.In(id,Fuint 1)NutProof.DUTEventValidBindings.DUTEventValidBindings.fields ->all(NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id)lo_module_0_stmts=true.
Proof. move=>Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTEventValidBindings.DUTEventValidBindings.type_frames Member). Qed.
Lemma prefix_frame id:List.In(id,Fuint 1)NutProof.DUTEventValidBindings.DUTEventValidBindings.fields ->all(NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside id)prefix=true.
Proof.
 move=>Member. have Full:=full_frame id Member.
 rewrite split all_cat in Full. move/andP:Full=>[Before After]. exact Before.
Qed.
Lemma seed_type id:List.In(id,Fuint 1)NutProof.DUTEventValidBindings.DUTEventValidBindings.fields ->TE.vtyp id(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)=Fuint 1.
Proof.
 move=>Member. have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTEventValidBindings.DUTEventValidBindings.initial_types Member.
 move/eqP:Initial=>Initial.
 rewrite type_env_filter nut_segment_declarations_correct. exact Initial.
Qed.
(* The two sources are actual declared UInt1 wires with no Snode writer.
   Their canonical types survive every complete-types pass. *)
Lemma one_pass te:
 TE.vtyp 8462%num te=Fuint 1 ->TE.vtyp 8918%num te=Fuint 1 ->
 TE.vtyp 8629%num(firrtl.LoVerification.LoVerification.node_types lo_module_0_stmts te)=Fuint 1.
Proof.
 move=>DUT Ref.
 rewrite split node_types_append /node node_types_cons(NutProof.X0TypeEnvironment.X0TypeEnvironment.node_types_frame _ _ suffix_frame).
 rewrite(TE.vtyp_add_eq(eqxx 8629%num)). cbn[LoFirrtl.type_of_fexpr].
 rewrite(NutProof.X0TypeEnvironment.X0TypeEnvironment.node_types_frame 8462%num prefix(prefix_frame 8462%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto)))
 (NutProof.X0TypeEnvironment.X0TypeEnvironment.node_types_frame 8918%num prefix(prefix_frame 8918%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto)))DUT Ref.
 reflexivity.
Qed.
Theorem canonical_or:TE.vtyp 8629%num NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 unfold NutProof.X0TypeEnvironment.X0TypeEnvironment.canonical_types. have Positive:=NutProof.X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty.
 destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate Positive.
 rewrite NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_last. apply one_pass.
 - rewrite(NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_frame _ _(full_frame 8462%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))).
   exact(seed_type 8462%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto)).
 - rewrite(NutProof.X0TypeEnvironment.X0TypeEnvironment.complete_types_frame _ _(full_frame 8918%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto))).
   exact(seed_type 8918%num ltac:(cbn[NutProof.DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto)).
Qed.
Print Assumptions canonical_or.
End IMEventCanonicalORType.
