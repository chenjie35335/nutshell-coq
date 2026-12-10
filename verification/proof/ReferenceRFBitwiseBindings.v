From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ReferenceRFSharedTypeCertificates.
Module ReferenceRFBitwiseBindings.
Inductive family := F0 | F1 | F2 | F3 | F4 | F5 | F6 | F7 | F8.
Inductive operation := XorOp | OrOp | AndOp.
Definition op (f:family) : operation := match f with  F0=>XorOp| F1=>OrOp| F2=>AndOp| F3=>XorOp| F4=>OrOp| F5=>AndOp| F6=>XorOp| F7=>OrOp| F8=>AndOp end.
Definition primitive o := match o with XorOp=>Bxor|OrOp=>Bor|AndOp=>Band end.
Definition calculate o := match o with XorOp=>xorB|OrOp=>orB|AndOp=>andB end.
Definition out (f:family) : VarOrder.T := match f with  F0=>(33514%num)| F1=>(33591%num)| F2=>(33668%num)| F3=>(34345%num)| F4=>(34419%num)| F5=>(34493%num)| F6=>(25315%num)| F7=>(25460%num)| F8=>(25603%num) end.
Definition leaf (f:family) : VarOrder.T := match f with  F0=>(33515%num)| F1=>(33592%num)| F2=>(33669%num)| F3=>(34346%num)| F4=>(34420%num)| F5=>(34494%num)| F6=>(25317%num)| F7=>(25462%num)| F8=>(25605%num) end.
Definition left_alias (f:family) : VarOrder.T := match f with  F0=>(33517%num)| F1=>(33594%num)| F2=>(33671%num)| F3=>(34347%num)| F4=>(34421%num)| F5=>(34495%num)| F6=>(25319%num)| F7=>(25464%num)| F8=>(25607%num) end.
Definition right_alias (f:family) : VarOrder.T := match f with  F0=>(33516%num)| F1=>(33593%num)| F2=>(33670%num)| F3=>(23896%num)| F4=>(23896%num)| F5=>(23896%num)| F6=>(25318%num)| F7=>(25463%num)| F8=>(25606%num) end.
Definition left (f:family) : VarOrder.T := match f with  F0=>(20102%num)| F1=>(20102%num)| F2=>(20102%num)| F3=>(20102%num)| F4=>(20102%num)| F5=>(20102%num)| F6=>(25321%num)| F7=>(25466%num)| F8=>(25609%num) end.
Definition right (f:family) : VarOrder.T := match f with  F0=>(22466%num)| F1=>(22466%num)| F2=>(22466%num)| F3=>(23896%num)| F4=>(23896%num)| F5=>(23896%num)| F6=>(25320%num)| F7=>(25465%num)| F8=>(25608%num) end.
Definition output_statement f := @Snode VarOrder.T (out f) (@Eref VarOrder.T (leaf f)).
Definition binary_statement f := @Snode VarOrder.T (leaf f) (@Eprim_binop VarOrder.T (primitive(op f)) (@Eref VarOrder.T (left_alias f)) (@Eref VarOrder.T (right_alias f))).
Definition left_statement f := @Snode VarOrder.T (left_alias f) (@Eref VarOrder.T (left f)).
Definition right_statement f := @Snode VarOrder.T (right_alias f) (@Eref VarOrder.T (right f)).
Definition aliased_right f := match f with F3|F4|F5=>false|_=>true end.
Definition statements f := [::output_statement f;binary_statement f;left_statement f] ++ if aliased_right f then [::right_statement f] else [::].
Definition positions (f:family) : seq(nat*nat) := match f with  F0=>[::(247,10);(247,9);(247,7);(247,8)]| F1=>[::(246,64);(246,63);(246,61);(246,62)]| F2=>[::(245,118);(245,117);(245,115);(245,116)]| F3=>[::(240,104);(240,103);(240,102)]| F4=>[::(240,33);(240,32);(240,31)]| F5=>[::(239,90);(239,89);(239,88)]| F6=>[::(318,120);(318,119);(318,117);(318,118)]| F7=>[::(317,107);(317,106);(317,104);(317,105)]| F8=>[::(316,94);(316,93);(316,91);(316,92)] end.
Lemma actual_statements f : map reference_type_position_statement (positions f)=statements f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma positions_valid f : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (positions f)=true.
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition targets f := [::out f;leaf f;left_alias f;right_alias f;left f;right f].
Lemma types64 f : check_type_targets (targets f) (Fuint 64) (propagate_node_types ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.nodes (frontier_type_table ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier))=true.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 intro Member. rewrite <-actual_statements in Member.
 apply List.in_map_iff in Member as [position [Same InPositions]]. subst st.
 apply ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member.
 exact (TFN.all_list_member _ _ _ _ (positions_valid f) InPositions).
Qed.
Print Assumptions actual_member.
Print Assumptions types64.
End ReferenceRFBitwiseBindings.
