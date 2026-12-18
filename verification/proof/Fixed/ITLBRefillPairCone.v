From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ValueFlowBitTargets.
Module ITLBRefillPairCone.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::95755;95772;95779;95797;95830;95844;95860;95898;95750;95759;95774;95781;95799;95832;95846;95862;95875].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95755;lo_module_0_stmt_95772;lo_module_0_stmt_95779;lo_module_0_stmt_95797;lo_module_0_stmt_95830;lo_module_0_stmt_95844;lo_module_0_stmt_95860;lo_module_0_stmt_95898;lo_module_0_stmt_95750;lo_module_0_stmt_95759;lo_module_0_stmt_95774;lo_module_0_stmt_95781;lo_module_0_stmt_95799;lo_module_0_stmt_95832;lo_module_0_stmt_95846;lo_module_0_stmt_95862;lo_module_0_stmt_95875].
Definition source_word (a b c d e f:bool)(rest:bits) := [::a;b;c;d;e;f;true] ++ rest.
Definition frontier (a b c d e f:bool)(rest:bits)(s0 s1 s2 s3 s4 s5 s6 s7:bool) := [::(6719%num,(Fuint 1,[::s0]));(6744%num,(Fuint 1,[::s1]));(6761%num,(Fuint 1,[::s2]));(6796%num,(Fuint 1,[::s3]));(6814%num,(Fuint 1,[::s4]));(6823%num,(Fuint 1,[::s5]));(6840%num,(Fuint 1,[::s6]));(6707%num,(Fuint 1,[::s7]));(6836%num,(Fuint 8,source_word a b c d e f rest))].
Lemma selected : map(nth (@Sskip VarOrder.T)lo_module_0_stmts)positions=nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all(fun i=>i<size lo_module_0_stmts)positions.
Proof. vm_compute; reflexivity. Qed.
Lemma tags : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma certificate a b c d e f rest s0 s1 s2 s3 s4 s5 s6 s7 :
 ValueFlowBitTargets.ValueFlowBitTargets.check_nonzero_bit 6710%num 6690%num 6
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b c d e f rest s0 s1 s2 s3 s4 s5 s6 s7)nodes)=true.
Proof. destruct s0,s1,s2,s3,s4,s5,s6,s7; vm_compute; reflexivity. Qed.
End ITLBRefillPairCone.
