From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ValueFlowBitTargets.
Module ITLBMetaFlagCone.
Import ActualFlatEdgeView.
Definition positions : seq nat := [::95876;95878;95880;95881;95899].
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95876;lo_module_0_stmt_95878;lo_module_0_stmt_95880;lo_module_0_stmt_95881;lo_module_0_stmt_95899].
Definition source_word (a b c d e f:bool)(rest:bits) := [::a;b;c;d;e;f;true] ++ rest.
Definition frontier (a b c d e f g h i j k l:bool)(r t arbitrary:bits)(m hit clean idle clean2:bool) := [::(6710%num,(Fuint 1,[::m]));(6649%num,(Fuint 1,[::hit]));(6709%num,(Fuint 1,[::clean]));(6708%num,(Fuint 1,[::idle]));(6705%num,(Fuint 1,[::clean2]));(6691%num,(Fuint 8,source_word a b c d e f r));(6690%num,(Fuint 8,if m then source_word g h i j k l t else arbitrary))].
Lemma selected : map(nth (@Sskip VarOrder.T)lo_module_0_stmts)positions=nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all(fun i=>i<size lo_module_0_stmts)positions.
Proof. vm_compute; reflexivity. Qed.
Lemma tags : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes.
Proof. vm_compute; reflexivity. Qed.
Lemma certificate a b c d e f g h i j k l r t arbitrary m hit clean idle clean2 :
 ValueFlowBitTargets.ValueFlowBitTargets.check_nonzero_bit 5966%num 5954%num 6
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier a b c d e f g h i j k l r t arbitrary m hit clean idle clean2)nodes)=true.
Proof. destruct m,hit,clean,idle,clean2; vm_compute; reflexivity. Qed.
End ITLBMetaFlagCone.
