(* Ported from NutProof.CSRExceptionVectorMath. Check statement positions and signal IDs against FixedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel.

From NutProof Require ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates.
From NutFixed Require CSRExceptionVectorBindings DUTMisalignmentExceptionBindings.
Module CSRExceptionVectorMath.
Definition frontier (p q r s:bool) := [::((76012%num),(Fuint 1,[::false]));((76013%num),(Fuint 1,[::false]));((76014%num),(Fuint 1,[::false]));((76015%num),(Fuint 1,[::false]));((76016%num),(Fuint 1,[::false]));((76017%num),(Fuint 1,[::false]));((76018%num),(Fuint 1,[::false]));((76019%num),(Fuint 1,[::false]));((76020%num),(Fuint 1,[::false]));((76022%num),(Fuint 1,[::p]));((76023%num),(Fuint 1,[::false]));((76025%num),(Fuint 1,[::q]));((76026%num),(Fuint 1,[::false]));((76027%num),(Fuint 1,[::false]));((76028%num),(Fuint 1,[::false]));((76029%num),(Fuint 1,[::false]))] ++ [::((78526%num),(Fuint 1,[::false]));((78516%num),(Fuint 1,[::false]));((78518%num),(Fuint 1,[::false]));((78517%num),(Fuint 1,[::false]));((78525%num),(Fuint 1,[::false]))] ++ [::(78419%num,(Fuint 1,[::r]));(78417%num,(Fuint 1,[::s]))].
Definition expected (p q r s:bool) := [::false;false;false;false;q;false;p;false;false;false;false;false;false;r;false;s].
Lemma certificate p q r s : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 78466%num (Fuint 16)(expected p q r s)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier p q r s) CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes)=true.
Proof. destruct p,q,r,s;vm_compute;reflexivity. Qed.
Lemma expected_zero p q r s : is_zero(expected p q r s)=((~~p && ~~q)&&(~~r && ~~s)).
Proof. destruct p,q,r,s;reflexivity. Qed.
Definition local_targets:seq VarOrder.T := [::(78526%num);(78516%num);(78518%num);(78517%num);(78525%num)].
Lemma local_type_certificate : TypeFlowCertificates.check_type_targets local_targets (Fuint 1)
 (TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes (TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions certificate.
Print Assumptions local_type_certificate.
End CSRExceptionVectorMath.
