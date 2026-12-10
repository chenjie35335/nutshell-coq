From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRExceptionVectorBindings ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates DUTMisalignmentExceptionBindings.
Module CSRExceptionVectorMath.
Definition frontier (p q r s:bool) := [::((41514%num),(Fuint 1,[::false]));((41515%num),(Fuint 1,[::false]));((41516%num),(Fuint 1,[::false]));((41517%num),(Fuint 1,[::false]));((41518%num),(Fuint 1,[::false]));((41519%num),(Fuint 1,[::false]));((41520%num),(Fuint 1,[::false]));((41521%num),(Fuint 1,[::false]));((41522%num),(Fuint 1,[::false]));((41524%num),(Fuint 1,[::p]));((41525%num),(Fuint 1,[::false]));((41527%num),(Fuint 1,[::q]));((41528%num),(Fuint 1,[::false]));((41529%num),(Fuint 1,[::false]));((41530%num),(Fuint 1,[::false]));((41531%num),(Fuint 1,[::false]))] ++ [::((43311%num),(Fuint 1,[::false]));((43301%num),(Fuint 1,[::false]));((43303%num),(Fuint 1,[::false]));((43302%num),(Fuint 1,[::false]));((43310%num),(Fuint 1,[::false]))] ++ [::(43204%num,(Fuint 1,[::r]));(43202%num,(Fuint 1,[::s]))].
Definition expected (p q r s:bool) := [::false;false;false;false;q;false;p;false;false;false;false;false;false;r;false;s].
Lemma certificate p q r s : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 43251%num (Fuint 16)(expected p q r s)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier p q r s) CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes)=true.
Proof. destruct p,q,r,s;vm_compute;reflexivity. Qed.
Lemma expected_zero p q r s : is_zero(expected p q r s)=((~~p && ~~q)&&(~~r && ~~s)).
Proof. destruct p,q,r,s;reflexivity. Qed.
Definition local_targets:seq VarOrder.T := [::(43311%num);(43301%num);(43303%num);(43302%num);(43310%num)].
Lemma local_type_certificate : TypeFlowCertificates.check_type_targets local_targets (Fuint 1)
 (TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes (TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions certificate.
Print Assumptions local_type_certificate.
End CSRExceptionVectorMath.
