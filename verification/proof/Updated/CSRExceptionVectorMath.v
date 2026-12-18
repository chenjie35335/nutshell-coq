(* Ported from NutProof.CSRExceptionVectorMath. Check statement positions and signal IDs against UpdatedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import UpdatedNutCoreModel.
From NutProof Require ValueFlowCertificates ValueFlowTypedTargets TypeFlowCertificates.
From NutUpdated Require CSRExceptionVectorBindings DUTMisalignmentExceptionBindings.
Module CSRExceptionVectorMath.
Definition frontier (p q r s:bool) := [::((76000%num),(Fuint 1,[::false]));((76001%num),(Fuint 1,[::false]));((76002%num),(Fuint 1,[::false]));((76003%num),(Fuint 1,[::false]));((76004%num),(Fuint 1,[::false]));((76005%num),(Fuint 1,[::false]));((76006%num),(Fuint 1,[::false]));((76007%num),(Fuint 1,[::false]));((76008%num),(Fuint 1,[::false]));((76010%num),(Fuint 1,[::p]));((76011%num),(Fuint 1,[::false]));((76013%num),(Fuint 1,[::q]));((76014%num),(Fuint 1,[::false]));((76015%num),(Fuint 1,[::false]));((76016%num),(Fuint 1,[::false]));((76017%num),(Fuint 1,[::false]))] ++ [::((78514%num),(Fuint 1,[::false]));((78504%num),(Fuint 1,[::false]));((78506%num),(Fuint 1,[::false]));((78505%num),(Fuint 1,[::false]));((78513%num),(Fuint 1,[::false]))] ++ [::(78407%num,(Fuint 1,[::r]));(78405%num,(Fuint 1,[::s]))].
Definition expected (p q r s:bool) := [::false;false;false;false;q;false;p;false;false;false;false;false;false;r;false;s].
Lemma certificate p q r s : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 78454%num (Fuint 16)(expected p q r s)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier p q r s) CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes)=true.
Proof. destruct p,q,r,s;vm_compute;reflexivity. Qed.
Lemma expected_zero p q r s : is_zero(expected p q r s)=((~~p && ~~q)&&(~~r && ~~s)).
Proof. destruct p,q,r,s;reflexivity. Qed.
Definition local_targets:seq VarOrder.T := [::(78514%num);(78504%num);(78506%num);(78505%num);(78513%num)].
Lemma local_type_certificate : TypeFlowCertificates.check_type_targets local_targets (Fuint 1)
 (TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes (TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions certificate.
Print Assumptions local_type_certificate.
End CSRExceptionVectorMath.
