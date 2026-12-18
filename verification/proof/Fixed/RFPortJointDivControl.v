From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module RFJointDivControl.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18648;lo_module_0_stmt_18649;lo_module_0_stmt_18650;lo_module_0_stmt_18678;lo_module_0_stmt_19000;lo_module_0_stmt_19002;lo_module_0_stmt_19014;lo_module_0_stmt_19015;lo_module_0_stmt_19016;lo_module_0_stmt_19019;lo_module_0_stmt_19021;lo_module_0_stmt_19024;lo_module_0_stmt_19026;lo_module_0_stmt_19037;lo_module_0_stmt_19038].
Definition next_state(s:nat)(valid terminal:bool):nat:=
 if(s==0)&&valid then 1 else if s==1 then 2 else if s==2 then 3 else if(s==3)&&terminal then 4 else if s==4 then 0 else s.
Definition frontier(s:nat)(valid terminal:bool):seq(VarOrder.T*(fgtyp*bits)):=[::
 (79724%num,(Fuint 3,from_nat 3 s));(79607%num,(Fuint 1,[::valid]));
 (79757%num,(Fuint 1,[::terminal]));(79638%num,(Fuint 1,[::s==0]))].
Definition targets(s:nat)(valid terminal:bool):seq(VarOrder.T*(fgtyp*bits)):=[::
 (79723%num,(Fuint 3,from_nat 3(next_state s valid terminal)));
 (79726%num,(Fuint 1,[::s==4]));(79727%num,(Fuint 1,[::s==0]));(79738%num,(Fuint 1,[::(s==0)&&valid]));
 (79742%num,(Fuint 1,[::s==1]));(79747%num,(Fuint 1,[::s==2]));(79753%num,(Fuint 1,[::s==3]))].
Lemma certificate s valid terminal:s<5 ->
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier s valid terminal)nodes))(targets s valid terminal)=true.
Proof.
 destruct s as[|[|[|[|[|s]]]]];move=>Bound;try discriminate Bound;destruct valid,terminal;vm_compute;reflexivity.
Qed.
Theorem control_value choices phase path te store s valid terminal id typ word:
 s<5 ->ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store(frontier s valid terminal) ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store)nodes ->
 List.In(id,(typ,word))(targets s valid terminal) ->TE.vtyp id te=typ /\ Store.acc id store=word.
Proof.
 move=>Bound Frontier Equations Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(certificate s valid terminal Bound)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations Check).
Qed.
Definition ready_nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19038].
Definition ready_frontier(s:nat):seq(VarOrder.T*(fgtyp*bits)):=[::(79724%num,(Fuint 3,from_nat 3 s))].
Lemma ready_certificate s:s<5 ->ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 79727%num(Fuint 1)[::s==0]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(ready_frontier s)ready_nodes)=true.
Proof. destruct s as[|[|[|[|[|s]]]]];move=>Bound;try discriminate Bound;vm_compute;reflexivity. Qed.
Theorem ready_value choices phase path te store s:
 s<5 ->ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store(ready_frontier s) ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store)ready_nodes ->
 TE.vtyp 79727%num te=Fuint 1 /\ Store.acc 79727%num store=[::s==0].
Proof.
 move=>Bound Frontier Equations.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontier Equations(ready_certificate s Bound)).
Qed.
Lemma next_bound s valid terminal:s<5 ->next_state s valid terminal<5.
Proof. destruct s as[|[|[|[|[|s]]]]];move=>Bound;try discriminate Bound;destruct valid,terminal;reflexivity. Qed.
Print Assumptions control_value.
Print Assumptions ready_value.
End RFJointDivControl.
