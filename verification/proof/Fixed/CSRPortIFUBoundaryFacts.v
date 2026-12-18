From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes CSRPortIFUBoundaries CSRPortIFUBoundaryTypes
 ActualEdgeSnapshot CSRPortIFUCacheStateBits.
Module CSRPortIFUBoundaryFacts.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Lemma p81715:chain S.table S.base regs 4 81715%num 81714%num [::15884].
Proof. vm_compute;reflexivity. Qed.
Lemma m86874:check_node dictionary lo_module_0_stmt_9715.
Proof. vm_compute;reflexivity. Qed.
Lemma m86792:check_node dictionary lo_module_0_stmt_9735.
Proof. vm_compute;reflexivity. Qed.
Lemma four word:exists a b c d,C.fit (Fuint 4) word=[::a;b;c;d].
Proof.
 destruct word as [|a t];first by exists false,false,false,false.
 destruct t as [|b t];first by exists a,false,false,false.
 destruct t as [|c t];first by exists a,b,false,false.
 destruct t as [|d t];[exists a,b,c,false|exists a,b,c,d];unfold C.fit,zext;simpl;rewrite ?take0;reflexivity.
Qed.
Definition classes x:=
 exists (a b c r u v j t:bool),
 Store.acc 86874%num x=[::a;b;c] /\ Store.acc 86792%num x=[::r] /\ Store.acc 81715%num x=[::u;v;j;t] /\
 Store.acc 86878%num x=[::~~a && (if b then (if c then r else r || v) else ~~r || u)] /\
 Store.acc 86875%num x=[::~~a && (if b then ~~c && ~~r && ~~v else r && ~~u)] /\
 Store.acc 86868%num x=[::~~a && b && c && ~~r && ~~j] /\
 Store.acc 86864%num x=[::~~a && b && c && ~~r && j].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation x:=(lane_store view).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Local Notation wt:=(CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap).
Theorem actual:classes x.
Proof.
 have [Ta [wa [_ Sa]]]:=S.nodes snap _ _ (find_member _ m86874).
 have [Tb [wb [_ Sb]]]:=S.nodes snap _ _ (find_member _ m86792).
 have A:=wt 86874%num 3 ltac:(vm_compute;reflexivity).
 have B:=wt 86792%num 1 ltac:(vm_compute;reflexivity).
 have D:=wt 81715%num 4 ltac:(vm_compute;reflexivity).
 rewrite -Ta A in Sa. rewrite -Tb B in Sb.
 have [a [b [c W]]]:=CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.fit_three wa.
 have [r Q]:=ActualEdgeSnapshot.fit_bit wb.
 have [u [v [j [t H]]]]:=four (Store.acc 81714%num x).
 have K:=path_value snap _ _ _ _ p81715.
 rewrite W in Sa. rewrite Q in Sb. unfold lane_store in H. rewrite H in K.
 have Front:V.frontier_facts (view_types view) x (CSRPortIFUBoundaries.CSRPortIFUBoundaries.frontier a b c r u v j t).
 { unfold V.frontier_facts,CSRPortIFUBoundaries.CSRPortIFUBoundaries.frontier.
   constructor;first exact (conj A Sa). constructor;first exact (conj B Sb).
   constructor;first exact (conj D K). constructor. }
 exists a,b,c,r,u,v,j,t. split;first exact Sa. split;first exact Sb. split;first exact K.
 have R:=CSRPortIFUBoundaries.CSRPortIFUBoundaries.control_value view a b c r u v j t.
 split;first exact (proj2 (R _ _ _ Front (or_introl Logic.eq_refl))).
 split;first exact (proj2 (R _ _ _ Front (or_intror (or_introl Logic.eq_refl)))).
 split;first exact (proj2 (R _ _ _ Front (or_intror (or_intror (or_introl Logic.eq_refl))))).
 exact (proj2 (R _ _ _ Front (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))))).
Qed.
End Edge.
Print Assumptions actual.
End CSRPortIFUBoundaryFacts.
