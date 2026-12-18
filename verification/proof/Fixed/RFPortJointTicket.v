From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointDestination RFPortJointWriteAtEX RFPortJoint RFPortStorage.
Module RFJointTicket.
Import RFJointDestination.
(* A single nonzero architectural destination suffices for every lane.
   JALR, stack adjustment, full and prime rd have different encodings. *)
Inductive format:=NoneWritten|Link|Stack|Full|PrimeLow|PrimeHigh.
Definition rd s f:=let b:=Store.acc 19145%num s in match f with
 | NoneWritten=>0 | Link=>1 | Stack=>2 | Full=>to_nat (extract 11 7 b)
 | PrimeLow=>to_nat (extract 4 2 b++[::true;false])
 | PrimeHigh=>to_nat (extract 9 7 b++[::true;false]) end.
Definition write_target x:=
 if is_zero (C.fit (Fuint 1) (Store.acc 8872%num x)) then 0 else to_nat (Store.acc 8419%num x).
Definition belongs s n r:=active s r -> destination s r=0 \/ destination s r=n.
Definition footprint s x f :=
 List.Forall (belongs s (rd s f)) writes /\ write_target x=rd s f.
Definition demand (req:RFJoint.rule) e s w x tail :=
 exists f,footprint s x f /\ (index e=rd s f -> wrote (index e) w=true -> req e s w (x::tail)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Lemma nonzero e : List.In e lanes -> index e<>0.
Proof.
 move=> Member Eq.
 have Positive:all (fun x=>0<index x) lanes by vm_compute;reflexivity.
 have Impossible:0<index e:=N.all_list_member _ _ _ _ Positive Member.
 rewrite Eq in Impossible. discriminate Impossible.
Qed.
Lemma silent s n rs i : i<>0 -> i<>n ->
 List.Forall (belongs s n) rs -> select_for s i rs=None.
Proof.
 move=> NZ Diff H. induction H as [|r rest In Tail IH];first reflexivity.
 cbn [select_for]. case A:(active s r);last exact IH.
 have K:(i==destination s r)=false.
 { case Equal:(i==destination s r);last reflexivity.
   have Match:=elimT eqP Equal. case:(In A)=>V.
   - exact (False_ind _ (NZ (Logic.eq_trans Match V))).
   - exact (False_ind _ (Diff (Logic.eq_trans Match V))). }
 by rewrite K.
Qed.
Lemma dispatched x i : i<>0 ->
 RFJointWriteAtEX.writes i x=(write_target x==i).
Proof.
 move=> NZ. rewrite /RFJointWriteAtEX.writes /write_target.
 case:(is_zero _);last reflexivity.
 case E:(0==i);last reflexivity. exact (False_ind _ (NZ (Logic.eq_sym (elimT eqP E)))).
Qed.
Theorem transfer {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2) req e tail :
 List.In e lanes -> is_zero (Store.acc 11610%num (lane_store u))=false ->
 demand req e (lane_store u) (lane_store w) (lane_store v) tail ->
 RFJoint.aligned_step req e (lane_store u) (lane_store w::lane_store v::tail).
Proof.
 move=> Member Live [f [[Allowed Dst] Own]]. have Pos:=nonzero e Member.
 have [_ W]:=RFJointWriteAtEX.actual v w u (index e) Live.
 rewrite (dispatched _ _ Pos) Dst in W.
 case E:(rd (lane_store u) f==index e).
 - right. rewrite E in W. exact (Own (Logic.eq_sym (elimT eqP E)) W).
 - left. split;last exact (Logic.eq_trans W E).
   have Diff:index e<>rd (lane_store u) f.
   { move=> Eq. by rewrite Eq eqxx in E. }
   have Act:=RFJointDestination.actual (RFStorage.snapshot u) Live e.
   exact (Logic.eq_trans Act (silent _ _ _ _ Pos Diff Allowed)).
Qed.
Print Assumptions transfer.
End RFJointTicket.
