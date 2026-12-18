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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import MemoryDataRequest MemoryDataAddressReference RFPortLoadHistoryLatch ForwardNodes.
Module RFLoadOffset.
Import ReferenceLoads.
Module A := MemoryDataAddressReference.MemoryDataAddressReference.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition idx op := match op with
 | LB=>10|LH=>9|LW=>8|LBU=>7|LHU=>6|LWU=>5|LD=>4|CLW=>3|CLWSP=>2|CLD=>1|CLDSP=>0 end.
Definition row op := nth (A.Lane 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num 0%num) A.ld (idx op).
Lemma row_ok op : List.In (row op) A.ld.
Proof.
 case:op.
 - do 10 right; by left.
 - do 9 right; by left.
 - do 8 right; by left.
 - do 7 right; by left.
 - do 6 right; by left.
 - do 5 right; by left.
 - do 4 right; by left.
 - do 3 right; by left.
 - do 2 right; by left.
 - do 1 right; by left.
 - do 0 right; by left.
Qed.
Lemma raw op : address op=A.raw (row op).
Proof. by case:op. Qed.
Lemma includes x xs : List.In x xs ->
 List.In (A.add_node x) (A.tree xs 41156%num) /\ List.In (A.tail_node x) (A.tree xs 41156%num)
 /\ List.In (A.operand x) (A.fields xs).
Proof.
 elim:xs=>[|y xs IH] //= [Eq|In].
 - subst y. split;first (do 4 right;by left).
   split;first (do 3 right;by left). by left.
 - have [Add [Tail Op]]:=IH In. split;first (do 5 right;exact Add).
   split;first (do 5 right;exact Tail). do 3 right. exact Op.
Qed.
Lemma trunc : CSRRead.hit 80469%num (@Eprim_unop VarOrder.T (Uextr 38 0) (CSRRead.ref 80172%num)).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.base S.table dictionary.

Definition base op s := Store.acc (A.operand (row op)) s.
Definition offset s := Store.acc 52564%num s.
Definition requested op s := A.effective (base op s) (offset s).
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te) op :
 Store.acc (address op) (C.current_values state)=requested op (C.current_values state).
Proof.
 have [Add [Tail Op]]:=includes _ _ (row_ok op).
 have M:forall x,List.In x (A.tree A.ld 41156%num) -> List.In x A.cone.
 { move=> x I. apply List.in_or_app. right. apply List.in_or_app. by left. }
 have Ty:=A.Types.typed snap (A.operand (row op)) ltac:(rewrite A.layout;apply List.in_or_app;right;apply List.in_or_app;by right).
 rewrite raw. exact (proj2 (A.addition snap _ (M _ Add) (M _ Tail) Ty)).
Qed.
Lemma request {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) :
 Store.acc 103%num (lane_store v)=C.fit (Fuint 39) (Store.acc 80172%num (lane_store v)).
Proof.
 have [_ Value]:=CSRRead.read (RFStorage.snapshot v) _ _ trunc Logic.eq_refl.
 change (Store.acc 80469%num (lane_store v)=C.fit (Fuint 39) (extract 38 0 (Store.acc 80172%num (lane_store v)))) in Value.
 by rewrite (A.Req.request_103_source v) Value A.Req.extract_low39 !T.fit_idempotent.
Qed.

Definition operands op r d :=
 Store.acc 80153%num d=zeros 3 /\
 C.fit (Fuint 64) (Store.acc 7574%num d)=base op r /\
 C.fit (Fuint 64) (Store.acc 7570%num d)=offset r.
Lemma small n b : 3<=n -> low 3 (C.fit (Fuint n) b)=low 3 b.
Proof. move=> Le. rewrite T.fit_uint_low. exact (low_low b Le). Qed.
Lemma address_low {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) op r :
 operands op r (lane_store v) ->
 low 3 (Store.acc 80172%num (lane_store v)) = low 3 (requested op r).
Proof.
 move=> [Idle [Base Offset]].
 have Req := A.Req.idle_request_address v Idle. rewrite (request v) Base Offset in Req.
 have Cut:=f_equal (low 3) Req. rewrite !small // in Cut.
 by rewrite /requested /A.effective small.
Qed.
Print Assumptions actual.
Print Assumptions address_low.
End RFLoadOffset.
