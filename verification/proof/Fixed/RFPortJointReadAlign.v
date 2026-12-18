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
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortJointReadMask RFPortJointReadTree
 RFPortJointReady RFPortJointReadyCone FixedCSRCommon.
From NutFixed Require Import MemoryCertificate MemoryObservation MemoryLane RFPortLoadHistoryOffset RFPortJointReadValid.
From NutFixed Require Import RFPortJointReadFault CSRTypePath.
From NutProof Require ImmediatePayloadNodeSemantics.
Module RFJointReadAlign.
Import RFJointReadRows RFJointReadFault ReferenceLoads.
Inductive family:= Prime | Stack | Normal.
Definition op f:=match f with Prime=>CLDSP|Stack=>CLD|Normal=>LD end.
Definition out f:=MemoryLane.MemoryLane.aligned (port (op f)).
Definition width_test f:=match f with Prime=>74826%num|Stack=>74631%num|Normal=>73731%num end.
Definition check f:=match f with Prime=>74825%num|Stack=>74630%num|Normal=>73730%num end.
Definition alt f:=match f with Prime=>74824%num|Stack=>74629%num|Normal=>73729%num end.
Definition field f:=match f with Prime=>74836%num|Stack=>74641%num|Normal=>73741%num end.
Definition positions f:seq nat:=match f with
 |Prime=>[::27402;26312;27391;27390]
 |Stack=>[::27629;27614;27618;27617]
 |Normal=>[::28774;28320;28763;28762] end.
Definition word64:=lit (from_nat 7 64).
Definition gate64:=@Eprim_binop VarOrder.T (Bcomp Beq) word64 word64.
Definition field_exp f:=@Eprim_unop VarOrder.T (Uextr 2 0) (ref (address (op f))).
Definition rows f:=[::node (out f) (mux (width_test f) (check f) (alt f));
 node (width_test f) gate64;node (check f) (invert (field f));node (field f) (field_exp f)].
Lemma locations f:CheckerWiring.select (positions f)=rows f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f:all (fun i=>i<size lo_module_0_stmts) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Notation widths:=MemoryCertificate.MemoryCertificate.widths.
Lemma typed f:
 let ids:=CSRTypePath.CSRTypePath.outputs [::] widths in
 let t:=CSRTypePath.CSRTypePath.infer (TE.empty _) widths in
 (alt f \in ids) && (TE.vtyp (alt f) t == Fuint 1).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module writes positions.
Lemma member f st:List.In st (rows f)->List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (FixedCSRCommon.FixedCSRCommon.selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma extract_zero hi word : extract hi 0 word=low (hi+1) word.
Proof. by rewrite /extract /high size_low subn0 !subnn zeros0 drop0 cat0s. Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma alternate f: TE.vtyp (alt f) te=Fuint 1.
Proof.
 have /andP [Available Verified]:=typed f.
 have Nodes v e : List.In (node v e) widths -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te.
 { move=> H. have M0 : List.In (node v e) MemoryCertificate.MemoryCertificate.selected.
   { apply List.in_or_app. left. exact H. }
   exact (proj1 (S.nodes snap v e (MemoryObservation.MemoryObservation.member _ M0))). }
 have Agree:=CSRTypePath.CSRTypePath.infer_sound te widths [::] (TE.empty _) Nodes MemoryCertificate.MemoryCertificate.ready
   ltac:(move=> v H; inversion H).
 exact (Logic.eq_trans (Agree _ (CSRTypePath.CSRTypePath.available _ _ Available)) (eqP Verified)).
Qed.
Lemma aligned e f:selected e s=Some (output (op f)) ->
 low 3 (Store.acc (address (op f)) s)=zeros 3.
Proof.
 move=> Sel. have Safe:=RFJointReadFault.safe snap e _ Sel.
 have A:=S.nodes snap _ _ (member f (node (out f) (mux (width_test f) (check f) (alt f))) ltac:(by left)).
 have B:=S.nodes snap _ _ (member f (node (width_test f) gate64) ltac:(right;by left)).
 have D:=S.nodes snap _ _ (member f (node (check f) (invert (field f))) ltac:(do 2 right;by left)).
 have E:=S.nodes snap _ _ (member f (node (field f) (field_exp f)) ltac:(do 3 right;by left)).
 have [_ Wide]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ B Logic.eq_refl.
 change (Store.acc (width_test f) s=[::true]) in Wide.
 have [Typ Cut]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node _ _ _ _ _ _ _ _ _ E.
 have Ty:TE.vtyp (field f) te=Fuint 3:=Typ.
 have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ D Logic.eq_refl.
 rewrite /invert LoExpressionFacts.value_binary in V.
 cbn [LoFirrtl.type_of_fexpr ref zero lit] in V. rewrite Ty in V.
 rewrite extract_zero in Cut.
 change (Store.acc (field f) s=low 3 (Store.acc (address (op f)) s)) in Cut.
 have Sz:size (Store.acc (field f) s) = 3 by rewrite Cut size_low.
 have EqCheck:Store.acc (check f) s=[::Store.acc (field f) s==zeros 3].
 { rewrite /ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V.
   move:V Sz. by case:(Store.acc (field f) s)=>[|[] [|[] [|[] [|t ts]]]]. }
 have [_ Value]:=RFJointReadTree.choose (out f) (width_test f) (check f) (alt f) A (proj1 D) (alternate f).
 rewrite Wide EqCheck Cut in Value.
 case Eq:(low 3 (Store.acc (address (op f)) s)==zeros 3) in Value; first exact (eqP Eq).
 exfalso. apply Safe. left. exact Value.
Qed.
Theorem doubleword e k:selected e s=Some (output k) ->byte_kind k=None ->
 low 3 (RFLoadOffset.requested k s)=zeros 3.
Proof.
 move=> Sel Kind. rewrite -(RFLoadOffset.actual snap k).
 destruct k;try discriminate.
 - exact (aligned e Normal Sel).
 - exact (aligned e Stack Sel).
 - exact (aligned e Prime Sel).
Qed.
End Actual.
Print Assumptions doubleword.
End RFJointReadAlign.
