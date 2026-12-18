From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointImmWidths ForwardNodes.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointImmExtend CSRPortOwnerFlow.
From NutFixed Require Import RFPortJointImmOtherMask.
From NutFixed Require Import RFPortJointImmValue RFPortJointSignature RFPortJointSignatureFlags.
Module RFJointImmFlag.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate.
Module A:=RFJointImmValue.
Fixpoint find (id:VarOrder.T) xs :=
 if xs is a::rest then if test a==id then Some (width a,payload a) else find id rest else None.
Definition table:=all (fun a=>RFJointImmOtherMask.permits (test a)).
Lemma routed:table narrow /\ table wide.
Proof. vm_compute;split;reflexivity. Qed.
Definition sign (g:VarOrder.T):option (VarOrder.T*VarOrder.T*VarOrder.T):=
 if g==19553%num then Some (75538%num,75537%num,75536%num) else
 if g==21887%num then Some (75535%num,75534%num,75533%num) else
 if g==24051%num then Some (75532%num,75531%num,75530%num) else
 if g==26247%num then Some (75529%num,75528%num,75527%num) else
 if g==28418%num then Some (75526%num,75525%num,75524%num) else
 if g==30588%num then Some (75523%num,75522%num,75521%num) else
 if g==58338%num then Some (75240%num,75239%num,75238%num) else
 if g==58458%num then Some (75237%num,75236%num,75235%num) else
 if g==58577%num then Some (75234%num,75233%num,75232%num) else
 if g==58696%num then Some (75231%num,75230%num,75229%num) else
 if g==59078%num then Some (75202%num,75201%num,75200%num) else
 if g==59479%num then Some (75199%num,75198%num,75197%num) else
 if g==61088%num then Some (75187%num,75186%num,75185%num) else
 if g==61203%num then Some (75184%num,75183%num,75182%num) else
 if g==61316%num then Some (75181%num,75180%num,75179%num) else
 if g==61429%num then Some (75178%num,75177%num,75176%num) else
 if g==61541%num then Some (75175%num,75174%num,75173%num) else
 if g==61653%num then Some (75172%num,75171%num,75170%num) else
 if g==61765%num then Some (75169%num,75168%num,75167%num) else
 if g==61878%num then Some (75166%num,75165%num,75164%num) else
 if g==61993%num then Some (75163%num,75162%num,75161%num) else
 if g==62891%num then Some (75146%num,75145%num,75144%num) else
 if g==63291%num then Some (75143%num,75142%num,75141%num) else
 if g==63691%num then Some (75140%num,75139%num,75138%num) else
 if g==64094%num then Some (75137%num,75136%num,75135%num) else
 if g==64497%num then Some (75134%num,75133%num,75132%num) else
 None.
Definition valid g:=
 match sign g with
 | None=>true
 | Some t=>match find g narrow,find g wide with
  | Some (i,l),Some (j,h)=>[&& i==12,j==64,hit l (A.ext 31 20 19145%num) & A.pair_ok h t]
  | _,_=>false end
 end.
Lemma checks:all (fun k=>valid (RFJointSignature.gate k)) RFJointSignature.columns.
Proof. vm_compute;reflexivity. Qed.
Local Opaque narrow wide RFJointSignature.columns dictionary S.table S.base TE.vtyp lo_module_0_stmts.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Variable k:RFJointSignature.column.
Local Notation g:=(RFJointSignature.gate k).
Hypothesis K:List.In k RFJointSignature.columns.
Hypothesis G:is_zero (Store.acc g s)=false.
Lemma actual xs : table xs -> selected s xs=find g xs.
Proof.
 elim:xs=>[|a rest IH];first reflexivity.
 move/andP=>[Ok H]. cbn [selected find].
 rewrite (RFJointImmOtherMask.selected snap k (test a) K G Ok) (IH H). reflexivity.
Qed.
Theorem active :
 is_zero (Store.acc 11610%num s)=false -> sign g<>None -> A.active s.
Proof.
 move=> Live Has. split;first exact (negbT Live).
 have B:=N.all_list_member _ _ _ _ checks K.
 change (is_true (valid g)) in B. unfold valid in B.
 case E:(sign g)=>[t|] in B;last exact (False_ind _ (Has E)).
 case X:(find g narrow)=>[[l a]|] in B;last discriminate.
 case Y:(find g wide)=>[[h b]|] in B;last discriminate.
 have /and4P [/eqP L /eqP H P Q]:=B. subst l h.
 exists a,b,t. rewrite (actual _ (proj1 routed)) (actual _ (proj2 routed)) X Y.
 exact (conj Logic.eq_refl (conj Logic.eq_refl (conj P Q))).
Qed.
End Run.
Print Assumptions active.
End RFJointImmFlag.
