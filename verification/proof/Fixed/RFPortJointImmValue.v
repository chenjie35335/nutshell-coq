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
Module RFJointImmValue.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate.
Module D:=RFImmediateExtension.
Module A:=CSRPortOwnerFlow.CSRPortOwnerFlow.
Definition ext hi lo x:=@Eprim_unop VarOrder.T (Uextr hi lo) (ref x).
Definition pair_ok (v:id) abc :=
 let '(x,y,z):=abc in
 hit x (ext 11 11 75010%num) &&
 hit y (ext 0 0 x) &&
 hit z (gate (ref y) (num 52 (ones 52)) (num 52 (zeros 52))) &&
 hit v (bin Bcat (ref z) (ref 75010%num)).
Definition active (s:Store.t) :=
 enabled s 11610%num=true /\
 exists small big triple,
    selected s narrow=Some (12,small) /\ selected s wide=Some (64,big) /\
    hit small (ext 31 20 19145%num) /\ pair_ok big triple.
Definition immediate word:=sext 52 (extract 31 20 word).
Lemma lens : (75542%num,12) \in X.required /\ (75543%num,12) \in X.required /\
 (74839%num,64) \in X.required /\ (74840%num,64) \in X.required.
Proof. repeat split;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.required.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual : active s -> Store.acc 52564%num s=immediate (Store.acc 19145%num s).
Proof.
 move=> [Live [small [big [[[x y] z] [U [V [B Check]]]]]]].
 have [A1 [A2 [A3 A4]]]:=lens.
 have [L M]:=andP link1. have [P Q]:=andP link2.
 have First:=top snap _ _ _ _ _ _ L M A1 A2 narrow_ok Live U.
 have Second:=top snap _ _ _ _ _ _ P Q A3 A4 wide_ok Live V.
 have Slice:=A.slice _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ B)).
 rewrite Slice (A.fitted _ (size_extract 31 20 (Store.acc 19145%num s))) in First.
 have Len:size (Store.acc 75010%num s) = 12 by rewrite First size_extract.
 have [Ty _]:=read snap _ _ L Logic.eq_refl.
 unfold ref in Ty. cbn [E.type_of_fexpr] in Ty. rewrite (X.widths snap _ _ A1) in Ty.
 move:Check. cbn [pair_ok]. move/andP=> [/andP [/andP [C1 C2] C3] C4].
 have [_ Calc]:=D.value choices phase [::] te s 75010%num x y z big Ty Len
    (S.nodes snap _ _ (find_member _ C1)) (S.nodes snap _ _ (find_member _ C2))
    (S.nodes snap _ _ (find_member _ C3)) (S.nodes snap _ _ (find_member _ C4)).
 by rewrite Second Calc D.low64 /D.calculate (A.fitted _ Len) First.
Qed.
End Snapshot.
Print Assumptions actual.
End RFJointImmValue.
