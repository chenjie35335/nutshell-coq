From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQMasks CSRPortIRQPolicy.
From NutFixed Require Import CSRPortIRQIntent CSRPortCommand CSRPortWritePolicy CSRPortOpcode.
From NutFixed Require Import CSRPortIRQRoute.
Module CSRPortIRQSlot.
Import CSRPortIRQInstructions CSRPortIRQPolicy CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQRoute.CSRPortIRQRoute.
Inductive bank := Translation | Architecture | Enable | Pending.
Definition register (b:bank) : VarOrder.T :=
 match b with Translation=>76565%num|Architecture=>76609%num|Enable=>76585%num|Pending=>76587%num end.
Definition target b s := match b with
 | Translation=>if W.hit s 384 then Some (384,Satp) else None
 | Architecture=>if W.hit s 769 then Some (769,Misa) else None
 | Enable=>if W.hit s 260 then Some (260,Supervisor)
           else if W.hit s 772 then Some (772,MachineEnable) else None
 | Pending=>if W.hit s 324 then Some (324,Supervisor)
           else if W.hit s 836 then Some (836,MachinePending) else None
 end.
Definition selected s := exists b n k, target b s=Some (n,k).
Definition decode b s r :=
 match target b s with Some (_,k)=>Some (Access k r)| None=>None end.
Definition dut b := match b with Translation=>satp_issue|Architecture=>misa_issue|Enable=>sie_issue|Pending=>sip_issue end.
Definition spec b := match b with Translation=>satp_reference|Architecture=>misa_reference|Enable=>sie_reference|Pending=>sip_reference end.
Definition slot b := match b with Translation=>satp_slot|Architecture=>misa_slot|Enable=>sie_slot|Pending=>sip_slot end.
Lemma layout b s r : slot b s r None = decode b s r.
Proof.
 destruct b;cbv beta iota zeta delta [slot decode target satp_slot misa_slot sie_slot sip_slot switch];
 repeat match goal with |- context[W.hit s ?n] =>case:(W.hit s n) end;reflexivity.
Qed.
Lemma reference b s f :
 active s 11610%num = true -> opcode (Store.acc 19145%num s) = O.literal32 f ->
 spec b s = if W.permit f s then decode b s (O.drive f s) else None.
Proof.
 rewrite -layout. destruct b;[exact (satp_ref s f)|exact (misa_ref s f)|exact (sie_ref s f)|exact (sip_ref s f)].
Qed.
Lemma issued b x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 Store.acc 78923%num x=Store.acc 79019%num x ->
 dut b x = if writing x then decode b y (ex_request x) else None.
Proof.
 rewrite -layout. destruct b;[exact (satp_dut x y)|exact (misa_dut x y)|exact (sie_dut x y)|exact (sip_dut x y)].
Qed.
Definition addresses := [::384;769;260;772;324;836].
Lemma membership b y n k : target b y=Some (n,k) -> List.In n addresses /\ W.hit y n = true.
Proof.
 unfold addresses. destruct b;cbv beta iota zeta delta [target].
 - case E:(W.hit y 384);last discriminate. move=> [<- _]. split;[by left|exact E].
 - case E:(W.hit y 769);last discriminate. move=> [<- _]. split;[right;by left|exact E].
 - case A:(W.hit y 260).
   + move=> [<- _]. split;[do 2 right;by left|exact A].
   + case E:(W.hit y 772);last discriminate. move=> [<- _]. split;[do 3 right;by left|exact E].
 - case A:(W.hit y 324).
   + move=> [<- _]. split;[do 4 right;by left|exact A].
   + case E:(W.hit y 836);last discriminate. move=> [<- _]. split;[do 5 right;by left|exact E].
Qed.
Print Assumptions reference.
Print Assumptions issued.
Print Assumptions membership.
End CSRPortIRQSlot.
