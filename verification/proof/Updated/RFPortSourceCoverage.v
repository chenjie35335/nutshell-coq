From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortStorage.
From NutUpdated Require Import RFPortJoint.
From NutUpdated Require Import RFPortSelectionFacts RFPortFinalEffects
 RFPortShift RFPortCompare RFPortLink RFPortDivUnsigned RFPortDivUnsignedWord
 RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortMulMore RFPortALUWord
 RFPortCSR RFPortCSRColumns RFPortLoadReference.
Module RFSourceCoverage.
Module A:=RFArithmetic.
Definition sources : seq VarOrder.T :=
 map A.out A.families ++
 map RFShift.output [::RFShift.SLL;RFShift.SLLI;RFShift.CSLLI;RFShift.SRL;RFShift.SRLI;RFShift.CSRLI;RFShift.SRA;RFShift.SRAI;RFShift.CSRAI] ++
 map RFCompare.output [::RFCompare.SLT;RFCompare.SLTU;RFCompare.SLTI;RFCompare.SLTIU] ++
 map RFLink.output [::RFLink.JAL;RFLink.JALR;RFLink.ShortA;RFLink.ShortB] ++
 map RFUpper.output [::RFUpper.LUI;RFUpper.CLI;RFUpper.CMV;RFUpper.AUIPC] ++
 map RFDivideUnsigned.output [::RFDivideUnsigned.DIVU;RFDivideUnsigned.REMU] ++
 map RFDivideUnsignedWord.output [::RFDivideUnsignedWord.DIVUW;RFDivideUnsignedWord.REMUW] ++
 [::RFSignedDIV.output tt;RFSignedREM.output tt] ++
 map RFSignedWord.output [::RFSignedWord.DIVW;RFSignedWord.REMW] ++
 map RFMulMore.output [::RFMulMore.MULH;RFMulMore.MULHSU;RFMulMore.MULW] ++
 map RFALUWord.output [::RFALUWord.ADDW;RFALUWord.SUBW;RFALUWord.ADDIW;RFALUWord.CADDW;RFALUWord.CSUBW;RFALUWord.CADDIW;RFALUWord.SLLW;RFALUWord.SRLW;RFALUWord.SRAW;RFALUWord.SLLIW;RFALUWord.SRLIW;RFALUWord.SRAIW] ++
 map RFCSR.output [::CSRColumns.RCI;CSRColumns.RSI;CSRColumns.RWI;CSRColumns.RC;CSRColumns.RS;CSRColumns.RW] ++
 map ReferenceLoads.output [::ReferenceLoads.LB;ReferenceLoads.LH;ReferenceLoads.LW;ReferenceLoads.LBU;ReferenceLoads.LHU;ReferenceLoads.LWU;ReferenceLoads.LD;ReferenceLoads.CLW;ReferenceLoads.CLWSP;ReferenceLoads.CLD;ReferenceLoads.CLDSP] ++ [::55970%num].
(* This certificate covers write data sources only.  It does not assert that
   runtime decode, operand or timing protocols have been discharged. *)
Lemma all_rows : all (fun row=>row_data row \in sources) ReferenceLayout.writes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma distinct_sources : size (undup sources)=82.
Proof. vm_compute. reflexivity. Qed.
Theorem selected_source e s id : RFLocalStep.selected e s=Some id -> id \in sources.
Proof.
 move=>Select.
 have [_ [earlier [row [later [Eq [_ [_ Id]]]]]]]:=RFSelectionFacts.selected_origin e s id Select.
 have Member : List.In row ReferenceLayout.writes.
 { rewrite Eq. apply List.in_or_app. right. by left. }
 have InSources:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ all_rows Member.
 by rewrite -Id.
Qed.
Print Assumptions selected_source.
End RFSourceCoverage.
