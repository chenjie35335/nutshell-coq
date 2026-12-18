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
From NutFixed Require Import RFPortALUWord RFPortShift RFPortCompare RFPortLink RFPortMulMore
 RFPortSignedWord RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortDivUnsigned
 RFPortLoadISAName RFPortLoadReference FixedCSRCommon FixedCSRReadResult.
Module RFJointInventory.
(* Values in this ordered table come from each family's output function,
   independently of the circuit table. C.LUI has a single literal sink. *)
Definition binary n:=RFArithmetic.out (nth (RFArithmetic.Family RFArithmetic.AddOp 0%num 0%num 0%num 0%num 0%num 0%num 0%num) RFArithmetic.families n).
Definition targets : seq VarOrder.T := [::
 (* 0 CSRRCI *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RCI;
 (* 1 CSRRSI *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RSI;
 (* 2 CSRRWI *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RWI;
 (* 3 CSRRC *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RC;
 (* 4 CSRRS *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RS;
 (* 5 CSRRW *) FixedCSRReadResult.FixedCSRReadResult.gpr FixedCSRCommon.FixedCSRCommon.RW;
 (* 6 REMUW *) RFDivideUnsignedWord.output RFDivideUnsignedWord.REMUW;
 (* 7 REMW *) RFSignedWord.output RFSignedWord.REMW;
 (* 8 DIVUW *) RFDivideUnsignedWord.output RFDivideUnsignedWord.DIVUW;
 (* 9 DIVW *) RFSignedWord.output RFSignedWord.DIVW;
 (* 10 MULW *) RFMulMore.output RFMulMore.MULW;
 (* 11 REMU *) RFDivideUnsigned.output RFDivideUnsigned.REMU;
 (* 12 REM *) RFSignedREM.output tt;
 (* 13 DIVU *) RFDivideUnsigned.output RFDivideUnsigned.DIVU;
 (* 14 DIV *) RFSignedDIV.output tt;
 (* 15 MULHU *) binary 0;
 (* 16 MULHSU *) RFMulMore.output RFMulMore.MULHSU;
 (* 17 MULH *) RFMulMore.output RFMulMore.MULH;
 (* 18 MUL *) binary 1;
 (* 19 C.SUBW *) RFALUWord.output RFALUWord.CSUBW;
 (* 20 C.ADDW *) RFALUWord.output RFALUWord.CADDW;
 (* 21 C.ADDIW *) RFALUWord.output RFALUWord.CADDIW;
 (* 22 C.LD *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.CLD);
 (* 23 C.LDSP *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.CLDSP);
 (* 24 C.SUB *) binary 2;
 (* 25 C.XOR *) binary 3;
 (* 26 C.OR *) binary 4;
 (* 27 C.AND *) binary 5;
 (* 28 C.ADD *) binary 6;
 (* 29 C.MV *) RFUpper.output RFUpper.CMV;
 (* 30 C.ANDI *) binary 7;
 (* 31 C.SRAI *) RFShift.output RFShift.CSRAI;
 (* 32 C.SRLI *) RFShift.output RFShift.CSRLI;
 (* 33 C.SLLI *) RFShift.output RFShift.CSLLI;
 (* 34 C.ADDI4SPN *) binary 8;
 (* 35 C.ADDI16SP *) binary 9;
 (* 36 C.ADDI *) binary 10;
 (* 37 C.LUI *) 55970%num;
 (* 38 C.LI *) RFUpper.output RFUpper.CLI;
 (* 39 C.JALR *) RFLink.output RFLink.ShortB;
 (* 40 C.JAL *) RFLink.output RFLink.ShortA;
 (* 41 C.LW *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.CLW);
 (* 42 C.LWSP *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.CLWSP);
 (* 43 SRAW *) RFALUWord.output RFALUWord.SRAW;
 (* 44 SRLW *) RFALUWord.output RFALUWord.SRLW;
 (* 45 SLLW *) RFALUWord.output RFALUWord.SLLW;
 (* 46 SUBW *) RFALUWord.output RFALUWord.SUBW;
 (* 47 ADDW *) RFALUWord.output RFALUWord.ADDW;
 (* 48 SRAIW *) RFALUWord.output RFALUWord.SRAIW;
 (* 49 SRLIW *) RFALUWord.output RFALUWord.SRLIW;
 (* 50 SLLIW *) RFALUWord.output RFALUWord.SLLIW;
 (* 51 ADDIW *) RFALUWord.output RFALUWord.ADDIW;
 (* 52 LD *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LD);
 (* 53 LWU *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LWU);
 (* 54 AND *) binary 11;
 (* 55 OR *) binary 12;
 (* 56 SRA *) RFShift.output RFShift.SRA;
 (* 57 SRL *) RFShift.output RFShift.SRL;
 (* 58 XOR *) binary 13;
 (* 59 SLTU *) RFCompare.output RFCompare.SLTU;
 (* 60 SLT *) RFCompare.output RFCompare.SLT;
 (* 61 SLL *) RFShift.output RFShift.SLL;
 (* 62 SUB *) binary 14;
 (* 63 ADD *) binary 15;
 (* 64 SRAI *) RFShift.output RFShift.SRAI;
 (* 65 SRLI *) RFShift.output RFShift.SRLI;
 (* 66 SLLI *) RFShift.output RFShift.SLLI;
 (* 67 ANDI *) binary 16;
 (* 68 ORI *) binary 17;
 (* 69 XORI *) binary 18;
 (* 70 SLTIU *) RFCompare.output RFCompare.SLTIU;
 (* 71 SLTI *) RFCompare.output RFCompare.SLTI;
 (* 72 ADDI *) binary 19;
 (* 73 LHU *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LHU);
 (* 74 LBU *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LBU);
 (* 75 LW *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LW);
 (* 76 LH *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LH);
 (* 77 LB *) ReferenceLoads.output (RFLoadISAName.correct_reference_op ReferenceLoads.LB);
 (* 78 JALR *) RFLink.output RFLink.JALR;
 (* 79 JAL *) RFLink.output RFLink.JAL;
 (* 80 AUIPC *) RFUpper.output RFUpper.AUIPC;
 (* 81 LUI *) RFUpper.output RFUpper.LUI].
Lemma order: map row_data writes=targets.
Proof. reflexivity. Qed.
Lemma cardinal: size targets=82 /\ uniq targets.
Proof. split;vm_compute;reflexivity. Qed.
Lemma projected cfg st rs x: RFEffect.winner cfg st rs=Some x -> List.In x (map row_data rs).
Proof.
 elim:rs=>[|r rs IH];first discriminate.
 cbn [RFEffect.winner map]. case:(row_active cfg st r).
 - move=> Eq. by left;exact (Some_inj Eq).
 - move=> H. right. exact (IH H).
Qed.
Theorem covered e st x : RFLocalStep.selected e st=Some x -> List.In x targets.
Proof.
 unfold RFLocalStep.selected. case:(is_zero _);first discriminate.
 rewrite -order. exact (projected _ _ _ _).
Qed.
Print Assumptions covered.
Print Assumptions cardinal.
End RFJointInventory.
