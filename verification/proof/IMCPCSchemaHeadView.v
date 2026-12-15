From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCCaptureControlFacts IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointSchema.
Module IMCPCSchemaHeadView.

Import NutProof.IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.



















Import NutProof.IMCPCJointSchema.IMCPCJointSchema.
Definition view_of choices initial whole current proof_origin(state:joint choices initial whole current proof_origin):
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.view choices initial whole current.
Proof.
 refine({|NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected:=expected _ _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.last_retired:=last_retired _ _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.actual_effect_replay:=actual_effect_replay _ _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.expected_reference:=expected_reference _ _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.cells:=cells _ _ _ _ _ state;
 NutProof.IMCPCJointHeadInterface.IMCPCJointHeadInterface.writeback_source:=writeback_source _ _ _ _ _ state|}).
 move=>Reset c rest Cells.
 have Chain:=captured_pc_chain _ _ _ _ _ state Reset.
 rewrite Cells /= in Chain. have[First _]:=Chain.
 destruct First as[Good|[cause[Member[Bad Explains]]]];first by left.
 right. exists cause. exact(conj Member Bad).
Defined.
Print Assumptions view_of.
End IMCPCSchemaHeadView.
