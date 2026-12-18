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
From NutFixed Require Import CSRPortValueCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import CSRPortValuePorts CSRPortValueMasks CSRPortValuePolicy.
From NutFixed Require Import CSRPortValueIntent CSRPortInvalidForms CSRPortOpcode.
Module CSRPortDeniedValue.
Import CSRPortValueIntent.CSRPortValueInstructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueMasks CSRPortWindow.CSRPortWindow CSRPortValuePorts CSRPortValuePolicy.
Module Invalid:=CSRPortInvalidForms.CSRPortInvalidForms.
Module Op:=CSRPortOpcode.CSRPortOpcode.
Definition stval_rest (s:Store.t) (base:option command) : option command :=
 let source_30986 := branch (active s (19455%num)) (source_30988 s) base in
 let source_30985 := branch (active s (19449%num)) (source_30987 s) source_30986 in
 let source_30984 := branch (active s (19320%num)) source_30985 base in
 let source_30982 := branch (active s (19315%num)) source_30984 base in
 let source_30981 := branch (active s (11610%num)) source_30982 None in
 source_30981.
Theorem stval s : Invalid.disabled s -> stval_reference s = stval_rest s None.
Proof.
 move=> D.
 have Hsource_31012: (source_31012 s) = None := Invalid.skip s D Op.RW (source_31019 s) None.
 have Hsource_31006: (source_31006 s) = (source_31012 s) := Invalid.skip s D Op.RS (source_31014 s) (source_31012 s).
 have Hsource_31001: (source_31001 s) = (source_31006 s) := Invalid.skip s D Op.RC (source_31008 s) (source_31006 s).
 have Hsource_30995: (source_30995 s) = (source_31001 s) := Invalid.skip s D Op.RWI (source_31003 s) (source_31001 s).
 have Hsource_30989: (source_30989 s) = (source_30995 s) := Invalid.skip s D Op.RSI (source_30997 s) (source_30995 s).
 have Hsource_30983: (source_30983 s) = (source_30989 s) := Invalid.skip s D Op.RCI (source_30991 s) (source_30989 s).
 change (stval_rest s (source_30983 s) = stval_rest s None).
 rewrite Hsource_30983 Hsource_30989 Hsource_30995 Hsource_31001 Hsource_31006 Hsource_31012.
 reflexivity.
Qed.
Print Assumptions stval.
Definition mtval_rest (s:Store.t) (base:option command) : option command :=
 let source_41152 := branch (active s (41154%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) in
 let source_41150 := branch (active s (41153%num)) (Some (Fault (Store.acc (13837%num) s))) source_41152 in
 let source_41147 := branch (active s (41151%num)) (Some (Fault (zeros 64))) source_41150 in
 let source_41145 := branch (active s (41149%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) source_41147 in
 let source_41129 := branch (active s (41146%num)) (Some (Fault (zeros 64))) source_41145 in
 let source_41138 := branch (active s (41140%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) in
 let source_41136 := branch (active s (41139%num)) (Some (Fault (Store.acc (13837%num) s))) source_41138 in
 let source_41133 := branch (active s (41137%num)) (Some (Fault (zeros 64))) source_41136 in
 let source_41131 := branch (active s (41135%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) source_41133 in
 let source_41130 := branch (active s (41132%num)) (Some (Fault (zeros 64))) source_41131 in
 let source_41128 := branch (active s (19334%num)) source_41130 base in
 let source_41127 := branch (active s (19328%num)) source_41129 source_41128 in
 let source_41126 := branch (active s (19320%num)) base source_41127 in
 let source_41124 := branch (active s (19315%num)) source_41126 base in
 let source_41123 := branch (active s (11610%num)) source_41124 None in
 source_41123.
Theorem mtval s : Invalid.disabled s -> mtval_reference s = mtval_rest s (source_41194 s).
Proof.
 move=> D.
 have Hsource_41188: (source_41188 s) = (source_41194 s) := Invalid.skip s D Op.RW (source_41196 s) (source_41194 s).
 have Hsource_41182: (source_41182 s) = (source_41188 s) := Invalid.skip s D Op.RS (source_41190 s) (source_41188 s).
 have Hsource_41177: (source_41177 s) = (source_41182 s) := Invalid.skip s D Op.RC (source_41184 s) (source_41182 s).
 have Hsource_41171: (source_41171 s) = (source_41177 s) := Invalid.skip s D Op.RWI (source_41179 s) (source_41177 s).
 have Hsource_41165: (source_41165 s) = (source_41171 s) := Invalid.skip s D Op.RSI (source_41173 s) (source_41171 s).
 have Hsource_41125: (source_41125 s) = (source_41165 s) := Invalid.skip s D Op.RCI (source_41167 s) (source_41165 s).
 change (mtval_rest s (source_41125 s) = mtval_rest s (source_41194 s)).
 rewrite Hsource_41125 Hsource_41165 Hsource_41171 Hsource_41177 Hsource_41182 Hsource_41188.
 reflexivity.
Qed.
Print Assumptions mtval.
End CSRPortDeniedValue.
