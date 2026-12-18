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
From NutFixed Require Import CSRPortValueIntent CSRPortDeniedValue CSRPortIRQRoute CSRPortWritePolicy CSRPortOpcode.
Module CSRPortValueRoute.
Import CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortALU.CSRPortALU CSRPortValueInstructions
 CSRPortWindow.CSRPortWindow CSRPortValuePolicy CSRPortDeniedValue.CSRPortDeniedValue.
Module W:=CSRPortWritePolicy.CSRPortWritePolicy.
Module O:=CSRPortOpcode.CSRPortOpcode.
Definition slot s n r (base:option command) :=
 if W.hit s n then Some (Software r) else base.
Lemma step_RW s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RW (opcode (Store.acc 19145%num s))) (branch (active s 30666%num) (branch (active s 30706%num) cmd prev) prev) prev =
 (if O.same O.RW f then if W.permit O.RW s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RW f);case:(active s 30666%num);case:(active s 30706%num).
Qed.
Lemma step_RS s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RS (opcode (Store.acc 19145%num s))) (branch (active s 28500%num) (branch (active s 28538%num) (branch (active s 28545%num) cmd prev) prev) prev) prev =
 (if O.same O.RS f then if W.permit O.RS s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RS f);case:(active s 28500%num);case:(active s 28538%num);case:(active s 28545%num).
Qed.
Lemma step_RC s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RC (opcode (Store.acc 19145%num s))) (branch (active s 26329%num) (branch (active s 26368%num) (branch (active s 26375%num) cmd prev) prev) prev) prev =
 (if O.same O.RC f then if W.permit O.RC s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RC f);case:(active s 26329%num);case:(active s 26368%num);case:(active s 26375%num).
Qed.
Lemma step_RWI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RWI (opcode (Store.acc 19145%num s))) (branch (active s 24129%num) (branch (active s 24168%num) cmd prev) prev) prev =
 (if O.same O.RWI f then if W.permit O.RWI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RWI f);case:(active s 24129%num);case:(active s 24168%num).
Qed.
Lemma step_RSI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RSI (opcode (Store.acc 19145%num s))) (branch (active s 21965%num) (branch (active s 22003%num) (branch (active s 22008%num) cmd prev) prev) prev) prev =
 (if O.same O.RSI f then if W.permit O.RSI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RSI f);case:(active s 21965%num);case:(active s 22003%num);case:(active s 22008%num).
Qed.
Lemma step_RCI s f cmd prev : opcode (Store.acc 19145%num s) = O.literal32 f ->
 branch (O.group O.RCI (opcode (Store.acc 19145%num s))) (branch (active s 19631%num) (branch (active s 19670%num) (branch (active s 19676%num) cmd prev) prev) prev) prev =
 (if O.same O.RCI f then if W.permit O.RCI s then cmd else prev else prev).
Proof.
 move=> Code. rewrite Code O.onehot. cbn [W.permit].
 by case:(O.same O.RCI f);case:(active s 19631%num);case:(active s 19670%num);case:(active s 19676%num).
Qed.
Lemma stval_ref s f : opcode (Store.acc 19145%num s)=O.literal32 f ->
 stval_reference s = stval_rest s (if W.permit f s then slot s 323 (O.drive f s) None else None).
Proof.
 move=> Code.
 have Hsource_31012:(source_31012 s) = (if O.same O.RW f then if W.permit O.RW s then (slot s 323 (O.drive O.RW s) None) else None else None) := step_RW s f (slot s 323 (O.drive O.RW s) None) None Code.
 have Hsource_31006:(source_31006 s) = (if O.same O.RS f then if W.permit O.RS s then (slot s 323 (O.drive O.RS s) (source_31012 s)) else (source_31012 s) else (source_31012 s)) := step_RS s f (slot s 323 (O.drive O.RS s) (source_31012 s)) (source_31012 s) Code.
 have Hsource_31001:(source_31001 s) = (if O.same O.RC f then if W.permit O.RC s then (slot s 323 (O.drive O.RC s) (source_31006 s)) else (source_31006 s) else (source_31006 s)) := step_RC s f (slot s 323 (O.drive O.RC s) (source_31006 s)) (source_31006 s) Code.
 have Hsource_30995:(source_30995 s) = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 323 (O.drive O.RWI s) (source_31001 s)) else (source_31001 s) else (source_31001 s)) := step_RWI s f (slot s 323 (O.drive O.RWI s) (source_31001 s)) (source_31001 s) Code.
 have Hsource_30989:(source_30989 s) = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 323 (O.drive O.RSI s) (source_30995 s)) else (source_30995 s) else (source_30995 s)) := step_RSI s f (slot s 323 (O.drive O.RSI s) (source_30995 s)) (source_30995 s) Code.
 have Hsource_30983:(source_30983 s) = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 323 (O.drive O.RCI s) (source_30989 s)) else (source_30989 s) else (source_30989 s)) := step_RCI s f (slot s 323 (O.drive O.RCI s) (source_30989 s)) (source_30989 s) Code.
 change (stval_rest s (source_30983 s) = stval_rest s (if W.permit f s then slot s 323 (O.drive f s) None else None)).
 rewrite Hsource_30983 Hsource_30989 Hsource_30995 Hsource_31001 Hsource_31006 Hsource_31012. destruct f;reflexivity.
Qed.
Definition stval_arbitration (s:Store.t) (base:option command) :=
 if reset s then None else (choose s (77895%num) (choose s (77999%num) (choose s (78022%num) (Some (Fault (zeros 64))) (choose s (78833%num) (choose s (78850%num) base (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) base)) (choose s (78833%num) (choose s (78850%num) base (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) base)) (choose s (78833%num) (choose s (78850%num) base (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) base)).
Lemma stval_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 stval_issue x = stval_arbitration x (if active x 79019%num then slot y 323 (ex_request x) None else None).
Proof.
 move=> Width Len Same.
 change (stval_arbitration x (if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 9 323 then Some (Software (ex_request x)) else None) =
  stval_arbitration x (if active x 79019%num then slot y 323 (ex_request x) None else None)).
 rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select x y 9 323 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 79019%num).
Qed.
Print Assumptions stval_ref.
Print Assumptions stval_dut.
Lemma mtval_ref s f : opcode (Store.acc 19145%num s)=O.literal32 f ->
 mtval_reference s = mtval_rest s (if W.permit f s then slot s 835 (O.drive f s) (source_41194 s) else (source_41194 s)).
Proof.
 move=> Code.
 have Hsource_41188:(source_41188 s) = (if O.same O.RW f then if W.permit O.RW s then (slot s 835 (O.drive O.RW s) (source_41194 s)) else (source_41194 s) else (source_41194 s)) := step_RW s f (slot s 835 (O.drive O.RW s) (source_41194 s)) (source_41194 s) Code.
 have Hsource_41182:(source_41182 s) = (if O.same O.RS f then if W.permit O.RS s then (slot s 835 (O.drive O.RS s) (source_41188 s)) else (source_41188 s) else (source_41188 s)) := step_RS s f (slot s 835 (O.drive O.RS s) (source_41188 s)) (source_41188 s) Code.
 have Hsource_41177:(source_41177 s) = (if O.same O.RC f then if W.permit O.RC s then (slot s 835 (O.drive O.RC s) (source_41182 s)) else (source_41182 s) else (source_41182 s)) := step_RC s f (slot s 835 (O.drive O.RC s) (source_41182 s)) (source_41182 s) Code.
 have Hsource_41171:(source_41171 s) = (if O.same O.RWI f then if W.permit O.RWI s then (slot s 835 (O.drive O.RWI s) (source_41177 s)) else (source_41177 s) else (source_41177 s)) := step_RWI s f (slot s 835 (O.drive O.RWI s) (source_41177 s)) (source_41177 s) Code.
 have Hsource_41165:(source_41165 s) = (if O.same O.RSI f then if W.permit O.RSI s then (slot s 835 (O.drive O.RSI s) (source_41171 s)) else (source_41171 s) else (source_41171 s)) := step_RSI s f (slot s 835 (O.drive O.RSI s) (source_41171 s)) (source_41171 s) Code.
 have Hsource_41125:(source_41125 s) = (if O.same O.RCI f then if W.permit O.RCI s then (slot s 835 (O.drive O.RCI s) (source_41165 s)) else (source_41165 s) else (source_41165 s)) := step_RCI s f (slot s 835 (O.drive O.RCI s) (source_41165 s)) (source_41165 s) Code.
 change (mtval_rest s (source_41125 s) = mtval_rest s (if W.permit f s then slot s 835 (O.drive f s) (source_41194 s) else (source_41194 s))).
 rewrite Hsource_41125 Hsource_41165 Hsource_41171 Hsource_41177 Hsource_41182 Hsource_41188. destruct f;reflexivity.
Qed.
Definition mtval_arbitration (s:Store.t) (base:option command) :=
 if reset s then None else (choose s (77895%num) (choose s (77999%num) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) base) base)) (choose s (78022%num) (Some (Fault (zeros 64))) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) base) base)))) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) base) base))).
Lemma mtval_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 mtval_issue x = mtval_arbitration x (if active x 79019%num then slot y 835 (ex_request x) None else None).
Proof.
 move=> Width Len Same.
 change (mtval_arbitration x (if CSRPortIRQRoute.CSRPortIRQRoute.strobe x 10 835 then Some (Software (ex_request x)) else None) =
  mtval_arbitration x (if active x 79019%num then slot y 835 (ex_request x) None else None)).
 rewrite (CSRPortIRQRoute.CSRPortIRQRoute.select x y 10 835 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 79019%num).
Qed.
Print Assumptions mtval_ref.
Print Assumptions mtval_dut.
End CSRPortValueRoute.
