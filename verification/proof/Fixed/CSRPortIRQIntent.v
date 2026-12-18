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
Module CSRPortIRQInstructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQMasks CSRPortWindow.CSRPortWindow CSRPortIRQPorts CSRPortIRQPolicy.

Definition satp_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 384))))) then Some (Access Satp (ex_request s)) else None).
Definition satp_reference (s:Store.t) : option command :=
 let e30939 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None in
 let e30938 := branch (active s (30706%num)) e30939 None in
 let e30937 := branch (active s (30666%num)) e30938 None in
 let e30931 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None in
 let e30935 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931 in
 let e30934 := branch (active s (28545%num)) e30935 e30931 in
 let e30933 := branch (active s (28538%num)) e30934 e30931 in
 let e30932 := branch (active s (28500%num)) e30933 e30931 in
 let e30925 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931 in
 let e30929 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925 in
 let e30928 := branch (active s (26375%num)) e30929 e30925 in
 let e30927 := branch (active s (26368%num)) e30928 e30925 in
 let e30926 := branch (active s (26329%num)) e30927 e30925 in
 let e30920 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925 in
 let e30923 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920 in
 let e30922 := branch (active s (24168%num)) e30923 e30920 in
 let e30921 := branch (active s (24129%num)) e30922 e30920 in
 let e30914 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920 in
 let e30918 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914 in
 let e30917 := branch (active s (22008%num)) e30918 e30914 in
 let e30916 := branch (active s (22003%num)) e30917 e30914 in
 let e30915 := branch (active s (21965%num)) e30916 e30914 in
 let e30908 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914 in
 let e30912 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908 in
 let e30911 := branch (active s (19676%num)) e30912 e30908 in
 let e30910 := branch (active s (19670%num)) e30911 e30908 in
 let e30909 := branch (active s (19631%num)) e30910 e30908 in
 let e30907 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908 in
 let e30906 := branch (active s (11610%num)) e30907 None in
 e30906.
Lemma satp_projection s : operands s -> satp_effects s ->
 option_map (candidate (Store.acc (76565%num) s)) (satp_issue s) = issue s satp_port /\
 option_map (reference (Store.acc (21029%num) s)) (satp_reference s) = satp_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M30913 [M30919 [M30924 [M30930 [M30936 [M30967 [M79222 [C19693 [C22025 [C24187 [C26392 [C28562 [C30905 [G79223 Wide]]]]]]]]]]]]]].
 split.
 - unfold issue,satp_issue,satp_port,choose,active.
   case: (reset s); first reflexivity.
   rewrite G79223 M79222 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 384))))); reflexivity.
 - have H21029 : option_map (reference (Store.acc (21029%num) s)) None = None by reflexivity.
   have H30913 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op5 s))) = Some (Store.acc (30913%num) s) by rewrite M30913 R5.
   have H30919 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op4 s))) = Some (Store.acc (30919%num) s) by rewrite M30919 R4.
   have H30924 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op3 s))) = Some (Store.acc (30924%num) s) by rewrite M30924 R3.
   have H30930 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op2 s))) = Some (Store.acc (30930%num) s) by rewrite M30930 R2.
   have H30936 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op1 s))) = Some (Store.acc (30936%num) s) by rewrite M30936 R1.
   have H30967 : option_map (reference (Store.acc (21029%num) s)) (Some (Access Satp (op0 s))) = Some (Store.acc (30967%num) s) by rewrite M30967 R0.
   have G30905 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (30905%num) by rewrite /active C30905.
   pose e30939 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None.
   pose a30939 := choose s (30905%num) (Some (Store.acc (30967%num) s)) None.
   have H30939 : option_map (reference (Store.acc (21029%num) s)) e30939 = a30939 := route (reference (Store.acc (21029%num) s)) s (30905%num) _ (Some (Access Satp (op0 s))) None (Some (Store.acc (30967%num) s)) None G30905 H30967 H21029.
   pose e30938 := branch (active s (30706%num)) e30939 None.
   pose a30938 := choose s (30706%num) a30939 None.
   have H30938 : option_map (reference (Store.acc (21029%num) s)) e30938 = a30938 := route (reference (Store.acc (21029%num) s)) s (30706%num) (active s (30706%num)) e30939 None a30939 None Logic.eq_refl H30939 H21029.
   pose e30937 := branch (active s (30666%num)) e30938 None.
   pose a30937 := choose s (30666%num) a30938 None.
   have H30937 : option_map (reference (Store.acc (21029%num) s)) e30937 = a30937 := route (reference (Store.acc (21029%num) s)) s (30666%num) (active s (30666%num)) e30938 None a30938 None Logic.eq_refl H30938 H21029.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e30931 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None.
   pose a30931 := choose s (30588%num) a30937 None.
   have H30931 : option_map (reference (Store.acc (21029%num) s)) e30931 = a30931 := route (reference (Store.acc (21029%num) s)) s (30588%num) _ e30937 None a30937 None G30588 H30937 H21029.
   have G28562 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (28562%num) by rewrite /active C28562.
   pose e30935 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931.
   pose a30935 := choose s (28562%num) (Some (Store.acc (30936%num) s)) a30931.
   have H30935 : option_map (reference (Store.acc (21029%num) s)) e30935 = a30935 := route (reference (Store.acc (21029%num) s)) s (28562%num) _ (Some (Access Satp (op1 s))) e30931 (Some (Store.acc (30936%num) s)) a30931 G28562 H30936 H30931.
   pose e30934 := branch (active s (28545%num)) e30935 e30931.
   pose a30934 := choose s (28545%num) a30935 a30931.
   have H30934 : option_map (reference (Store.acc (21029%num) s)) e30934 = a30934 := route (reference (Store.acc (21029%num) s)) s (28545%num) (active s (28545%num)) e30935 e30931 a30935 a30931 Logic.eq_refl H30935 H30931.
   pose e30933 := branch (active s (28538%num)) e30934 e30931.
   pose a30933 := choose s (28538%num) a30934 a30931.
   have H30933 : option_map (reference (Store.acc (21029%num) s)) e30933 = a30933 := route (reference (Store.acc (21029%num) s)) s (28538%num) (active s (28538%num)) e30934 e30931 a30934 a30931 Logic.eq_refl H30934 H30931.
   pose e30932 := branch (active s (28500%num)) e30933 e30931.
   pose a30932 := choose s (28500%num) a30933 a30931.
   have H30932 : option_map (reference (Store.acc (21029%num) s)) e30932 = a30932 := route (reference (Store.acc (21029%num) s)) s (28500%num) (active s (28500%num)) e30933 e30931 a30933 a30931 Logic.eq_refl H30933 H30931.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e30925 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931.
   pose a30925 := choose s (28418%num) a30932 a30931.
   have H30925 : option_map (reference (Store.acc (21029%num) s)) e30925 = a30925 := route (reference (Store.acc (21029%num) s)) s (28418%num) _ e30932 e30931 a30932 a30931 G28418 H30932 H30931.
   have G26392 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (26392%num) by rewrite /active C26392.
   pose e30929 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925.
   pose a30929 := choose s (26392%num) (Some (Store.acc (30930%num) s)) a30925.
   have H30929 : option_map (reference (Store.acc (21029%num) s)) e30929 = a30929 := route (reference (Store.acc (21029%num) s)) s (26392%num) _ (Some (Access Satp (op2 s))) e30925 (Some (Store.acc (30930%num) s)) a30925 G26392 H30930 H30925.
   pose e30928 := branch (active s (26375%num)) e30929 e30925.
   pose a30928 := choose s (26375%num) a30929 a30925.
   have H30928 : option_map (reference (Store.acc (21029%num) s)) e30928 = a30928 := route (reference (Store.acc (21029%num) s)) s (26375%num) (active s (26375%num)) e30929 e30925 a30929 a30925 Logic.eq_refl H30929 H30925.
   pose e30927 := branch (active s (26368%num)) e30928 e30925.
   pose a30927 := choose s (26368%num) a30928 a30925.
   have H30927 : option_map (reference (Store.acc (21029%num) s)) e30927 = a30927 := route (reference (Store.acc (21029%num) s)) s (26368%num) (active s (26368%num)) e30928 e30925 a30928 a30925 Logic.eq_refl H30928 H30925.
   pose e30926 := branch (active s (26329%num)) e30927 e30925.
   pose a30926 := choose s (26329%num) a30927 a30925.
   have H30926 : option_map (reference (Store.acc (21029%num) s)) e30926 = a30926 := route (reference (Store.acc (21029%num) s)) s (26329%num) (active s (26329%num)) e30927 e30925 a30927 a30925 Logic.eq_refl H30927 H30925.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e30920 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925.
   pose a30920 := choose s (26247%num) a30926 a30925.
   have H30920 : option_map (reference (Store.acc (21029%num) s)) e30920 = a30920 := route (reference (Store.acc (21029%num) s)) s (26247%num) _ e30926 e30925 a30926 a30925 G26247 H30926 H30925.
   have G24187 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (24187%num) by rewrite /active C24187.
   pose e30923 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920.
   pose a30923 := choose s (24187%num) (Some (Store.acc (30924%num) s)) a30920.
   have H30923 : option_map (reference (Store.acc (21029%num) s)) e30923 = a30923 := route (reference (Store.acc (21029%num) s)) s (24187%num) _ (Some (Access Satp (op3 s))) e30920 (Some (Store.acc (30924%num) s)) a30920 G24187 H30924 H30920.
   pose e30922 := branch (active s (24168%num)) e30923 e30920.
   pose a30922 := choose s (24168%num) a30923 a30920.
   have H30922 : option_map (reference (Store.acc (21029%num) s)) e30922 = a30922 := route (reference (Store.acc (21029%num) s)) s (24168%num) (active s (24168%num)) e30923 e30920 a30923 a30920 Logic.eq_refl H30923 H30920.
   pose e30921 := branch (active s (24129%num)) e30922 e30920.
   pose a30921 := choose s (24129%num) a30922 a30920.
   have H30921 : option_map (reference (Store.acc (21029%num) s)) e30921 = a30921 := route (reference (Store.acc (21029%num) s)) s (24129%num) (active s (24129%num)) e30922 e30920 a30922 a30920 Logic.eq_refl H30922 H30920.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e30914 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920.
   pose a30914 := choose s (24051%num) a30921 a30920.
   have H30914 : option_map (reference (Store.acc (21029%num) s)) e30914 = a30914 := route (reference (Store.acc (21029%num) s)) s (24051%num) _ e30921 e30920 a30921 a30920 G24051 H30921 H30920.
   have G22025 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (22025%num) by rewrite /active C22025.
   pose e30918 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914.
   pose a30918 := choose s (22025%num) (Some (Store.acc (30919%num) s)) a30914.
   have H30918 : option_map (reference (Store.acc (21029%num) s)) e30918 = a30918 := route (reference (Store.acc (21029%num) s)) s (22025%num) _ (Some (Access Satp (op4 s))) e30914 (Some (Store.acc (30919%num) s)) a30914 G22025 H30919 H30914.
   pose e30917 := branch (active s (22008%num)) e30918 e30914.
   pose a30917 := choose s (22008%num) a30918 a30914.
   have H30917 : option_map (reference (Store.acc (21029%num) s)) e30917 = a30917 := route (reference (Store.acc (21029%num) s)) s (22008%num) (active s (22008%num)) e30918 e30914 a30918 a30914 Logic.eq_refl H30918 H30914.
   pose e30916 := branch (active s (22003%num)) e30917 e30914.
   pose a30916 := choose s (22003%num) a30917 a30914.
   have H30916 : option_map (reference (Store.acc (21029%num) s)) e30916 = a30916 := route (reference (Store.acc (21029%num) s)) s (22003%num) (active s (22003%num)) e30917 e30914 a30917 a30914 Logic.eq_refl H30917 H30914.
   pose e30915 := branch (active s (21965%num)) e30916 e30914.
   pose a30915 := choose s (21965%num) a30916 a30914.
   have H30915 : option_map (reference (Store.acc (21029%num) s)) e30915 = a30915 := route (reference (Store.acc (21029%num) s)) s (21965%num) (active s (21965%num)) e30916 e30914 a30916 a30914 Logic.eq_refl H30916 H30914.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e30908 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914.
   pose a30908 := choose s (21887%num) a30915 a30914.
   have H30908 : option_map (reference (Store.acc (21029%num) s)) e30908 = a30908 := route (reference (Store.acc (21029%num) s)) s (21887%num) _ e30915 e30914 a30915 a30914 G21887 H30915 H30914.
   have G19693 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) = active s (19693%num) by rewrite /active C19693.
   pose e30912 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908.
   pose a30912 := choose s (19693%num) (Some (Store.acc (30913%num) s)) a30908.
   have H30912 : option_map (reference (Store.acc (21029%num) s)) e30912 = a30912 := route (reference (Store.acc (21029%num) s)) s (19693%num) _ (Some (Access Satp (op5 s))) e30908 (Some (Store.acc (30913%num) s)) a30908 G19693 H30913 H30908.
   pose e30911 := branch (active s (19676%num)) e30912 e30908.
   pose a30911 := choose s (19676%num) a30912 a30908.
   have H30911 : option_map (reference (Store.acc (21029%num) s)) e30911 = a30911 := route (reference (Store.acc (21029%num) s)) s (19676%num) (active s (19676%num)) e30912 e30908 a30912 a30908 Logic.eq_refl H30912 H30908.
   pose e30910 := branch (active s (19670%num)) e30911 e30908.
   pose a30910 := choose s (19670%num) a30911 a30908.
   have H30910 : option_map (reference (Store.acc (21029%num) s)) e30910 = a30910 := route (reference (Store.acc (21029%num) s)) s (19670%num) (active s (19670%num)) e30911 e30908 a30911 a30908 Logic.eq_refl H30911 H30908.
   pose e30909 := branch (active s (19631%num)) e30910 e30908.
   pose a30909 := choose s (19631%num) a30910 a30908.
   have H30909 : option_map (reference (Store.acc (21029%num) s)) e30909 = a30909 := route (reference (Store.acc (21029%num) s)) s (19631%num) (active s (19631%num)) e30910 e30908 a30910 a30908 Logic.eq_refl H30910 H30908.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e30907 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908.
   pose a30907 := choose s (19553%num) a30909 a30908.
   have H30907 : option_map (reference (Store.acc (21029%num) s)) e30907 = a30907 := route (reference (Store.acc (21029%num) s)) s (19553%num) _ e30909 e30908 a30909 a30908 G19553 H30909 H30908.
   pose e30906 := branch (active s (11610%num)) e30907 None.
   pose a30906 := choose s (11610%num) a30907 None.
   have H30906 : option_map (reference (Store.acc (21029%num) s)) e30906 = a30906 := route (reference (Store.acc (21029%num) s)) s (11610%num) (active s (11610%num)) e30907 None a30907 None Logic.eq_refl H30907 H21029.
   exact H30906.
Qed.
Definition misa_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 769))))) then Some (Access Misa (ex_request s)) else None).
Definition misa_reference (s:Store.t) : option command :=
 let e41685 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op0 s))) None in
 let e41684 := branch (active s (30706%num)) e41685 None in
 let e41683 := branch (active s (30666%num)) e41684 None in
 let e41677 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41683 None in
 let e41681 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op1 s))) e41677 in
 let e41680 := branch (active s (28545%num)) e41681 e41677 in
 let e41679 := branch (active s (28538%num)) e41680 e41677 in
 let e41678 := branch (active s (28500%num)) e41679 e41677 in
 let e41671 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41678 e41677 in
 let e41675 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op2 s))) e41671 in
 let e41674 := branch (active s (26375%num)) e41675 e41671 in
 let e41673 := branch (active s (26368%num)) e41674 e41671 in
 let e41672 := branch (active s (26329%num)) e41673 e41671 in
 let e41666 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41672 e41671 in
 let e41669 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op3 s))) e41666 in
 let e41668 := branch (active s (24168%num)) e41669 e41666 in
 let e41667 := branch (active s (24129%num)) e41668 e41666 in
 let e41660 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41667 e41666 in
 let e41664 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op4 s))) e41660 in
 let e41663 := branch (active s (22008%num)) e41664 e41660 in
 let e41662 := branch (active s (22003%num)) e41663 e41660 in
 let e41661 := branch (active s (21965%num)) e41662 e41660 in
 let e41654 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41661 e41660 in
 let e41658 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op5 s))) e41654 in
 let e41657 := branch (active s (19676%num)) e41658 e41654 in
 let e41656 := branch (active s (19670%num)) e41657 e41654 in
 let e41655 := branch (active s (19631%num)) e41656 e41654 in
 let e41653 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41655 e41654 in
 let e41652 := branch (active s (11610%num)) e41653 None in
 e41652.
Lemma misa_projection s : operands s -> misa_effects s ->
 option_map (candidate (Store.acc (76609%num) s)) (misa_issue s) = issue s misa_port /\
 option_map (reference (Store.acc (20533%num) s)) (misa_reference s) = misa_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41659 [M41665 [M41670 [M41676 [M41682 [M41703 [M79105 [C20456 [C22788 [C24950 [C27155 [C29325 [C41651 [G79106 Wide]]]]]]]]]]]]]].
 split.
 - unfold issue,misa_issue,misa_port,choose,active.
   case: (reset s); first reflexivity.
   rewrite G79106 M79105 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 769))))); reflexivity.
 - have H20533 : option_map (reference (Store.acc (20533%num) s)) None = None by reflexivity.
   have H41659 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op5 s))) = Some (Store.acc (41659%num) s) by rewrite M41659 R5.
   have H41665 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op4 s))) = Some (Store.acc (41665%num) s) by rewrite M41665 R4.
   have H41670 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op3 s))) = Some (Store.acc (41670%num) s) by rewrite M41670 R3.
   have H41676 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op2 s))) = Some (Store.acc (41676%num) s) by rewrite M41676 R2.
   have H41682 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op1 s))) = Some (Store.acc (41682%num) s) by rewrite M41682 R1.
   have H41703 : option_map (reference (Store.acc (20533%num) s)) (Some (Access Misa (op0 s))) = Some (Store.acc (41703%num) s) by rewrite M41703 R0.
   have G41651 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (41651%num) by rewrite /active C41651.
   pose e41685 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op0 s))) None.
   pose a41685 := choose s (41651%num) (Some (Store.acc (41703%num) s)) None.
   have H41685 : option_map (reference (Store.acc (20533%num) s)) e41685 = a41685 := route (reference (Store.acc (20533%num) s)) s (41651%num) _ (Some (Access Misa (op0 s))) None (Some (Store.acc (41703%num) s)) None G41651 H41703 H20533.
   pose e41684 := branch (active s (30706%num)) e41685 None.
   pose a41684 := choose s (30706%num) a41685 None.
   have H41684 : option_map (reference (Store.acc (20533%num) s)) e41684 = a41684 := route (reference (Store.acc (20533%num) s)) s (30706%num) (active s (30706%num)) e41685 None a41685 None Logic.eq_refl H41685 H20533.
   pose e41683 := branch (active s (30666%num)) e41684 None.
   pose a41683 := choose s (30666%num) a41684 None.
   have H41683 : option_map (reference (Store.acc (20533%num) s)) e41683 = a41683 := route (reference (Store.acc (20533%num) s)) s (30666%num) (active s (30666%num)) e41684 None a41684 None Logic.eq_refl H41684 H20533.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41677 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41683 None.
   pose a41677 := choose s (30588%num) a41683 None.
   have H41677 : option_map (reference (Store.acc (20533%num) s)) e41677 = a41677 := route (reference (Store.acc (20533%num) s)) s (30588%num) _ e41683 None a41683 None G30588 H41683 H20533.
   have G29325 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (29325%num) by rewrite /active C29325.
   pose e41681 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op1 s))) e41677.
   pose a41681 := choose s (29325%num) (Some (Store.acc (41682%num) s)) a41677.
   have H41681 : option_map (reference (Store.acc (20533%num) s)) e41681 = a41681 := route (reference (Store.acc (20533%num) s)) s (29325%num) _ (Some (Access Misa (op1 s))) e41677 (Some (Store.acc (41682%num) s)) a41677 G29325 H41682 H41677.
   pose e41680 := branch (active s (28545%num)) e41681 e41677.
   pose a41680 := choose s (28545%num) a41681 a41677.
   have H41680 : option_map (reference (Store.acc (20533%num) s)) e41680 = a41680 := route (reference (Store.acc (20533%num) s)) s (28545%num) (active s (28545%num)) e41681 e41677 a41681 a41677 Logic.eq_refl H41681 H41677.
   pose e41679 := branch (active s (28538%num)) e41680 e41677.
   pose a41679 := choose s (28538%num) a41680 a41677.
   have H41679 : option_map (reference (Store.acc (20533%num) s)) e41679 = a41679 := route (reference (Store.acc (20533%num) s)) s (28538%num) (active s (28538%num)) e41680 e41677 a41680 a41677 Logic.eq_refl H41680 H41677.
   pose e41678 := branch (active s (28500%num)) e41679 e41677.
   pose a41678 := choose s (28500%num) a41679 a41677.
   have H41678 : option_map (reference (Store.acc (20533%num) s)) e41678 = a41678 := route (reference (Store.acc (20533%num) s)) s (28500%num) (active s (28500%num)) e41679 e41677 a41679 a41677 Logic.eq_refl H41679 H41677.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41671 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41678 e41677.
   pose a41671 := choose s (28418%num) a41678 a41677.
   have H41671 : option_map (reference (Store.acc (20533%num) s)) e41671 = a41671 := route (reference (Store.acc (20533%num) s)) s (28418%num) _ e41678 e41677 a41678 a41677 G28418 H41678 H41677.
   have G27155 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (27155%num) by rewrite /active C27155.
   pose e41675 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op2 s))) e41671.
   pose a41675 := choose s (27155%num) (Some (Store.acc (41676%num) s)) a41671.
   have H41675 : option_map (reference (Store.acc (20533%num) s)) e41675 = a41675 := route (reference (Store.acc (20533%num) s)) s (27155%num) _ (Some (Access Misa (op2 s))) e41671 (Some (Store.acc (41676%num) s)) a41671 G27155 H41676 H41671.
   pose e41674 := branch (active s (26375%num)) e41675 e41671.
   pose a41674 := choose s (26375%num) a41675 a41671.
   have H41674 : option_map (reference (Store.acc (20533%num) s)) e41674 = a41674 := route (reference (Store.acc (20533%num) s)) s (26375%num) (active s (26375%num)) e41675 e41671 a41675 a41671 Logic.eq_refl H41675 H41671.
   pose e41673 := branch (active s (26368%num)) e41674 e41671.
   pose a41673 := choose s (26368%num) a41674 a41671.
   have H41673 : option_map (reference (Store.acc (20533%num) s)) e41673 = a41673 := route (reference (Store.acc (20533%num) s)) s (26368%num) (active s (26368%num)) e41674 e41671 a41674 a41671 Logic.eq_refl H41674 H41671.
   pose e41672 := branch (active s (26329%num)) e41673 e41671.
   pose a41672 := choose s (26329%num) a41673 a41671.
   have H41672 : option_map (reference (Store.acc (20533%num) s)) e41672 = a41672 := route (reference (Store.acc (20533%num) s)) s (26329%num) (active s (26329%num)) e41673 e41671 a41673 a41671 Logic.eq_refl H41673 H41671.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41666 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41672 e41671.
   pose a41666 := choose s (26247%num) a41672 a41671.
   have H41666 : option_map (reference (Store.acc (20533%num) s)) e41666 = a41666 := route (reference (Store.acc (20533%num) s)) s (26247%num) _ e41672 e41671 a41672 a41671 G26247 H41672 H41671.
   have G24950 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (24950%num) by rewrite /active C24950.
   pose e41669 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op3 s))) e41666.
   pose a41669 := choose s (24950%num) (Some (Store.acc (41670%num) s)) a41666.
   have H41669 : option_map (reference (Store.acc (20533%num) s)) e41669 = a41669 := route (reference (Store.acc (20533%num) s)) s (24950%num) _ (Some (Access Misa (op3 s))) e41666 (Some (Store.acc (41670%num) s)) a41666 G24950 H41670 H41666.
   pose e41668 := branch (active s (24168%num)) e41669 e41666.
   pose a41668 := choose s (24168%num) a41669 a41666.
   have H41668 : option_map (reference (Store.acc (20533%num) s)) e41668 = a41668 := route (reference (Store.acc (20533%num) s)) s (24168%num) (active s (24168%num)) e41669 e41666 a41669 a41666 Logic.eq_refl H41669 H41666.
   pose e41667 := branch (active s (24129%num)) e41668 e41666.
   pose a41667 := choose s (24129%num) a41668 a41666.
   have H41667 : option_map (reference (Store.acc (20533%num) s)) e41667 = a41667 := route (reference (Store.acc (20533%num) s)) s (24129%num) (active s (24129%num)) e41668 e41666 a41668 a41666 Logic.eq_refl H41668 H41666.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41660 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41667 e41666.
   pose a41660 := choose s (24051%num) a41667 a41666.
   have H41660 : option_map (reference (Store.acc (20533%num) s)) e41660 = a41660 := route (reference (Store.acc (20533%num) s)) s (24051%num) _ e41667 e41666 a41667 a41666 G24051 H41667 H41666.
   have G22788 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (22788%num) by rewrite /active C22788.
   pose e41664 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op4 s))) e41660.
   pose a41664 := choose s (22788%num) (Some (Store.acc (41665%num) s)) a41660.
   have H41664 : option_map (reference (Store.acc (20533%num) s)) e41664 = a41664 := route (reference (Store.acc (20533%num) s)) s (22788%num) _ (Some (Access Misa (op4 s))) e41660 (Some (Store.acc (41665%num) s)) a41660 G22788 H41665 H41660.
   pose e41663 := branch (active s (22008%num)) e41664 e41660.
   pose a41663 := choose s (22008%num) a41664 a41660.
   have H41663 : option_map (reference (Store.acc (20533%num) s)) e41663 = a41663 := route (reference (Store.acc (20533%num) s)) s (22008%num) (active s (22008%num)) e41664 e41660 a41664 a41660 Logic.eq_refl H41664 H41660.
   pose e41662 := branch (active s (22003%num)) e41663 e41660.
   pose a41662 := choose s (22003%num) a41663 a41660.
   have H41662 : option_map (reference (Store.acc (20533%num) s)) e41662 = a41662 := route (reference (Store.acc (20533%num) s)) s (22003%num) (active s (22003%num)) e41663 e41660 a41663 a41660 Logic.eq_refl H41663 H41660.
   pose e41661 := branch (active s (21965%num)) e41662 e41660.
   pose a41661 := choose s (21965%num) a41662 a41660.
   have H41661 : option_map (reference (Store.acc (20533%num) s)) e41661 = a41661 := route (reference (Store.acc (20533%num) s)) s (21965%num) (active s (21965%num)) e41662 e41660 a41662 a41660 Logic.eq_refl H41662 H41660.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41654 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41661 e41660.
   pose a41654 := choose s (21887%num) a41661 a41660.
   have H41654 : option_map (reference (Store.acc (20533%num) s)) e41654 = a41654 := route (reference (Store.acc (20533%num) s)) s (21887%num) _ e41661 e41660 a41661 a41660 G21887 H41661 H41660.
   have G20456 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) = active s (20456%num) by rewrite /active C20456.
   pose e41658 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 769)))) (Some (Access Misa (op5 s))) e41654.
   pose a41658 := choose s (20456%num) (Some (Store.acc (41659%num) s)) a41654.
   have H41658 : option_map (reference (Store.acc (20533%num) s)) e41658 = a41658 := route (reference (Store.acc (20533%num) s)) s (20456%num) _ (Some (Access Misa (op5 s))) e41654 (Some (Store.acc (41659%num) s)) a41654 G20456 H41659 H41654.
   pose e41657 := branch (active s (19676%num)) e41658 e41654.
   pose a41657 := choose s (19676%num) a41658 a41654.
   have H41657 : option_map (reference (Store.acc (20533%num) s)) e41657 = a41657 := route (reference (Store.acc (20533%num) s)) s (19676%num) (active s (19676%num)) e41658 e41654 a41658 a41654 Logic.eq_refl H41658 H41654.
   pose e41656 := branch (active s (19670%num)) e41657 e41654.
   pose a41656 := choose s (19670%num) a41657 a41654.
   have H41656 : option_map (reference (Store.acc (20533%num) s)) e41656 = a41656 := route (reference (Store.acc (20533%num) s)) s (19670%num) (active s (19670%num)) e41657 e41654 a41657 a41654 Logic.eq_refl H41657 H41654.
   pose e41655 := branch (active s (19631%num)) e41656 e41654.
   pose a41655 := choose s (19631%num) a41656 a41654.
   have H41655 : option_map (reference (Store.acc (20533%num) s)) e41655 = a41655 := route (reference (Store.acc (20533%num) s)) s (19631%num) (active s (19631%num)) e41656 e41654 a41656 a41654 Logic.eq_refl H41656 H41654.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41653 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41655 e41654.
   pose a41653 := choose s (19553%num) a41655 a41654.
   have H41653 : option_map (reference (Store.acc (20533%num) s)) e41653 = a41653 := route (reference (Store.acc (20533%num) s)) s (19553%num) _ e41655 e41654 a41655 a41654 G19553 H41655 H41654.
   pose e41652 := branch (active s (11610%num)) e41653 None.
   pose a41652 := choose s (11610%num) a41653 None.
   have H41652 : option_map (reference (Store.acc (20533%num) s)) e41652 = a41652 := route (reference (Store.acc (20533%num) s)) s (11610%num) (active s (11610%num)) e41653 None a41653 None Logic.eq_refl H41653 H20533.
   exact H41652.
Qed.
Definition sie_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 772))))) then Some (Access MachineEnable (ex_request s)) else (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 260))))) then Some (Access Supervisor (ex_request s)) else None)).
Definition sie_reference (s:Store.t) : option command :=
 let e41594 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None in
 let e41593 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594 in
 let e41592 := branch (active s (30706%num)) e41593 None in
 let e41591 := branch (active s (30666%num)) e41592 None in
 let e41583 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None in
 let e41588 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583 in
 let e41587 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588 in
 let e41586 := branch (active s (28545%num)) e41587 e41583 in
 let e41585 := branch (active s (28538%num)) e41586 e41583 in
 let e41584 := branch (active s (28500%num)) e41585 e41583 in
 let e41575 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583 in
 let e41580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575 in
 let e41579 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580 in
 let e41578 := branch (active s (26375%num)) e41579 e41575 in
 let e41577 := branch (active s (26368%num)) e41578 e41575 in
 let e41576 := branch (active s (26329%num)) e41577 e41575 in
 let e41568 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575 in
 let e41572 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568 in
 let e41571 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572 in
 let e41570 := branch (active s (24168%num)) e41571 e41568 in
 let e41569 := branch (active s (24129%num)) e41570 e41568 in
 let e41560 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568 in
 let e41565 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560 in
 let e41564 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565 in
 let e41563 := branch (active s (22008%num)) e41564 e41560 in
 let e41562 := branch (active s (22003%num)) e41563 e41560 in
 let e41561 := branch (active s (21965%num)) e41562 e41560 in
 let e41552 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560 in
 let e41557 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552 in
 let e41556 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557 in
 let e41555 := branch (active s (19676%num)) e41556 e41552 in
 let e41554 := branch (active s (19670%num)) e41555 e41552 in
 let e41553 := branch (active s (19631%num)) e41554 e41552 in
 let e41551 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552 in
 let e41550 := branch (active s (11610%num)) e41551 None in
 e41550.
Lemma sie_projection s : operands s -> sie_effects s ->
 option_map (candidate (Store.acc (76585%num) s)) (sie_issue s) = issue s sie_port /\
 option_map (reference (Store.acc (21058%num) s)) (sie_reference s) = sie_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41558 [M41559 [M41566 [M41567 [M41573 [M41574 [M41581 [M41582 [M41589 [M41590 [M41595 [M41642 [M79134 [M79161 [C19742 [C20451 [C22074 [C22783 [C24236 [C24945 [C26441 [C27150 [C28611 [C29320 [C31548 [C41549 [G79135 [G79162 Wide]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 split.
 - unfold issue,sie_issue,sie_port,choose,active.
   case: (reset s); first reflexivity.
   rewrite G79135 G79162 M79134 M79161 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 260))))); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 772))))); reflexivity.
 - have H21058 : option_map (reference (Store.acc (21058%num) s)) None = None by reflexivity.
   have H41558 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op5 s))) = Some (Store.acc (41558%num) s) by rewrite M41558 R5.
   have H41559 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op5 s))) = Some (Store.acc (41559%num) s) by rewrite M41559 R5.
   have H41566 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op4 s))) = Some (Store.acc (41566%num) s) by rewrite M41566 R4.
   have H41567 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op4 s))) = Some (Store.acc (41567%num) s) by rewrite M41567 R4.
   have H41573 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op3 s))) = Some (Store.acc (41573%num) s) by rewrite M41573 R3.
   have H41574 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op3 s))) = Some (Store.acc (41574%num) s) by rewrite M41574 R3.
   have H41581 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op2 s))) = Some (Store.acc (41581%num) s) by rewrite M41581 R2.
   have H41582 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op2 s))) = Some (Store.acc (41582%num) s) by rewrite M41582 R2.
   have H41589 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op1 s))) = Some (Store.acc (41589%num) s) by rewrite M41589 R1.
   have H41590 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op1 s))) = Some (Store.acc (41590%num) s) by rewrite M41590 R1.
   have H41595 : option_map (reference (Store.acc (21058%num) s)) (Some (Access Supervisor (op0 s))) = Some (Store.acc (41595%num) s) by rewrite M41595 R0.
   have H41642 : option_map (reference (Store.acc (21058%num) s)) (Some (Access MachineEnable (op0 s))) = Some (Store.acc (41642%num) s) by rewrite M41642 R0.
   have G41549 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (41549%num) by rewrite /active C41549.
   pose e41594 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op0 s))) None.
   pose a41594 := choose s (41549%num) (Some (Store.acc (41642%num) s)) None.
   have H41594 : option_map (reference (Store.acc (21058%num) s)) e41594 = a41594 := route (reference (Store.acc (21058%num) s)) s (41549%num) _ (Some (Access MachineEnable (op0 s))) None (Some (Store.acc (41642%num) s)) None G41549 H41642 H21058.
   have G31548 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (31548%num) by rewrite /active C31548.
   pose e41593 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op0 s))) e41594.
   pose a41593 := choose s (31548%num) (Some (Store.acc (41595%num) s)) a41594.
   have H41593 : option_map (reference (Store.acc (21058%num) s)) e41593 = a41593 := route (reference (Store.acc (21058%num) s)) s (31548%num) _ (Some (Access Supervisor (op0 s))) e41594 (Some (Store.acc (41595%num) s)) a41594 G31548 H41595 H41594.
   pose e41592 := branch (active s (30706%num)) e41593 None.
   pose a41592 := choose s (30706%num) a41593 None.
   have H41592 : option_map (reference (Store.acc (21058%num) s)) e41592 = a41592 := route (reference (Store.acc (21058%num) s)) s (30706%num) (active s (30706%num)) e41593 None a41593 None Logic.eq_refl H41593 H21058.
   pose e41591 := branch (active s (30666%num)) e41592 None.
   pose a41591 := choose s (30666%num) a41592 None.
   have H41591 : option_map (reference (Store.acc (21058%num) s)) e41591 = a41591 := route (reference (Store.acc (21058%num) s)) s (30666%num) (active s (30666%num)) e41592 None a41592 None Logic.eq_refl H41592 H21058.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41583 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41591 None.
   pose a41583 := choose s (30588%num) a41591 None.
   have H41583 : option_map (reference (Store.acc (21058%num) s)) e41583 = a41583 := route (reference (Store.acc (21058%num) s)) s (30588%num) _ e41591 None a41591 None G30588 H41591 H21058.
   have G29320 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (29320%num) by rewrite /active C29320.
   pose e41588 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op1 s))) e41583.
   pose a41588 := choose s (29320%num) (Some (Store.acc (41590%num) s)) a41583.
   have H41588 : option_map (reference (Store.acc (21058%num) s)) e41588 = a41588 := route (reference (Store.acc (21058%num) s)) s (29320%num) _ (Some (Access MachineEnable (op1 s))) e41583 (Some (Store.acc (41590%num) s)) a41583 G29320 H41590 H41583.
   have G28611 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (28611%num) by rewrite /active C28611.
   pose e41587 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op1 s))) e41588.
   pose a41587 := choose s (28611%num) (Some (Store.acc (41589%num) s)) a41588.
   have H41587 : option_map (reference (Store.acc (21058%num) s)) e41587 = a41587 := route (reference (Store.acc (21058%num) s)) s (28611%num) _ (Some (Access Supervisor (op1 s))) e41588 (Some (Store.acc (41589%num) s)) a41588 G28611 H41589 H41588.
   pose e41586 := branch (active s (28545%num)) e41587 e41583.
   pose a41586 := choose s (28545%num) a41587 a41583.
   have H41586 : option_map (reference (Store.acc (21058%num) s)) e41586 = a41586 := route (reference (Store.acc (21058%num) s)) s (28545%num) (active s (28545%num)) e41587 e41583 a41587 a41583 Logic.eq_refl H41587 H41583.
   pose e41585 := branch (active s (28538%num)) e41586 e41583.
   pose a41585 := choose s (28538%num) a41586 a41583.
   have H41585 : option_map (reference (Store.acc (21058%num) s)) e41585 = a41585 := route (reference (Store.acc (21058%num) s)) s (28538%num) (active s (28538%num)) e41586 e41583 a41586 a41583 Logic.eq_refl H41586 H41583.
   pose e41584 := branch (active s (28500%num)) e41585 e41583.
   pose a41584 := choose s (28500%num) a41585 a41583.
   have H41584 : option_map (reference (Store.acc (21058%num) s)) e41584 = a41584 := route (reference (Store.acc (21058%num) s)) s (28500%num) (active s (28500%num)) e41585 e41583 a41585 a41583 Logic.eq_refl H41585 H41583.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41575 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41584 e41583.
   pose a41575 := choose s (28418%num) a41584 a41583.
   have H41575 : option_map (reference (Store.acc (21058%num) s)) e41575 = a41575 := route (reference (Store.acc (21058%num) s)) s (28418%num) _ e41584 e41583 a41584 a41583 G28418 H41584 H41583.
   have G27150 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (27150%num) by rewrite /active C27150.
   pose e41580 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op2 s))) e41575.
   pose a41580 := choose s (27150%num) (Some (Store.acc (41582%num) s)) a41575.
   have H41580 : option_map (reference (Store.acc (21058%num) s)) e41580 = a41580 := route (reference (Store.acc (21058%num) s)) s (27150%num) _ (Some (Access MachineEnable (op2 s))) e41575 (Some (Store.acc (41582%num) s)) a41575 G27150 H41582 H41575.
   have G26441 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (26441%num) by rewrite /active C26441.
   pose e41579 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op2 s))) e41580.
   pose a41579 := choose s (26441%num) (Some (Store.acc (41581%num) s)) a41580.
   have H41579 : option_map (reference (Store.acc (21058%num) s)) e41579 = a41579 := route (reference (Store.acc (21058%num) s)) s (26441%num) _ (Some (Access Supervisor (op2 s))) e41580 (Some (Store.acc (41581%num) s)) a41580 G26441 H41581 H41580.
   pose e41578 := branch (active s (26375%num)) e41579 e41575.
   pose a41578 := choose s (26375%num) a41579 a41575.
   have H41578 : option_map (reference (Store.acc (21058%num) s)) e41578 = a41578 := route (reference (Store.acc (21058%num) s)) s (26375%num) (active s (26375%num)) e41579 e41575 a41579 a41575 Logic.eq_refl H41579 H41575.
   pose e41577 := branch (active s (26368%num)) e41578 e41575.
   pose a41577 := choose s (26368%num) a41578 a41575.
   have H41577 : option_map (reference (Store.acc (21058%num) s)) e41577 = a41577 := route (reference (Store.acc (21058%num) s)) s (26368%num) (active s (26368%num)) e41578 e41575 a41578 a41575 Logic.eq_refl H41578 H41575.
   pose e41576 := branch (active s (26329%num)) e41577 e41575.
   pose a41576 := choose s (26329%num) a41577 a41575.
   have H41576 : option_map (reference (Store.acc (21058%num) s)) e41576 = a41576 := route (reference (Store.acc (21058%num) s)) s (26329%num) (active s (26329%num)) e41577 e41575 a41577 a41575 Logic.eq_refl H41577 H41575.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41568 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41576 e41575.
   pose a41568 := choose s (26247%num) a41576 a41575.
   have H41568 : option_map (reference (Store.acc (21058%num) s)) e41568 = a41568 := route (reference (Store.acc (21058%num) s)) s (26247%num) _ e41576 e41575 a41576 a41575 G26247 H41576 H41575.
   have G24945 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (24945%num) by rewrite /active C24945.
   pose e41572 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op3 s))) e41568.
   pose a41572 := choose s (24945%num) (Some (Store.acc (41574%num) s)) a41568.
   have H41572 : option_map (reference (Store.acc (21058%num) s)) e41572 = a41572 := route (reference (Store.acc (21058%num) s)) s (24945%num) _ (Some (Access MachineEnable (op3 s))) e41568 (Some (Store.acc (41574%num) s)) a41568 G24945 H41574 H41568.
   have G24236 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (24236%num) by rewrite /active C24236.
   pose e41571 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op3 s))) e41572.
   pose a41571 := choose s (24236%num) (Some (Store.acc (41573%num) s)) a41572.
   have H41571 : option_map (reference (Store.acc (21058%num) s)) e41571 = a41571 := route (reference (Store.acc (21058%num) s)) s (24236%num) _ (Some (Access Supervisor (op3 s))) e41572 (Some (Store.acc (41573%num) s)) a41572 G24236 H41573 H41572.
   pose e41570 := branch (active s (24168%num)) e41571 e41568.
   pose a41570 := choose s (24168%num) a41571 a41568.
   have H41570 : option_map (reference (Store.acc (21058%num) s)) e41570 = a41570 := route (reference (Store.acc (21058%num) s)) s (24168%num) (active s (24168%num)) e41571 e41568 a41571 a41568 Logic.eq_refl H41571 H41568.
   pose e41569 := branch (active s (24129%num)) e41570 e41568.
   pose a41569 := choose s (24129%num) a41570 a41568.
   have H41569 : option_map (reference (Store.acc (21058%num) s)) e41569 = a41569 := route (reference (Store.acc (21058%num) s)) s (24129%num) (active s (24129%num)) e41570 e41568 a41570 a41568 Logic.eq_refl H41570 H41568.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41560 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41569 e41568.
   pose a41560 := choose s (24051%num) a41569 a41568.
   have H41560 : option_map (reference (Store.acc (21058%num) s)) e41560 = a41560 := route (reference (Store.acc (21058%num) s)) s (24051%num) _ e41569 e41568 a41569 a41568 G24051 H41569 H41568.
   have G22783 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (22783%num) by rewrite /active C22783.
   pose e41565 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op4 s))) e41560.
   pose a41565 := choose s (22783%num) (Some (Store.acc (41567%num) s)) a41560.
   have H41565 : option_map (reference (Store.acc (21058%num) s)) e41565 = a41565 := route (reference (Store.acc (21058%num) s)) s (22783%num) _ (Some (Access MachineEnable (op4 s))) e41560 (Some (Store.acc (41567%num) s)) a41560 G22783 H41567 H41560.
   have G22074 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (22074%num) by rewrite /active C22074.
   pose e41564 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op4 s))) e41565.
   pose a41564 := choose s (22074%num) (Some (Store.acc (41566%num) s)) a41565.
   have H41564 : option_map (reference (Store.acc (21058%num) s)) e41564 = a41564 := route (reference (Store.acc (21058%num) s)) s (22074%num) _ (Some (Access Supervisor (op4 s))) e41565 (Some (Store.acc (41566%num) s)) a41565 G22074 H41566 H41565.
   pose e41563 := branch (active s (22008%num)) e41564 e41560.
   pose a41563 := choose s (22008%num) a41564 a41560.
   have H41563 : option_map (reference (Store.acc (21058%num) s)) e41563 = a41563 := route (reference (Store.acc (21058%num) s)) s (22008%num) (active s (22008%num)) e41564 e41560 a41564 a41560 Logic.eq_refl H41564 H41560.
   pose e41562 := branch (active s (22003%num)) e41563 e41560.
   pose a41562 := choose s (22003%num) a41563 a41560.
   have H41562 : option_map (reference (Store.acc (21058%num) s)) e41562 = a41562 := route (reference (Store.acc (21058%num) s)) s (22003%num) (active s (22003%num)) e41563 e41560 a41563 a41560 Logic.eq_refl H41563 H41560.
   pose e41561 := branch (active s (21965%num)) e41562 e41560.
   pose a41561 := choose s (21965%num) a41562 a41560.
   have H41561 : option_map (reference (Store.acc (21058%num) s)) e41561 = a41561 := route (reference (Store.acc (21058%num) s)) s (21965%num) (active s (21965%num)) e41562 e41560 a41562 a41560 Logic.eq_refl H41562 H41560.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41552 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41561 e41560.
   pose a41552 := choose s (21887%num) a41561 a41560.
   have H41552 : option_map (reference (Store.acc (21058%num) s)) e41552 = a41552 := route (reference (Store.acc (21058%num) s)) s (21887%num) _ e41561 e41560 a41561 a41560 G21887 H41561 H41560.
   have G20451 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) = active s (20451%num) by rewrite /active C20451.
   pose e41557 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 772)))) (Some (Access MachineEnable (op5 s))) e41552.
   pose a41557 := choose s (20451%num) (Some (Store.acc (41559%num) s)) a41552.
   have H41557 : option_map (reference (Store.acc (21058%num) s)) e41557 = a41557 := route (reference (Store.acc (21058%num) s)) s (20451%num) _ (Some (Access MachineEnable (op5 s))) e41552 (Some (Store.acc (41559%num) s)) a41552 G20451 H41559 H41552.
   have G19742 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) = active s (19742%num) by rewrite /active C19742.
   pose e41556 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 260)))) (Some (Access Supervisor (op5 s))) e41557.
   pose a41556 := choose s (19742%num) (Some (Store.acc (41558%num) s)) a41557.
   have H41556 : option_map (reference (Store.acc (21058%num) s)) e41556 = a41556 := route (reference (Store.acc (21058%num) s)) s (19742%num) _ (Some (Access Supervisor (op5 s))) e41557 (Some (Store.acc (41558%num) s)) a41557 G19742 H41558 H41557.
   pose e41555 := branch (active s (19676%num)) e41556 e41552.
   pose a41555 := choose s (19676%num) a41556 a41552.
   have H41555 : option_map (reference (Store.acc (21058%num) s)) e41555 = a41555 := route (reference (Store.acc (21058%num) s)) s (19676%num) (active s (19676%num)) e41556 e41552 a41556 a41552 Logic.eq_refl H41556 H41552.
   pose e41554 := branch (active s (19670%num)) e41555 e41552.
   pose a41554 := choose s (19670%num) a41555 a41552.
   have H41554 : option_map (reference (Store.acc (21058%num) s)) e41554 = a41554 := route (reference (Store.acc (21058%num) s)) s (19670%num) (active s (19670%num)) e41555 e41552 a41555 a41552 Logic.eq_refl H41555 H41552.
   pose e41553 := branch (active s (19631%num)) e41554 e41552.
   pose a41553 := choose s (19631%num) a41554 a41552.
   have H41553 : option_map (reference (Store.acc (21058%num) s)) e41553 = a41553 := route (reference (Store.acc (21058%num) s)) s (19631%num) (active s (19631%num)) e41554 e41552 a41554 a41552 Logic.eq_refl H41554 H41552.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41551 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41553 e41552.
   pose a41551 := choose s (19553%num) a41553 a41552.
   have H41551 : option_map (reference (Store.acc (21058%num) s)) e41551 = a41551 := route (reference (Store.acc (21058%num) s)) s (19553%num) _ e41553 e41552 a41553 a41552 G19553 H41553 H41552.
   pose e41550 := branch (active s (11610%num)) e41551 None.
   pose a41550 := choose s (11610%num) a41551 None.
   have H41550 : option_map (reference (Store.acc (21058%num) s)) e41550 = a41550 := route (reference (Store.acc (21058%num) s)) s (11610%num) (active s (11610%num)) e41551 None a41551 None Logic.eq_refl H41551 H21058.
   exact H41550.
Qed.
Definition sip_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 324))))) then Some (Access Supervisor (ex_request s)) else (if (~~ is_zero (run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 836))))) then Some (Access MachinePending (ex_request s)) else None)).
Definition sip_reference (s:Store.t) : option command :=
 let e41279 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None in
 let e41278 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279 in
 let e41277 := branch (active s (30706%num)) e41278 None in
 let e41276 := branch (active s (30666%num)) e41277 None in
 let e41268 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None in
 let e41273 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268 in
 let e41272 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273 in
 let e41271 := branch (active s (28545%num)) e41272 e41268 in
 let e41270 := branch (active s (28538%num)) e41271 e41268 in
 let e41269 := branch (active s (28500%num)) e41270 e41268 in
 let e41260 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268 in
 let e41265 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260 in
 let e41264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265 in
 let e41263 := branch (active s (26375%num)) e41264 e41260 in
 let e41262 := branch (active s (26368%num)) e41263 e41260 in
 let e41261 := branch (active s (26329%num)) e41262 e41260 in
 let e41253 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260 in
 let e41257 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253 in
 let e41256 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257 in
 let e41255 := branch (active s (24168%num)) e41256 e41253 in
 let e41254 := branch (active s (24129%num)) e41255 e41253 in
 let e41245 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253 in
 let e41250 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245 in
 let e41249 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250 in
 let e41248 := branch (active s (22008%num)) e41249 e41245 in
 let e41247 := branch (active s (22003%num)) e41248 e41245 in
 let e41246 := branch (active s (21965%num)) e41247 e41245 in
 let e41237 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245 in
 let e41242 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237 in
 let e41241 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242 in
 let e41240 := branch (active s (19676%num)) e41241 e41237 in
 let e41239 := branch (active s (19670%num)) e41240 e41237 in
 let e41238 := branch (active s (19631%num)) e41239 e41237 in
 let e41236 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237 in
 let e41235 := branch (active s (11610%num)) e41236 None in
 e41235.
Lemma sip_projection s : operands s -> sip_effects s ->
 option_map (candidate (Store.acc (76587%num) s)) (sip_issue s) = issue s sip_port /\
 option_map (reference (Store.acc (21032%num) s)) (sip_reference s) = sip_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41243 [M41244 [M41251 [M41252 [M41258 [M41259 [M41266 [M41267 [M41274 [M41275 [M41280 [M41327 [M78904 [M78912 [C19698 [C20427 [C22030 [C22759 [C24192 [C24921 [C26397 [C27126 [C28567 [C29296 [C30976 [C41234 [G78905 [G78913 Wide]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 split.
 - unfold issue,sip_issue,sip_port,choose,active.
   case: (reset s); first reflexivity.
   rewrite G78905 G78913 M78904 M78912 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 836))))); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (78923%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 324))))); reflexivity.
 - have H21032 : option_map (reference (Store.acc (21032%num) s)) None = None by reflexivity.
   have H41243 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op5 s))) = Some (Store.acc (41243%num) s) by rewrite M41243 R5.
   have H41244 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op5 s))) = Some (Store.acc (41244%num) s) by rewrite M41244 R5.
   have H41251 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op4 s))) = Some (Store.acc (41251%num) s) by rewrite M41251 R4.
   have H41252 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op4 s))) = Some (Store.acc (41252%num) s) by rewrite M41252 R4.
   have H41258 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op3 s))) = Some (Store.acc (41258%num) s) by rewrite M41258 R3.
   have H41259 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op3 s))) = Some (Store.acc (41259%num) s) by rewrite M41259 R3.
   have H41266 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op2 s))) = Some (Store.acc (41266%num) s) by rewrite M41266 R2.
   have H41267 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op2 s))) = Some (Store.acc (41267%num) s) by rewrite M41267 R2.
   have H41274 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op1 s))) = Some (Store.acc (41274%num) s) by rewrite M41274 R1.
   have H41275 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op1 s))) = Some (Store.acc (41275%num) s) by rewrite M41275 R1.
   have H41280 : option_map (reference (Store.acc (21032%num) s)) (Some (Access Supervisor (op0 s))) = Some (Store.acc (41280%num) s) by rewrite M41280 R0.
   have H41327 : option_map (reference (Store.acc (21032%num) s)) (Some (Access MachinePending (op0 s))) = Some (Store.acc (41327%num) s) by rewrite M41327 R0.
   have G41234 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (41234%num) by rewrite /active C41234.
   pose e41279 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op0 s))) None.
   pose a41279 := choose s (41234%num) (Some (Store.acc (41327%num) s)) None.
   have H41279 : option_map (reference (Store.acc (21032%num) s)) e41279 = a41279 := route (reference (Store.acc (21032%num) s)) s (41234%num) _ (Some (Access MachinePending (op0 s))) None (Some (Store.acc (41327%num) s)) None G41234 H41327 H21032.
   have G30976 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (30976%num) by rewrite /active C30976.
   pose e41278 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op0 s))) e41279.
   pose a41278 := choose s (30976%num) (Some (Store.acc (41280%num) s)) a41279.
   have H41278 : option_map (reference (Store.acc (21032%num) s)) e41278 = a41278 := route (reference (Store.acc (21032%num) s)) s (30976%num) _ (Some (Access Supervisor (op0 s))) e41279 (Some (Store.acc (41280%num) s)) a41279 G30976 H41280 H41279.
   pose e41277 := branch (active s (30706%num)) e41278 None.
   pose a41277 := choose s (30706%num) a41278 None.
   have H41277 : option_map (reference (Store.acc (21032%num) s)) e41277 = a41277 := route (reference (Store.acc (21032%num) s)) s (30706%num) (active s (30706%num)) e41278 None a41278 None Logic.eq_refl H41278 H21032.
   pose e41276 := branch (active s (30666%num)) e41277 None.
   pose a41276 := choose s (30666%num) a41277 None.
   have H41276 : option_map (reference (Store.acc (21032%num) s)) e41276 = a41276 := route (reference (Store.acc (21032%num) s)) s (30666%num) (active s (30666%num)) e41277 None a41277 None Logic.eq_refl H41277 H21032.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41268 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41276 None.
   pose a41268 := choose s (30588%num) a41276 None.
   have H41268 : option_map (reference (Store.acc (21032%num) s)) e41268 = a41268 := route (reference (Store.acc (21032%num) s)) s (30588%num) _ e41276 None a41276 None G30588 H41276 H21032.
   have G29296 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (29296%num) by rewrite /active C29296.
   pose e41273 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op1 s))) e41268.
   pose a41273 := choose s (29296%num) (Some (Store.acc (41275%num) s)) a41268.
   have H41273 : option_map (reference (Store.acc (21032%num) s)) e41273 = a41273 := route (reference (Store.acc (21032%num) s)) s (29296%num) _ (Some (Access MachinePending (op1 s))) e41268 (Some (Store.acc (41275%num) s)) a41268 G29296 H41275 H41268.
   have G28567 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (28567%num) by rewrite /active C28567.
   pose e41272 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op1 s))) e41273.
   pose a41272 := choose s (28567%num) (Some (Store.acc (41274%num) s)) a41273.
   have H41272 : option_map (reference (Store.acc (21032%num) s)) e41272 = a41272 := route (reference (Store.acc (21032%num) s)) s (28567%num) _ (Some (Access Supervisor (op1 s))) e41273 (Some (Store.acc (41274%num) s)) a41273 G28567 H41274 H41273.
   pose e41271 := branch (active s (28545%num)) e41272 e41268.
   pose a41271 := choose s (28545%num) a41272 a41268.
   have H41271 : option_map (reference (Store.acc (21032%num) s)) e41271 = a41271 := route (reference (Store.acc (21032%num) s)) s (28545%num) (active s (28545%num)) e41272 e41268 a41272 a41268 Logic.eq_refl H41272 H41268.
   pose e41270 := branch (active s (28538%num)) e41271 e41268.
   pose a41270 := choose s (28538%num) a41271 a41268.
   have H41270 : option_map (reference (Store.acc (21032%num) s)) e41270 = a41270 := route (reference (Store.acc (21032%num) s)) s (28538%num) (active s (28538%num)) e41271 e41268 a41271 a41268 Logic.eq_refl H41271 H41268.
   pose e41269 := branch (active s (28500%num)) e41270 e41268.
   pose a41269 := choose s (28500%num) a41270 a41268.
   have H41269 : option_map (reference (Store.acc (21032%num) s)) e41269 = a41269 := route (reference (Store.acc (21032%num) s)) s (28500%num) (active s (28500%num)) e41270 e41268 a41270 a41268 Logic.eq_refl H41270 H41268.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41260 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41269 e41268.
   pose a41260 := choose s (28418%num) a41269 a41268.
   have H41260 : option_map (reference (Store.acc (21032%num) s)) e41260 = a41260 := route (reference (Store.acc (21032%num) s)) s (28418%num) _ e41269 e41268 a41269 a41268 G28418 H41269 H41268.
   have G27126 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (27126%num) by rewrite /active C27126.
   pose e41265 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op2 s))) e41260.
   pose a41265 := choose s (27126%num) (Some (Store.acc (41267%num) s)) a41260.
   have H41265 : option_map (reference (Store.acc (21032%num) s)) e41265 = a41265 := route (reference (Store.acc (21032%num) s)) s (27126%num) _ (Some (Access MachinePending (op2 s))) e41260 (Some (Store.acc (41267%num) s)) a41260 G27126 H41267 H41260.
   have G26397 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (26397%num) by rewrite /active C26397.
   pose e41264 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op2 s))) e41265.
   pose a41264 := choose s (26397%num) (Some (Store.acc (41266%num) s)) a41265.
   have H41264 : option_map (reference (Store.acc (21032%num) s)) e41264 = a41264 := route (reference (Store.acc (21032%num) s)) s (26397%num) _ (Some (Access Supervisor (op2 s))) e41265 (Some (Store.acc (41266%num) s)) a41265 G26397 H41266 H41265.
   pose e41263 := branch (active s (26375%num)) e41264 e41260.
   pose a41263 := choose s (26375%num) a41264 a41260.
   have H41263 : option_map (reference (Store.acc (21032%num) s)) e41263 = a41263 := route (reference (Store.acc (21032%num) s)) s (26375%num) (active s (26375%num)) e41264 e41260 a41264 a41260 Logic.eq_refl H41264 H41260.
   pose e41262 := branch (active s (26368%num)) e41263 e41260.
   pose a41262 := choose s (26368%num) a41263 a41260.
   have H41262 : option_map (reference (Store.acc (21032%num) s)) e41262 = a41262 := route (reference (Store.acc (21032%num) s)) s (26368%num) (active s (26368%num)) e41263 e41260 a41263 a41260 Logic.eq_refl H41263 H41260.
   pose e41261 := branch (active s (26329%num)) e41262 e41260.
   pose a41261 := choose s (26329%num) a41262 a41260.
   have H41261 : option_map (reference (Store.acc (21032%num) s)) e41261 = a41261 := route (reference (Store.acc (21032%num) s)) s (26329%num) (active s (26329%num)) e41262 e41260 a41262 a41260 Logic.eq_refl H41262 H41260.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41253 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41261 e41260.
   pose a41253 := choose s (26247%num) a41261 a41260.
   have H41253 : option_map (reference (Store.acc (21032%num) s)) e41253 = a41253 := route (reference (Store.acc (21032%num) s)) s (26247%num) _ e41261 e41260 a41261 a41260 G26247 H41261 H41260.
   have G24921 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (24921%num) by rewrite /active C24921.
   pose e41257 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op3 s))) e41253.
   pose a41257 := choose s (24921%num) (Some (Store.acc (41259%num) s)) a41253.
   have H41257 : option_map (reference (Store.acc (21032%num) s)) e41257 = a41257 := route (reference (Store.acc (21032%num) s)) s (24921%num) _ (Some (Access MachinePending (op3 s))) e41253 (Some (Store.acc (41259%num) s)) a41253 G24921 H41259 H41253.
   have G24192 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (24192%num) by rewrite /active C24192.
   pose e41256 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op3 s))) e41257.
   pose a41256 := choose s (24192%num) (Some (Store.acc (41258%num) s)) a41257.
   have H41256 : option_map (reference (Store.acc (21032%num) s)) e41256 = a41256 := route (reference (Store.acc (21032%num) s)) s (24192%num) _ (Some (Access Supervisor (op3 s))) e41257 (Some (Store.acc (41258%num) s)) a41257 G24192 H41258 H41257.
   pose e41255 := branch (active s (24168%num)) e41256 e41253.
   pose a41255 := choose s (24168%num) a41256 a41253.
   have H41255 : option_map (reference (Store.acc (21032%num) s)) e41255 = a41255 := route (reference (Store.acc (21032%num) s)) s (24168%num) (active s (24168%num)) e41256 e41253 a41256 a41253 Logic.eq_refl H41256 H41253.
   pose e41254 := branch (active s (24129%num)) e41255 e41253.
   pose a41254 := choose s (24129%num) a41255 a41253.
   have H41254 : option_map (reference (Store.acc (21032%num) s)) e41254 = a41254 := route (reference (Store.acc (21032%num) s)) s (24129%num) (active s (24129%num)) e41255 e41253 a41255 a41253 Logic.eq_refl H41255 H41253.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41245 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41254 e41253.
   pose a41245 := choose s (24051%num) a41254 a41253.
   have H41245 : option_map (reference (Store.acc (21032%num) s)) e41245 = a41245 := route (reference (Store.acc (21032%num) s)) s (24051%num) _ e41254 e41253 a41254 a41253 G24051 H41254 H41253.
   have G22759 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (22759%num) by rewrite /active C22759.
   pose e41250 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op4 s))) e41245.
   pose a41250 := choose s (22759%num) (Some (Store.acc (41252%num) s)) a41245.
   have H41250 : option_map (reference (Store.acc (21032%num) s)) e41250 = a41250 := route (reference (Store.acc (21032%num) s)) s (22759%num) _ (Some (Access MachinePending (op4 s))) e41245 (Some (Store.acc (41252%num) s)) a41245 G22759 H41252 H41245.
   have G22030 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (22030%num) by rewrite /active C22030.
   pose e41249 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op4 s))) e41250.
   pose a41249 := choose s (22030%num) (Some (Store.acc (41251%num) s)) a41250.
   have H41249 : option_map (reference (Store.acc (21032%num) s)) e41249 = a41249 := route (reference (Store.acc (21032%num) s)) s (22030%num) _ (Some (Access Supervisor (op4 s))) e41250 (Some (Store.acc (41251%num) s)) a41250 G22030 H41251 H41250.
   pose e41248 := branch (active s (22008%num)) e41249 e41245.
   pose a41248 := choose s (22008%num) a41249 a41245.
   have H41248 : option_map (reference (Store.acc (21032%num) s)) e41248 = a41248 := route (reference (Store.acc (21032%num) s)) s (22008%num) (active s (22008%num)) e41249 e41245 a41249 a41245 Logic.eq_refl H41249 H41245.
   pose e41247 := branch (active s (22003%num)) e41248 e41245.
   pose a41247 := choose s (22003%num) a41248 a41245.
   have H41247 : option_map (reference (Store.acc (21032%num) s)) e41247 = a41247 := route (reference (Store.acc (21032%num) s)) s (22003%num) (active s (22003%num)) e41248 e41245 a41248 a41245 Logic.eq_refl H41248 H41245.
   pose e41246 := branch (active s (21965%num)) e41247 e41245.
   pose a41246 := choose s (21965%num) a41247 a41245.
   have H41246 : option_map (reference (Store.acc (21032%num) s)) e41246 = a41246 := route (reference (Store.acc (21032%num) s)) s (21965%num) (active s (21965%num)) e41247 e41245 a41247 a41245 Logic.eq_refl H41247 H41245.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41237 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41246 e41245.
   pose a41237 := choose s (21887%num) a41246 a41245.
   have H41237 : option_map (reference (Store.acc (21032%num) s)) e41237 = a41237 := route (reference (Store.acc (21032%num) s)) s (21887%num) _ e41246 e41245 a41246 a41245 G21887 H41246 H41245.
   have G20427 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) = active s (20427%num) by rewrite /active C20427.
   pose e41242 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 836)))) (Some (Access MachinePending (op5 s))) e41237.
   pose a41242 := choose s (20427%num) (Some (Store.acc (41244%num) s)) a41237.
   have H41242 : option_map (reference (Store.acc (21032%num) s)) e41242 = a41242 := route (reference (Store.acc (21032%num) s)) s (20427%num) _ (Some (Access MachinePending (op5 s))) e41237 (Some (Store.acc (41244%num) s)) a41237 G20427 H41244 H41237.
   have G19698 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) = active s (19698%num) by rewrite /active C19698.
   pose e41241 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 324)))) (Some (Access Supervisor (op5 s))) e41242.
   pose a41241 := choose s (19698%num) (Some (Store.acc (41243%num) s)) a41242.
   have H41241 : option_map (reference (Store.acc (21032%num) s)) e41241 = a41241 := route (reference (Store.acc (21032%num) s)) s (19698%num) _ (Some (Access Supervisor (op5 s))) e41242 (Some (Store.acc (41243%num) s)) a41242 G19698 H41243 H41242.
   pose e41240 := branch (active s (19676%num)) e41241 e41237.
   pose a41240 := choose s (19676%num) a41241 a41237.
   have H41240 : option_map (reference (Store.acc (21032%num) s)) e41240 = a41240 := route (reference (Store.acc (21032%num) s)) s (19676%num) (active s (19676%num)) e41241 e41237 a41241 a41237 Logic.eq_refl H41241 H41237.
   pose e41239 := branch (active s (19670%num)) e41240 e41237.
   pose a41239 := choose s (19670%num) a41240 a41237.
   have H41239 : option_map (reference (Store.acc (21032%num) s)) e41239 = a41239 := route (reference (Store.acc (21032%num) s)) s (19670%num) (active s (19670%num)) e41240 e41237 a41240 a41237 Logic.eq_refl H41240 H41237.
   pose e41238 := branch (active s (19631%num)) e41239 e41237.
   pose a41238 := choose s (19631%num) a41239 a41237.
   have H41238 : option_map (reference (Store.acc (21032%num) s)) e41238 = a41238 := route (reference (Store.acc (21032%num) s)) s (19631%num) (active s (19631%num)) e41239 e41237 a41239 a41237 Logic.eq_refl H41239 H41237.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41236 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41238 e41237.
   pose a41236 := choose s (19553%num) a41238 a41237.
   have H41236 : option_map (reference (Store.acc (21032%num) s)) e41236 = a41236 := route (reference (Store.acc (21032%num) s)) s (19553%num) _ e41238 e41237 a41238 a41237 G19553 H41238 H41237.
   pose e41235 := branch (active s (11610%num)) e41236 None.
   pose a41235 := choose s (11610%num) a41236 None.
   have H41235 : option_map (reference (Store.acc (21032%num) s)) e41235 = a41235 := route (reference (Store.acc (21032%num) s)) s (11610%num) (active s (11610%num)) e41236 None a41236 None Logic.eq_refl H41236 H21032.
   exact H41235.
Qed.
End CSRPortIRQInstructions.
