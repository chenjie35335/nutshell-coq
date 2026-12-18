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
Module CSRPortValueInstructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortValueMasks CSRPortWindow.CSRPortWindow CSRPortValuePorts CSRPortValuePolicy.

Definition stval_issue (s:Store.t) := if reset s then None else (choose s (77895%num) (choose s (77999%num) (choose s (78022%num) (Some (Fault (zeros 64))) (choose s (78833%num) (choose s (78850%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None))) (choose s (78833%num) (choose s (78850%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None))) (choose s (78833%num) (choose s (78850%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s))))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))) then Some (Software (ex_request s)) else None))).
Definition source_31083 (s:Store.t) : option command := branch (active s (31085%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))).
Definition source_31081 (s:Store.t) : option command := branch (active s (31084%num)) (Some (Fault (Store.acc (13837%num) s))) (source_31083 s).
Definition source_31078 (s:Store.t) : option command := branch (active s (31082%num)) (Some (Fault (zeros 64))) (source_31081 s).
Definition source_31075 (s:Store.t) : option command := branch (active s (31080%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31088%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31078 s).
Definition source_31072 (s:Store.t) : option command := branch (active s (31077%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31092%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31075 s).
Definition source_30987 (s:Store.t) : option command := branch (active s (31074%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31096%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31072 s).
Definition source_31057 (s:Store.t) : option command := branch (active s (31059%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))).
Definition source_31055 (s:Store.t) : option command := branch (active s (31058%num)) (Some (Fault (Store.acc (13837%num) s))) (source_31057 s).
Definition source_31052 (s:Store.t) : option command := branch (active s (31056%num)) (Some (Fault (zeros 64))) (source_31055 s).
Definition source_31049 (s:Store.t) : option command := branch (active s (31054%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31062%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31052 s).
Definition source_31046 (s:Store.t) : option command := branch (active s (31051%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31066%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31049 s).
Definition source_30988 (s:Store.t) : option command := branch (active s (31048%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31070%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31046 s).
Definition source_31020 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op0 s))) None.
Definition source_31019 (s:Store.t) : option command := branch (active s (30706%num)) (source_31020 s) None.
Definition source_31018 (s:Store.t) : option command := branch (active s (30666%num)) (source_31019 s) None.
Definition source_31012 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) (source_31018 s) None.
Definition source_31016 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op1 s))) (source_31012 s).
Definition source_31015 (s:Store.t) : option command := branch (active s (28545%num)) (source_31016 s) (source_31012 s).
Definition source_31014 (s:Store.t) : option command := branch (active s (28538%num)) (source_31015 s) (source_31012 s).
Definition source_31013 (s:Store.t) : option command := branch (active s (28500%num)) (source_31014 s) (source_31012 s).
Definition source_31006 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) (source_31013 s) (source_31012 s).
Definition source_31010 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op2 s))) (source_31006 s).
Definition source_31009 (s:Store.t) : option command := branch (active s (26375%num)) (source_31010 s) (source_31006 s).
Definition source_31008 (s:Store.t) : option command := branch (active s (26368%num)) (source_31009 s) (source_31006 s).
Definition source_31007 (s:Store.t) : option command := branch (active s (26329%num)) (source_31008 s) (source_31006 s).
Definition source_31001 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) (source_31007 s) (source_31006 s).
Definition source_31004 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op3 s))) (source_31001 s).
Definition source_31003 (s:Store.t) : option command := branch (active s (24168%num)) (source_31004 s) (source_31001 s).
Definition source_31002 (s:Store.t) : option command := branch (active s (24129%num)) (source_31003 s) (source_31001 s).
Definition source_30995 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) (source_31002 s) (source_31001 s).
Definition source_30999 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op4 s))) (source_30995 s).
Definition source_30998 (s:Store.t) : option command := branch (active s (22008%num)) (source_30999 s) (source_30995 s).
Definition source_30997 (s:Store.t) : option command := branch (active s (22003%num)) (source_30998 s) (source_30995 s).
Definition source_30996 (s:Store.t) : option command := branch (active s (21965%num)) (source_30997 s) (source_30995 s).
Definition source_30989 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) (source_30996 s) (source_30995 s).
Definition source_30993 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) (Some (Software (op5 s))) (source_30989 s).
Definition source_30992 (s:Store.t) : option command := branch (active s (19676%num)) (source_30993 s) (source_30989 s).
Definition source_30991 (s:Store.t) : option command := branch (active s (19670%num)) (source_30992 s) (source_30989 s).
Definition source_30990 (s:Store.t) : option command := branch (active s (19631%num)) (source_30991 s) (source_30989 s).
Definition source_30983 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) (source_30990 s) (source_30989 s).
Definition source_30986 (s:Store.t) : option command := branch (active s (19455%num)) (source_30988 s) (source_30983 s).
Definition source_30985 (s:Store.t) : option command := branch (active s (19449%num)) (source_30987 s) (source_30986 s).
Definition source_30984 (s:Store.t) : option command := branch (active s (19320%num)) (source_30985 s) (source_30983 s).
Definition source_30982 (s:Store.t) : option command := branch (active s (19315%num)) (source_30984 s) (source_30983 s).
Definition source_30981 (s:Store.t) : option command := branch (active s (11610%num)) (source_30982 s) None.
Definition stval_reference := source_30981.
Lemma stval_projection s : operands s -> stval_effects s ->
 option_map candidate (stval_issue s) = issue s stval_port /\
 option_map candidate (stval_reference s) = stval_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31073 [M31076 [M31079 [M31047 [M31050 [M31053 [M30994 [M31000 [M31005 [M31011 [M31017 [M31100 [M79112 [M78837 [C19702 [C22034 [C24196 [C26401 [C28571 [C30980 [G79113 Wide]]]]]]]]]]]]]]]]]]]]].
 split.
 - unfold issue,stval_issue,stval_port.
   case: (reset s); first reflexivity.
   rewrite !through. unfold choose,active.
   rewrite G79113 M79112 M78837 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 323))))); reflexivity.
 - have H21035 : option_map candidate None = None by reflexivity.
   have H0 : option_map candidate (Some (Fault (zeros 64))) = Some (zeros 64) by reflexivity.
   have H31073 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31096%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31073%num) s))) by rewrite M31073.
   have H31076 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31092%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31076%num) s))) by rewrite M31076.
   have H31079 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31088%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31079%num) s))) by rewrite M31079.
   have H13837 : option_map candidate (Some (Fault (Store.acc (13837%num) s))) = (Some (Store.acc (13837%num) s)) by reflexivity.
   have H13840 : option_map candidate (Some (Fault (Store.acc (13840%num) s))) = (Some (Store.acc (13840%num) s)) by reflexivity.
   have H31047 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31070%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31047%num) s))) by rewrite M31047.
   have H31050 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31066%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31050%num) s))) by rewrite M31050.
   have H31053 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31062%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (31053%num) s))) by rewrite M31053.
   have H30994 : option_map candidate (Some (Software (op5 s))) = (Some (Store.acc (30994%num) s)) by rewrite M30994 R5.
   have H31000 : option_map candidate (Some (Software (op4 s))) = (Some (Store.acc (31000%num) s)) by rewrite M31000 R4.
   have H31005 : option_map candidate (Some (Software (op3 s))) = (Some (Store.acc (31005%num) s)) by rewrite M31005 R3.
   have H31011 : option_map candidate (Some (Software (op2 s))) = (Some (Store.acc (31011%num) s)) by rewrite M31011 R2.
   have H31017 : option_map candidate (Some (Software (op1 s))) = (Some (Store.acc (31017%num) s)) by rewrite M31017 R1.
   have H31100 : option_map candidate (Some (Software (op0 s))) = (Some (Store.acc (31100%num) s)) by rewrite M31100 R0.
   have H31083 : option_map candidate (source_31083 s) = pick_31083 s := route s (31085%num) (active s (31085%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) (Some (Store.acc (13840%num) s)) (Some (zeros 64)) Logic.eq_refl H13840 H0.
   have H31081 : option_map candidate (source_31081 s) = pick_31081 s := route s (31084%num) (active s (31084%num)) (Some (Fault (Store.acc (13837%num) s))) (source_31083 s) (Some (Store.acc (13837%num) s)) (pick_31083 s) Logic.eq_refl H13837 H31083.
   have H31078 : option_map candidate (source_31078 s) = pick_31078 s := route s (31082%num) (active s (31082%num)) (Some (Fault (zeros 64))) (source_31081 s) (Some (zeros 64)) (pick_31081 s) Logic.eq_refl H0 H31081.
   have H31075 : option_map candidate (source_31075 s) = pick_31075 s := route s (31080%num) (active s (31080%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31088%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31078 s) (Some (zext 32 (Store.acc (31079%num) s))) (pick_31078 s) Logic.eq_refl H31079 H31078.
   have H31072 : option_map candidate (source_31072 s) = pick_31072 s := route s (31077%num) (active s (31077%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31092%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31075 s) (Some (zext 32 (Store.acc (31076%num) s))) (pick_31075 s) Logic.eq_refl H31076 H31075.
   have H30987 : option_map candidate (source_30987 s) = pick_30987 s := route s (31074%num) (active s (31074%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31096%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31072 s) (Some (zext 32 (Store.acc (31073%num) s))) (pick_31072 s) Logic.eq_refl H31073 H31072.
   have H31057 : option_map candidate (source_31057 s) = pick_31057 s := route s (31059%num) (active s (31059%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) (Some (Store.acc (13840%num) s)) (Some (zeros 64)) Logic.eq_refl H13840 H0.
   have H31055 : option_map candidate (source_31055 s) = pick_31055 s := route s (31058%num) (active s (31058%num)) (Some (Fault (Store.acc (13837%num) s))) (source_31057 s) (Some (Store.acc (13837%num) s)) (pick_31057 s) Logic.eq_refl H13837 H31057.
   have H31052 : option_map candidate (source_31052 s) = pick_31052 s := route s (31056%num) (active s (31056%num)) (Some (Fault (zeros 64))) (source_31055 s) (Some (zeros 64)) (pick_31055 s) Logic.eq_refl H0 H31055.
   have H31049 : option_map candidate (source_31049 s) = pick_31049 s := route s (31054%num) (active s (31054%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31062%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31052 s) (Some (zext 32 (Store.acc (31053%num) s))) (pick_31052 s) Logic.eq_refl H31053 H31052.
   have H31046 : option_map candidate (source_31046 s) = pick_31046 s := route s (31051%num) (active s (31051%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31066%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31049 s) (Some (zext 32 (Store.acc (31050%num) s))) (pick_31049 s) Logic.eq_refl H31050 H31049.
   have H30988 : option_map candidate (source_30988 s) = pick_30988 s := route s (31048%num) (active s (31048%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (31070%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_31046 s) (Some (zext 32 (Store.acc (31047%num) s))) (pick_31046 s) Logic.eq_refl H31047 H31046.
   have G30980 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (30980%num) by rewrite /active C30980.
   have H31020 : option_map candidate (source_31020 s) = pick_31020 s := route s (30980%num) _ (Some (Software (op0 s))) None (Some (Store.acc (31100%num) s)) None G30980 H31100 H21035.
   have H31019 : option_map candidate (source_31019 s) = pick_31019 s := route s (30706%num) (active s (30706%num)) (source_31020 s) None (pick_31020 s) None Logic.eq_refl H31020 H21035.
   have H31018 : option_map candidate (source_31018 s) = pick_31018 s := route s (30666%num) (active s (30666%num)) (source_31019 s) None (pick_31019 s) None Logic.eq_refl H31019 H21035.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   have H31012 : option_map candidate (source_31012 s) = pick_31012 s := route s (30588%num) _ (source_31018 s) None (pick_31018 s) None G30588 H31018 H21035.
   have G28571 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (28571%num) by rewrite /active C28571.
   have H31016 : option_map candidate (source_31016 s) = pick_31016 s := route s (28571%num) _ (Some (Software (op1 s))) (source_31012 s) (Some (Store.acc (31017%num) s)) (pick_31012 s) G28571 H31017 H31012.
   have H31015 : option_map candidate (source_31015 s) = pick_31015 s := route s (28545%num) (active s (28545%num)) (source_31016 s) (source_31012 s) (pick_31016 s) (pick_31012 s) Logic.eq_refl H31016 H31012.
   have H31014 : option_map candidate (source_31014 s) = pick_31014 s := route s (28538%num) (active s (28538%num)) (source_31015 s) (source_31012 s) (pick_31015 s) (pick_31012 s) Logic.eq_refl H31015 H31012.
   have H31013 : option_map candidate (source_31013 s) = pick_31013 s := route s (28500%num) (active s (28500%num)) (source_31014 s) (source_31012 s) (pick_31014 s) (pick_31012 s) Logic.eq_refl H31014 H31012.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   have H31006 : option_map candidate (source_31006 s) = pick_31006 s := route s (28418%num) _ (source_31013 s) (source_31012 s) (pick_31013 s) (pick_31012 s) G28418 H31013 H31012.
   have G26401 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (26401%num) by rewrite /active C26401.
   have H31010 : option_map candidate (source_31010 s) = pick_31010 s := route s (26401%num) _ (Some (Software (op2 s))) (source_31006 s) (Some (Store.acc (31011%num) s)) (pick_31006 s) G26401 H31011 H31006.
   have H31009 : option_map candidate (source_31009 s) = pick_31009 s := route s (26375%num) (active s (26375%num)) (source_31010 s) (source_31006 s) (pick_31010 s) (pick_31006 s) Logic.eq_refl H31010 H31006.
   have H31008 : option_map candidate (source_31008 s) = pick_31008 s := route s (26368%num) (active s (26368%num)) (source_31009 s) (source_31006 s) (pick_31009 s) (pick_31006 s) Logic.eq_refl H31009 H31006.
   have H31007 : option_map candidate (source_31007 s) = pick_31007 s := route s (26329%num) (active s (26329%num)) (source_31008 s) (source_31006 s) (pick_31008 s) (pick_31006 s) Logic.eq_refl H31008 H31006.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   have H31001 : option_map candidate (source_31001 s) = pick_31001 s := route s (26247%num) _ (source_31007 s) (source_31006 s) (pick_31007 s) (pick_31006 s) G26247 H31007 H31006.
   have G24196 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (24196%num) by rewrite /active C24196.
   have H31004 : option_map candidate (source_31004 s) = pick_31004 s := route s (24196%num) _ (Some (Software (op3 s))) (source_31001 s) (Some (Store.acc (31005%num) s)) (pick_31001 s) G24196 H31005 H31001.
   have H31003 : option_map candidate (source_31003 s) = pick_31003 s := route s (24168%num) (active s (24168%num)) (source_31004 s) (source_31001 s) (pick_31004 s) (pick_31001 s) Logic.eq_refl H31004 H31001.
   have H31002 : option_map candidate (source_31002 s) = pick_31002 s := route s (24129%num) (active s (24129%num)) (source_31003 s) (source_31001 s) (pick_31003 s) (pick_31001 s) Logic.eq_refl H31003 H31001.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   have H30995 : option_map candidate (source_30995 s) = pick_30995 s := route s (24051%num) _ (source_31002 s) (source_31001 s) (pick_31002 s) (pick_31001 s) G24051 H31002 H31001.
   have G22034 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (22034%num) by rewrite /active C22034.
   have H30999 : option_map candidate (source_30999 s) = pick_30999 s := route s (22034%num) _ (Some (Software (op4 s))) (source_30995 s) (Some (Store.acc (31000%num) s)) (pick_30995 s) G22034 H31000 H30995.
   have H30998 : option_map candidate (source_30998 s) = pick_30998 s := route s (22008%num) (active s (22008%num)) (source_30999 s) (source_30995 s) (pick_30999 s) (pick_30995 s) Logic.eq_refl H30999 H30995.
   have H30997 : option_map candidate (source_30997 s) = pick_30997 s := route s (22003%num) (active s (22003%num)) (source_30998 s) (source_30995 s) (pick_30998 s) (pick_30995 s) Logic.eq_refl H30998 H30995.
   have H30996 : option_map candidate (source_30996 s) = pick_30996 s := route s (21965%num) (active s (21965%num)) (source_30997 s) (source_30995 s) (pick_30997 s) (pick_30995 s) Logic.eq_refl H30997 H30995.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   have H30989 : option_map candidate (source_30989 s) = pick_30989 s := route s (21887%num) _ (source_30996 s) (source_30995 s) (pick_30996 s) (pick_30995 s) G21887 H30996 H30995.
   have G19702 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 323)))) = active s (19702%num) by rewrite /active C19702.
   have H30993 : option_map candidate (source_30993 s) = pick_30993 s := route s (19702%num) _ (Some (Software (op5 s))) (source_30989 s) (Some (Store.acc (30994%num) s)) (pick_30989 s) G19702 H30994 H30989.
   have H30992 : option_map candidate (source_30992 s) = pick_30992 s := route s (19676%num) (active s (19676%num)) (source_30993 s) (source_30989 s) (pick_30993 s) (pick_30989 s) Logic.eq_refl H30993 H30989.
   have H30991 : option_map candidate (source_30991 s) = pick_30991 s := route s (19670%num) (active s (19670%num)) (source_30992 s) (source_30989 s) (pick_30992 s) (pick_30989 s) Logic.eq_refl H30992 H30989.
   have H30990 : option_map candidate (source_30990 s) = pick_30990 s := route s (19631%num) (active s (19631%num)) (source_30991 s) (source_30989 s) (pick_30991 s) (pick_30989 s) Logic.eq_refl H30991 H30989.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   have H30983 : option_map candidate (source_30983 s) = pick_30983 s := route s (19553%num) _ (source_30990 s) (source_30989 s) (pick_30990 s) (pick_30989 s) G19553 H30990 H30989.
   have H30986 : option_map candidate (source_30986 s) = pick_30986 s := route s (19455%num) (active s (19455%num)) (source_30988 s) (source_30983 s) (pick_30988 s) (pick_30983 s) Logic.eq_refl H30988 H30983.
   have H30985 : option_map candidate (source_30985 s) = pick_30985 s := route s (19449%num) (active s (19449%num)) (source_30987 s) (source_30986 s) (pick_30987 s) (pick_30986 s) Logic.eq_refl H30987 H30986.
   have H30984 : option_map candidate (source_30984 s) = pick_30984 s := route s (19320%num) (active s (19320%num)) (source_30985 s) (source_30983 s) (pick_30985 s) (pick_30983 s) Logic.eq_refl H30985 H30983.
   have H30982 : option_map candidate (source_30982 s) = pick_30982 s := route s (19315%num) (active s (19315%num)) (source_30984 s) (source_30983 s) (pick_30984 s) (pick_30983 s) Logic.eq_refl H30984 H30983.
   have H30981 : option_map candidate (source_30981 s) = pick_30981 s := route s (11610%num) (active s (11610%num)) (source_30982 s) None (pick_30982 s) None Logic.eq_refl H30982 H21035.
   exact H30981.
Qed.
Definition mtval_issue (s:Store.t) := if reset s then None else (choose s (77895%num) (choose s (77999%num) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None))) (choose s (78022%num) (Some (Fault (zeros 64))) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None))))) (choose s (78813%num) (Some (Fault (run_binop Bcat 25 39 (Store.acc (78827%num) s) (Store.acc (78821%num) s)))) (choose s (78833%num) (choose s (78850%num) (Some (Fault (norm (choose s (78345%num) (norm (choose s (75997%num) (run_binop Bcat 25 39 (Store.acc (78863%num) s) (Store.acc (78862%num) s)) (run_binop Bcat 25 39 (Store.acc (78859%num) s) (Store.acc (78858%num) s)))) (run_binop Bcat 25 39 (Store.acc (78853%num) s) (Store.acc (78843%num) s)))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))) then Some (Software (ex_request s)) else None)))).
Definition source_65192 (s:Store.t) : option command := branch (active s (65265%num)) None (Some (Fault (norm (low (size (Store.acc (70309%num) s) - 1) (Store.acc (70309%num) s))))).
Definition source_65039 (s:Store.t) : option command := branch (active s (65191%num)) (source_65192 s) None.
Definition source_65040 (s:Store.t) : option command := branch (active s (65116%num)) (source_65039 s) (Some (Fault (run_binop Bcat 63 1 (Store.acc (70325%num) s) (literal 1 [::false])))).
Definition source_65015 (s:Store.t) : option command := branch (active s (65038%num)) (source_65040 s) (source_65039 s).
Definition source_65029 (s:Store.t) : option command := branch (active s (65032%num)) (source_65015 s) (Some (Fault (norm (low (size (Store.acc (70344%num) s) - 1) (Store.acc (70344%num) s))))).
Definition source_65016 (s:Store.t) : option command := branch (active s (65028%num)) (source_65029 s) (source_65015 s).
Definition source_64989 (s:Store.t) : option command := branch (active s (65014%num)) (source_65016 s) (source_65015 s).
Definition source_65005 (s:Store.t) : option command := branch (active s (65008%num)) (source_64989 s) (Some (Fault (norm (low (size (Store.acc (70362%num) s) - 1) (Store.acc (70362%num) s))))).
Definition source_64990 (s:Store.t) : option command := branch (active s (65004%num)) (source_65005 s) (source_64989 s).
Definition source_64963 (s:Store.t) : option command := branch (active s (64988%num)) (source_64990 s) (source_64989 s).
Definition source_64979 (s:Store.t) : option command := branch (active s (64982%num)) (source_64963 s) (Some (Fault (norm (low (size (Store.acc (70380%num) s) - 1) (Store.acc (70380%num) s))))).
Definition source_64964 (s:Store.t) : option command := branch (active s (64978%num)) (source_64979 s) (source_64963 s).
Definition source_64937 (s:Store.t) : option command := branch (active s (64962%num)) (source_64964 s) (source_64963 s).
Definition source_64953 (s:Store.t) : option command := branch (active s (64956%num)) (source_64937 s) (Some (Fault (norm (low (size (Store.acc (70400%num) s) - 1) (Store.acc (70400%num) s))))).
Definition source_64938 (s:Store.t) : option command := branch (active s (64952%num)) (source_64953 s) (source_64937 s).
Definition source_64911 (s:Store.t) : option command := branch (active s (64936%num)) (source_64938 s) (source_64937 s).
Definition source_64927 (s:Store.t) : option command := branch (active s (64930%num)) (source_64911 s) (Some (Fault (norm (low (size (Store.acc (70420%num) s) - 1) (Store.acc (70420%num) s))))).
Definition source_64912 (s:Store.t) : option command := branch (active s (64926%num)) (source_64927 s) (source_64911 s).
Definition source_64885 (s:Store.t) : option command := branch (active s (64910%num)) (source_64912 s) (source_64911 s).
Definition source_64901 (s:Store.t) : option command := branch (active s (64904%num)) (source_64885 s) (Some (Fault (norm (low (size (Store.acc (70438%num) s) - 1) (Store.acc (70438%num) s))))).
Definition source_64886 (s:Store.t) : option command := branch (active s (64900%num)) (source_64901 s) (source_64885 s).
Definition source_41194 (s:Store.t) : option command := branch (active s (64884%num)) (source_64886 s) (source_64885 s).
Definition source_41197 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op0 s))) (source_41194 s).
Definition source_41196 (s:Store.t) : option command := branch (active s (30706%num)) (source_41197 s) (source_41194 s).
Definition source_41195 (s:Store.t) : option command := branch (active s (30666%num)) (source_41196 s) (source_41194 s).
Definition source_41188 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) (source_41195 s) (source_41194 s).
Definition source_41192 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op1 s))) (source_41188 s).
Definition source_41191 (s:Store.t) : option command := branch (active s (28545%num)) (source_41192 s) (source_41188 s).
Definition source_41190 (s:Store.t) : option command := branch (active s (28538%num)) (source_41191 s) (source_41188 s).
Definition source_41189 (s:Store.t) : option command := branch (active s (28500%num)) (source_41190 s) (source_41188 s).
Definition source_41182 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) (source_41189 s) (source_41188 s).
Definition source_41186 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op2 s))) (source_41182 s).
Definition source_41185 (s:Store.t) : option command := branch (active s (26375%num)) (source_41186 s) (source_41182 s).
Definition source_41184 (s:Store.t) : option command := branch (active s (26368%num)) (source_41185 s) (source_41182 s).
Definition source_41183 (s:Store.t) : option command := branch (active s (26329%num)) (source_41184 s) (source_41182 s).
Definition source_41177 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) (source_41183 s) (source_41182 s).
Definition source_41180 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op3 s))) (source_41177 s).
Definition source_41179 (s:Store.t) : option command := branch (active s (24168%num)) (source_41180 s) (source_41177 s).
Definition source_41178 (s:Store.t) : option command := branch (active s (24129%num)) (source_41179 s) (source_41177 s).
Definition source_41171 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) (source_41178 s) (source_41177 s).
Definition source_41175 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op4 s))) (source_41171 s).
Definition source_41174 (s:Store.t) : option command := branch (active s (22008%num)) (source_41175 s) (source_41171 s).
Definition source_41173 (s:Store.t) : option command := branch (active s (22003%num)) (source_41174 s) (source_41171 s).
Definition source_41172 (s:Store.t) : option command := branch (active s (21965%num)) (source_41173 s) (source_41171 s).
Definition source_41165 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) (source_41172 s) (source_41171 s).
Definition source_41169 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) (Some (Software (op5 s))) (source_41165 s).
Definition source_41168 (s:Store.t) : option command := branch (active s (19676%num)) (source_41169 s) (source_41165 s).
Definition source_41167 (s:Store.t) : option command := branch (active s (19670%num)) (source_41168 s) (source_41165 s).
Definition source_41166 (s:Store.t) : option command := branch (active s (19631%num)) (source_41167 s) (source_41165 s).
Definition source_41125 (s:Store.t) : option command := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) (source_41166 s) (source_41165 s).
Definition source_41152 (s:Store.t) : option command := branch (active s (41154%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))).
Definition source_41150 (s:Store.t) : option command := branch (active s (41153%num)) (Some (Fault (Store.acc (13837%num) s))) (source_41152 s).
Definition source_41147 (s:Store.t) : option command := branch (active s (41151%num)) (Some (Fault (zeros 64))) (source_41150 s).
Definition source_41145 (s:Store.t) : option command := branch (active s (41149%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_41147 s).
Definition source_41129 (s:Store.t) : option command := branch (active s (41146%num)) (Some (Fault (zeros 64))) (source_41145 s).
Definition source_41138 (s:Store.t) : option command := branch (active s (41140%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))).
Definition source_41136 (s:Store.t) : option command := branch (active s (41139%num)) (Some (Fault (Store.acc (13837%num) s))) (source_41138 s).
Definition source_41133 (s:Store.t) : option command := branch (active s (41137%num)) (Some (Fault (zeros 64))) (source_41136 s).
Definition source_41131 (s:Store.t) : option command := branch (active s (41135%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_41133 s).
Definition source_41130 (s:Store.t) : option command := branch (active s (41132%num)) (Some (Fault (zeros 64))) (source_41131 s).
Definition source_41128 (s:Store.t) : option command := branch (active s (19334%num)) (source_41130 s) (source_41125 s).
Definition source_41127 (s:Store.t) : option command := branch (active s (19328%num)) (source_41129 s) (source_41128 s).
Definition source_41126 (s:Store.t) : option command := branch (active s (19320%num)) (source_41125 s) (source_41127 s).
Definition source_41124 (s:Store.t) : option command := branch (active s (19315%num)) (source_41126 s) (source_41125 s).
Definition source_41123 (s:Store.t) : option command := branch (active s (11610%num)) (source_41124 s) None.
Definition mtval_reference := source_41123.
Lemma mtval_projection s : operands s -> mtval_effects s ->
 option_map candidate (mtval_issue s) = issue s mtval_port /\
 option_map candidate (mtval_reference s) = mtval_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41170 [M41176 [M41181 [M41187 [M41193 [M41225 [M65266 [M65117 [M65033 [M65009 [M64983 [M64957 [M64931 [M64905 [M41148 [M41134 [M78800 [M78837 [M79022 [C20422 [C22754 [C24916 [C27121 [C29291 [C41122 [G79023 Wide]]]]]]]]]]]]]]]]]]]]]]]]]].
 split.
 - unfold issue,mtval_issue,mtval_port.
   case: (reset s); first reflexivity.
   rewrite !through. unfold choose,active.
   rewrite G79023 M79022 M78837 M78800 DUT.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 835))))); reflexivity.
 - have H21500 : option_map candidate None = None by reflexivity.
   have H0 : option_map candidate (Some (Fault (zeros 64))) = Some (zeros 64) by reflexivity.
   have H41170 : option_map candidate (Some (Software (op5 s))) = (Some (Store.acc (41170%num) s)) by rewrite M41170 R5.
   have H41176 : option_map candidate (Some (Software (op4 s))) = (Some (Store.acc (41176%num) s)) by rewrite M41176 R4.
   have H41181 : option_map candidate (Some (Software (op3 s))) = (Some (Store.acc (41181%num) s)) by rewrite M41181 R3.
   have H41187 : option_map candidate (Some (Software (op2 s))) = (Some (Store.acc (41187%num) s)) by rewrite M41187 R2.
   have H41193 : option_map candidate (Some (Software (op1 s))) = (Some (Store.acc (41193%num) s)) by rewrite M41193 R1.
   have H41225 : option_map candidate (Some (Software (op0 s))) = (Some (Store.acc (41225%num) s)) by rewrite M41225 R0.
   have H65266 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70309%num) s) - 1) (Store.acc (70309%num) s))))) = (Some (Store.acc (65266%num) s)) by rewrite M65266.
   have H65117 : option_map candidate (Some (Fault (run_binop Bcat 63 1 (Store.acc (70325%num) s) (literal 1 [::false])))) = (Some (Store.acc (65117%num) s)) by rewrite M65117.
   have H65033 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70344%num) s) - 1) (Store.acc (70344%num) s))))) = (Some (Store.acc (65033%num) s)) by rewrite M65033.
   have H65009 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70362%num) s) - 1) (Store.acc (70362%num) s))))) = (Some (Store.acc (65009%num) s)) by rewrite M65009.
   have H64983 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70380%num) s) - 1) (Store.acc (70380%num) s))))) = (Some (Store.acc (64983%num) s)) by rewrite M64983.
   have H64957 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70400%num) s) - 1) (Store.acc (70400%num) s))))) = (Some (Store.acc (64957%num) s)) by rewrite M64957.
   have H64931 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70420%num) s) - 1) (Store.acc (70420%num) s))))) = (Some (Store.acc (64931%num) s)) by rewrite M64931.
   have H64905 : option_map candidate (Some (Fault (norm (low (size (Store.acc (70438%num) s) - 1) (Store.acc (70438%num) s))))) = (Some (Store.acc (64905%num) s)) by rewrite M64905.
   have H41148 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (41148%num) s))) by rewrite M41148.
   have H13837 : option_map candidate (Some (Fault (Store.acc (13837%num) s))) = (Some (Store.acc (13837%num) s)) by reflexivity.
   have H13840 : option_map candidate (Some (Fault (Store.acc (13840%num) s))) = (Some (Store.acc (13840%num) s)) by reflexivity.
   have H41134 : option_map candidate (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) = (Some (zext 32 (Store.acc (41134%num) s))) by rewrite M41134.
   have H65192 : option_map candidate (source_65192 s) = pick_65192 s := route s (65265%num) (active s (65265%num)) None (Some (Fault (norm (low (size (Store.acc (70309%num) s) - 1) (Store.acc (70309%num) s))))) None (Some (Store.acc (65266%num) s)) Logic.eq_refl H21500 H65266.
   have H65039 : option_map candidate (source_65039 s) = pick_65039 s := route s (65191%num) (active s (65191%num)) (source_65192 s) None (pick_65192 s) None Logic.eq_refl H65192 H21500.
   have H65040 : option_map candidate (source_65040 s) = pick_65040 s := route s (65116%num) (active s (65116%num)) (source_65039 s) (Some (Fault (run_binop Bcat 63 1 (Store.acc (70325%num) s) (literal 1 [::false])))) (pick_65039 s) (Some (Store.acc (65117%num) s)) Logic.eq_refl H65039 H65117.
   have H65015 : option_map candidate (source_65015 s) = pick_65015 s := route s (65038%num) (active s (65038%num)) (source_65040 s) (source_65039 s) (pick_65040 s) (pick_65039 s) Logic.eq_refl H65040 H65039.
   have H65029 : option_map candidate (source_65029 s) = pick_65029 s := route s (65032%num) (active s (65032%num)) (source_65015 s) (Some (Fault (norm (low (size (Store.acc (70344%num) s) - 1) (Store.acc (70344%num) s))))) (pick_65015 s) (Some (Store.acc (65033%num) s)) Logic.eq_refl H65015 H65033.
   have H65016 : option_map candidate (source_65016 s) = pick_65016 s := route s (65028%num) (active s (65028%num)) (source_65029 s) (source_65015 s) (pick_65029 s) (pick_65015 s) Logic.eq_refl H65029 H65015.
   have H64989 : option_map candidate (source_64989 s) = pick_64989 s := route s (65014%num) (active s (65014%num)) (source_65016 s) (source_65015 s) (pick_65016 s) (pick_65015 s) Logic.eq_refl H65016 H65015.
   have H65005 : option_map candidate (source_65005 s) = pick_65005 s := route s (65008%num) (active s (65008%num)) (source_64989 s) (Some (Fault (norm (low (size (Store.acc (70362%num) s) - 1) (Store.acc (70362%num) s))))) (pick_64989 s) (Some (Store.acc (65009%num) s)) Logic.eq_refl H64989 H65009.
   have H64990 : option_map candidate (source_64990 s) = pick_64990 s := route s (65004%num) (active s (65004%num)) (source_65005 s) (source_64989 s) (pick_65005 s) (pick_64989 s) Logic.eq_refl H65005 H64989.
   have H64963 : option_map candidate (source_64963 s) = pick_64963 s := route s (64988%num) (active s (64988%num)) (source_64990 s) (source_64989 s) (pick_64990 s) (pick_64989 s) Logic.eq_refl H64990 H64989.
   have H64979 : option_map candidate (source_64979 s) = pick_64979 s := route s (64982%num) (active s (64982%num)) (source_64963 s) (Some (Fault (norm (low (size (Store.acc (70380%num) s) - 1) (Store.acc (70380%num) s))))) (pick_64963 s) (Some (Store.acc (64983%num) s)) Logic.eq_refl H64963 H64983.
   have H64964 : option_map candidate (source_64964 s) = pick_64964 s := route s (64978%num) (active s (64978%num)) (source_64979 s) (source_64963 s) (pick_64979 s) (pick_64963 s) Logic.eq_refl H64979 H64963.
   have H64937 : option_map candidate (source_64937 s) = pick_64937 s := route s (64962%num) (active s (64962%num)) (source_64964 s) (source_64963 s) (pick_64964 s) (pick_64963 s) Logic.eq_refl H64964 H64963.
   have H64953 : option_map candidate (source_64953 s) = pick_64953 s := route s (64956%num) (active s (64956%num)) (source_64937 s) (Some (Fault (norm (low (size (Store.acc (70400%num) s) - 1) (Store.acc (70400%num) s))))) (pick_64937 s) (Some (Store.acc (64957%num) s)) Logic.eq_refl H64937 H64957.
   have H64938 : option_map candidate (source_64938 s) = pick_64938 s := route s (64952%num) (active s (64952%num)) (source_64953 s) (source_64937 s) (pick_64953 s) (pick_64937 s) Logic.eq_refl H64953 H64937.
   have H64911 : option_map candidate (source_64911 s) = pick_64911 s := route s (64936%num) (active s (64936%num)) (source_64938 s) (source_64937 s) (pick_64938 s) (pick_64937 s) Logic.eq_refl H64938 H64937.
   have H64927 : option_map candidate (source_64927 s) = pick_64927 s := route s (64930%num) (active s (64930%num)) (source_64911 s) (Some (Fault (norm (low (size (Store.acc (70420%num) s) - 1) (Store.acc (70420%num) s))))) (pick_64911 s) (Some (Store.acc (64931%num) s)) Logic.eq_refl H64911 H64931.
   have H64912 : option_map candidate (source_64912 s) = pick_64912 s := route s (64926%num) (active s (64926%num)) (source_64927 s) (source_64911 s) (pick_64927 s) (pick_64911 s) Logic.eq_refl H64927 H64911.
   have H64885 : option_map candidate (source_64885 s) = pick_64885 s := route s (64910%num) (active s (64910%num)) (source_64912 s) (source_64911 s) (pick_64912 s) (pick_64911 s) Logic.eq_refl H64912 H64911.
   have H64901 : option_map candidate (source_64901 s) = pick_64901 s := route s (64904%num) (active s (64904%num)) (source_64885 s) (Some (Fault (norm (low (size (Store.acc (70438%num) s) - 1) (Store.acc (70438%num) s))))) (pick_64885 s) (Some (Store.acc (64905%num) s)) Logic.eq_refl H64885 H64905.
   have H64886 : option_map candidate (source_64886 s) = pick_64886 s := route s (64900%num) (active s (64900%num)) (source_64901 s) (source_64885 s) (pick_64901 s) (pick_64885 s) Logic.eq_refl H64901 H64885.
   have H41194 : option_map candidate (source_41194 s) = pick_41194 s := route s (64884%num) (active s (64884%num)) (source_64886 s) (source_64885 s) (pick_64886 s) (pick_64885 s) Logic.eq_refl H64886 H64885.
   have G41122 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (41122%num) by rewrite /active C41122.
   have H41197 : option_map candidate (source_41197 s) = pick_41197 s := route s (41122%num) _ (Some (Software (op0 s))) (source_41194 s) (Some (Store.acc (41225%num) s)) (pick_41194 s) G41122 H41225 H41194.
   have H41196 : option_map candidate (source_41196 s) = pick_41196 s := route s (30706%num) (active s (30706%num)) (source_41197 s) (source_41194 s) (pick_41197 s) (pick_41194 s) Logic.eq_refl H41197 H41194.
   have H41195 : option_map candidate (source_41195 s) = pick_41195 s := route s (30666%num) (active s (30666%num)) (source_41196 s) (source_41194 s) (pick_41196 s) (pick_41194 s) Logic.eq_refl H41196 H41194.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   have H41188 : option_map candidate (source_41188 s) = pick_41188 s := route s (30588%num) _ (source_41195 s) (source_41194 s) (pick_41195 s) (pick_41194 s) G30588 H41195 H41194.
   have G29291 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (29291%num) by rewrite /active C29291.
   have H41192 : option_map candidate (source_41192 s) = pick_41192 s := route s (29291%num) _ (Some (Software (op1 s))) (source_41188 s) (Some (Store.acc (41193%num) s)) (pick_41188 s) G29291 H41193 H41188.
   have H41191 : option_map candidate (source_41191 s) = pick_41191 s := route s (28545%num) (active s (28545%num)) (source_41192 s) (source_41188 s) (pick_41192 s) (pick_41188 s) Logic.eq_refl H41192 H41188.
   have H41190 : option_map candidate (source_41190 s) = pick_41190 s := route s (28538%num) (active s (28538%num)) (source_41191 s) (source_41188 s) (pick_41191 s) (pick_41188 s) Logic.eq_refl H41191 H41188.
   have H41189 : option_map candidate (source_41189 s) = pick_41189 s := route s (28500%num) (active s (28500%num)) (source_41190 s) (source_41188 s) (pick_41190 s) (pick_41188 s) Logic.eq_refl H41190 H41188.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   have H41182 : option_map candidate (source_41182 s) = pick_41182 s := route s (28418%num) _ (source_41189 s) (source_41188 s) (pick_41189 s) (pick_41188 s) G28418 H41189 H41188.
   have G27121 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (27121%num) by rewrite /active C27121.
   have H41186 : option_map candidate (source_41186 s) = pick_41186 s := route s (27121%num) _ (Some (Software (op2 s))) (source_41182 s) (Some (Store.acc (41187%num) s)) (pick_41182 s) G27121 H41187 H41182.
   have H41185 : option_map candidate (source_41185 s) = pick_41185 s := route s (26375%num) (active s (26375%num)) (source_41186 s) (source_41182 s) (pick_41186 s) (pick_41182 s) Logic.eq_refl H41186 H41182.
   have H41184 : option_map candidate (source_41184 s) = pick_41184 s := route s (26368%num) (active s (26368%num)) (source_41185 s) (source_41182 s) (pick_41185 s) (pick_41182 s) Logic.eq_refl H41185 H41182.
   have H41183 : option_map candidate (source_41183 s) = pick_41183 s := route s (26329%num) (active s (26329%num)) (source_41184 s) (source_41182 s) (pick_41184 s) (pick_41182 s) Logic.eq_refl H41184 H41182.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   have H41177 : option_map candidate (source_41177 s) = pick_41177 s := route s (26247%num) _ (source_41183 s) (source_41182 s) (pick_41183 s) (pick_41182 s) G26247 H41183 H41182.
   have G24916 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (24916%num) by rewrite /active C24916.
   have H41180 : option_map candidate (source_41180 s) = pick_41180 s := route s (24916%num) _ (Some (Software (op3 s))) (source_41177 s) (Some (Store.acc (41181%num) s)) (pick_41177 s) G24916 H41181 H41177.
   have H41179 : option_map candidate (source_41179 s) = pick_41179 s := route s (24168%num) (active s (24168%num)) (source_41180 s) (source_41177 s) (pick_41180 s) (pick_41177 s) Logic.eq_refl H41180 H41177.
   have H41178 : option_map candidate (source_41178 s) = pick_41178 s := route s (24129%num) (active s (24129%num)) (source_41179 s) (source_41177 s) (pick_41179 s) (pick_41177 s) Logic.eq_refl H41179 H41177.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   have H41171 : option_map candidate (source_41171 s) = pick_41171 s := route s (24051%num) _ (source_41178 s) (source_41177 s) (pick_41178 s) (pick_41177 s) G24051 H41178 H41177.
   have G22754 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (22754%num) by rewrite /active C22754.
   have H41175 : option_map candidate (source_41175 s) = pick_41175 s := route s (22754%num) _ (Some (Software (op4 s))) (source_41171 s) (Some (Store.acc (41176%num) s)) (pick_41171 s) G22754 H41176 H41171.
   have H41174 : option_map candidate (source_41174 s) = pick_41174 s := route s (22008%num) (active s (22008%num)) (source_41175 s) (source_41171 s) (pick_41175 s) (pick_41171 s) Logic.eq_refl H41175 H41171.
   have H41173 : option_map candidate (source_41173 s) = pick_41173 s := route s (22003%num) (active s (22003%num)) (source_41174 s) (source_41171 s) (pick_41174 s) (pick_41171 s) Logic.eq_refl H41174 H41171.
   have H41172 : option_map candidate (source_41172 s) = pick_41172 s := route s (21965%num) (active s (21965%num)) (source_41173 s) (source_41171 s) (pick_41173 s) (pick_41171 s) Logic.eq_refl H41173 H41171.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   have H41165 : option_map candidate (source_41165 s) = pick_41165 s := route s (21887%num) _ (source_41172 s) (source_41171 s) (pick_41172 s) (pick_41171 s) G21887 H41172 H41171.
   have G20422 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 835)))) = active s (20422%num) by rewrite /active C20422.
   have H41169 : option_map candidate (source_41169 s) = pick_41169 s := route s (20422%num) _ (Some (Software (op5 s))) (source_41165 s) (Some (Store.acc (41170%num) s)) (pick_41165 s) G20422 H41170 H41165.
   have H41168 : option_map candidate (source_41168 s) = pick_41168 s := route s (19676%num) (active s (19676%num)) (source_41169 s) (source_41165 s) (pick_41169 s) (pick_41165 s) Logic.eq_refl H41169 H41165.
   have H41167 : option_map candidate (source_41167 s) = pick_41167 s := route s (19670%num) (active s (19670%num)) (source_41168 s) (source_41165 s) (pick_41168 s) (pick_41165 s) Logic.eq_refl H41168 H41165.
   have H41166 : option_map candidate (source_41166 s) = pick_41166 s := route s (19631%num) (active s (19631%num)) (source_41167 s) (source_41165 s) (pick_41167 s) (pick_41165 s) Logic.eq_refl H41167 H41165.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   have H41125 : option_map candidate (source_41125 s) = pick_41125 s := route s (19553%num) _ (source_41166 s) (source_41165 s) (pick_41166 s) (pick_41165 s) G19553 H41166 H41165.
   have H41152 : option_map candidate (source_41152 s) = pick_41152 s := route s (41154%num) (active s (41154%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) (Some (Store.acc (13840%num) s)) (Some (zeros 64)) Logic.eq_refl H13840 H0.
   have H41150 : option_map candidate (source_41150 s) = pick_41150 s := route s (41153%num) (active s (41153%num)) (Some (Fault (Store.acc (13837%num) s))) (source_41152 s) (Some (Store.acc (13837%num) s)) (pick_41152 s) Logic.eq_refl H13837 H41152.
   have H41147 : option_map candidate (source_41147 s) = pick_41147 s := route s (41151%num) (active s (41151%num)) (Some (Fault (zeros 64))) (source_41150 s) (Some (zeros 64)) (pick_41150 s) Logic.eq_refl H0 H41150.
   have H41145 : option_map candidate (source_41145 s) = pick_41145 s := route s (41149%num) (active s (41149%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41163%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_41147 s) (Some (zext 32 (Store.acc (41148%num) s))) (pick_41147 s) Logic.eq_refl H41148 H41147.
   have H41129 : option_map candidate (source_41129 s) = pick_41129 s := route s (41146%num) (active s (41146%num)) (Some (Fault (zeros 64))) (source_41145 s) (Some (zeros 64)) (pick_41145 s) Logic.eq_refl H0 H41145.
   have H41138 : option_map candidate (source_41138 s) = pick_41138 s := route s (41140%num) (active s (41140%num)) (Some (Fault (Store.acc (13840%num) s))) (Some (Fault (zeros 64))) (Some (Store.acc (13840%num) s)) (Some (zeros 64)) Logic.eq_refl H13840 H0.
   have H41136 : option_map candidate (source_41136 s) = pick_41136 s := route s (41139%num) (active s (41139%num)) (Some (Fault (Store.acc (13837%num) s))) (source_41138 s) (Some (Store.acc (13837%num) s)) (pick_41138 s) Logic.eq_refl H13837 H41138.
   have H41133 : option_map candidate (source_41133 s) = pick_41133 s := route s (41137%num) (active s (41137%num)) (Some (Fault (zeros 64))) (source_41136 s) (Some (zeros 64)) (pick_41136 s) Logic.eq_refl H0 H41136.
   have H41131 : option_map candidate (source_41131 s) = pick_41131 s := route s (41135%num) (active s (41135%num)) (Some (Fault (zext 32 (LoCircuit.LoCircuit.fit (Fuint 32) (choose s (41143%num) (zext 16 (LoCircuit.LoCircuit.fit (Fuint 16) (extract 15 0 (Store.acc (19145%num) s)))) (LoCircuit.LoCircuit.fit (Fuint 32) (extract 31 0 (Store.acc (19145%num) s)))))))) (source_41133 s) (Some (zext 32 (Store.acc (41134%num) s))) (pick_41133 s) Logic.eq_refl H41134 H41133.
   have H41130 : option_map candidate (source_41130 s) = pick_41130 s := route s (41132%num) (active s (41132%num)) (Some (Fault (zeros 64))) (source_41131 s) (Some (zeros 64)) (pick_41131 s) Logic.eq_refl H0 H41131.
   have H41128 : option_map candidate (source_41128 s) = pick_41128 s := route s (19334%num) (active s (19334%num)) (source_41130 s) (source_41125 s) (pick_41130 s) (pick_41125 s) Logic.eq_refl H41130 H41125.
   have H41127 : option_map candidate (source_41127 s) = pick_41127 s := route s (19328%num) (active s (19328%num)) (source_41129 s) (source_41128 s) (pick_41129 s) (pick_41128 s) Logic.eq_refl H41129 H41128.
   have H41126 : option_map candidate (source_41126 s) = pick_41126 s := route s (19320%num) (active s (19320%num)) (source_41125 s) (source_41127 s) (pick_41125 s) (pick_41127 s) Logic.eq_refl H41125 H41127.
   have H41124 : option_map candidate (source_41124 s) = pick_41124 s := route s (19315%num) (active s (19315%num)) (source_41126 s) (source_41125 s) (pick_41126 s) (pick_41125 s) Logic.eq_refl H41126 H41125.
   have H41123 : option_map candidate (source_41123 s) = pick_41123 s := route s (11610%num) (active s (11610%num)) (source_41124 s) None (pick_41124 s) None Logic.eq_refl H41124 H21500.
   exact H41123.
Qed.
(* The uncommitted reference has no write.  The DUT arbitration has
   already selected the destination and data, including all priorities. *)
Definition preserved x v f :=
 f x = None \/ f x = Some (Fault (read x v)).
Definition replayed x :=
 preserved x 76569%num stval_issue /\ preserved x 76579%num mtval_issue.
Lemma replay_preserves x v f : preserved x v f -> corresponds (Some x) v f None.
Proof.
 move=> [Off|Held];first by left.
 right. right. exists x. exact (conj Logic.eq_refl (conj Held Logic.eq_refl)).
Qed.
Print Assumptions replay_preserves.
End CSRPortValueInstructions.
