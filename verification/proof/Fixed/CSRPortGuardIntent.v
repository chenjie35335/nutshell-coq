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
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortReserved.
From NutFixed Require Import CSRPortGuardPolicy.
Module Instructions.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortGuardMasks CSRPortReserved.CSRPortReserved CSRPortArithmetic.CSRPortArithmetic CSRPortTrapLogic.CSRPortTrapLogic GroupWrites.
Import CSRPortGuardPolicy.CSRPortGuardPolicy.
Definition mepc_issue (s:Store.t) :=
 if reset s then None else
 (choose s (77895%num) (choose s (77999%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))))) then Some (Software (ex_request s)) else None) (Some (Trap (run_binop Bcat 25 39 (Store.acc (78023%num) s) (Store.acc (76034%num) s))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))))) then Some (Software (ex_request s)) else None)).
Definition mepc_reference (s:Store.t) : option command :=
 let e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op0 s))) None in
 let e45176 := branch (active s (30706%num)) e45177 None in
 let e45175 := branch (active s (30666%num)) e45176 None in
 let e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45175 None in
 let e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op1 s))) e45169 in
 let e45172 := branch (active s (28545%num)) e45173 e45169 in
 let e45171 := branch (active s (28538%num)) e45172 e45169 in
 let e45170 := branch (active s (28500%num)) e45171 e45169 in
 let e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45170 e45169 in
 let e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op2 s))) e45163 in
 let e45166 := branch (active s (26375%num)) e45167 e45163 in
 let e45165 := branch (active s (26368%num)) e45166 e45163 in
 let e45164 := branch (active s (26329%num)) e45165 e45163 in
 let e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45164 e45163 in
 let e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op3 s))) e45158 in
 let e45160 := branch (active s (24168%num)) e45161 e45158 in
 let e45159 := branch (active s (24129%num)) e45160 e45158 in
 let e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45159 e45158 in
 let e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op4 s))) e45152 in
 let e45155 := branch (active s (22008%num)) e45156 e45152 in
 let e45154 := branch (active s (22003%num)) e45155 e45152 in
 let e45153 := branch (active s (21965%num)) e45154 e45152 in
 let e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45153 e45152 in
 let e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op5 s))) e45146 in
 let e45149 := branch (active s (19676%num)) e45150 e45146 in
 let e45148 := branch (active s (19670%num)) e45149 e45146 in
 let e45147 := branch (active s (19631%num)) e45148 e45146 in
 let e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45147 e45146 in
 let e45139 := branch (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) e45136 in
 let e45138 := branch (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139 in
 let e45137 := branch (active s (19320%num)) e45136 e45138 in
 let e45135 := branch (active s (19315%num)) e45137 e45136 in
 let e45134 := branch (active s (11610%num)) e45135 None in
 e45134.
Lemma mepc_projection s : operands s -> mepc_effects s ->
 option_map (candidate EPC (Store.acc (76583%num) s)) (mepc_issue s) = issue s (79042%num) (79041%num) /\
 option_map (reference EPC (Store.acc (20529%num) s)) (mepc_reference s) = mepc_write s /\ size (Store.acc (20529%num) s) = 64.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M45151 [M45157 [M45162 [M45168 [M45174 [M45178 [M79029 [C20437 [C22769 [C24931 [C27136 [C29306 [C41415 [Gate [X77997 Wide]]]]]]]]]]]]]]].
 split.
 - unfold issue,mepc_issue. case: (reset s); first reflexivity.
   change (option_map (candidate EPC (Store.acc (76583%num) s)) (choose s (77895%num) (choose s (77999%num) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))))) then Some (Software (ex_request s)) else None) (Some (Trap (run_binop Bcat 25 39 (Store.acc (78023%num) s) (Store.acc (76034%num) s))))) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))))) then Some (Software (ex_request s)) else None)) = (choose s (77895%num) (choose s (77999%num) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None) (Some (Store.acc (78009%num) s))) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None))).
   unfold choose,active. rewrite Gate M79029 DUT.
   rewrite X77997.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 833))))); reflexivity.
 - split; last exact Wide. have H20529 : option_map (reference EPC (Store.acc (20529%num) s)) None = None by reflexivity.
   have H19147 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Trap (Store.acc (19147%num) s))) = (Some (Store.acc (19147%num) s)) by reflexivity.
   have H45151 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op5 s))) = Some (Store.acc (45151%num) s) by rewrite M45151 R5.
   have H45157 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op4 s))) = Some (Store.acc (45157%num) s) by rewrite M45157 R4.
   have H45162 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op3 s))) = Some (Store.acc (45162%num) s) by rewrite M45162 R3.
   have H45168 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op2 s))) = Some (Store.acc (45168%num) s) by rewrite M45168 R2.
   have H45174 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op1 s))) = Some (Store.acc (45174%num) s) by rewrite M45174 R1.
   have H45178 : option_map (reference EPC (Store.acc (20529%num) s)) (Some (Software (op0 s))) = Some (Store.acc (45178%num) s) by rewrite M45178 R0.
   have G41415 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (41415%num) by rewrite /active C41415.
   pose e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op0 s))) None.
   pose a45177 := choose s (41415%num) (Some (Store.acc (45178%num) s)) None.
   have H45177 : option_map (reference EPC (Store.acc (20529%num) s)) e45177 = a45177 := route (reference EPC (Store.acc (20529%num) s)) s (41415%num) _ (Some (Software (op0 s))) None (Some (Store.acc (45178%num) s)) None G41415 H45178 H20529.
   pose e45176 := branch (active s (30706%num)) e45177 None.
   pose a45176 := choose s (30706%num) a45177 None.
   have H45176 : option_map (reference EPC (Store.acc (20529%num) s)) e45176 = a45176 := route (reference EPC (Store.acc (20529%num) s)) s (30706%num) (active s (30706%num)) e45177 None a45177 None Logic.eq_refl H45177 H20529.
   pose e45175 := branch (active s (30666%num)) e45176 None.
   pose a45175 := choose s (30666%num) a45176 None.
   have H45175 : option_map (reference EPC (Store.acc (20529%num) s)) e45175 = a45175 := route (reference EPC (Store.acc (20529%num) s)) s (30666%num) (active s (30666%num)) e45176 None a45176 None Logic.eq_refl H45176 H20529.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e45175 None.
   pose a45169 := choose s (30588%num) a45175 None.
   have H45169 : option_map (reference EPC (Store.acc (20529%num) s)) e45169 = a45169 := route (reference EPC (Store.acc (20529%num) s)) s (30588%num) _ e45175 None a45175 None G30588 H45175 H20529.
   have G29306 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (29306%num) by rewrite /active C29306.
   pose e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op1 s))) e45169.
   pose a45173 := choose s (29306%num) (Some (Store.acc (45174%num) s)) a45169.
   have H45173 : option_map (reference EPC (Store.acc (20529%num) s)) e45173 = a45173 := route (reference EPC (Store.acc (20529%num) s)) s (29306%num) _ (Some (Software (op1 s))) e45169 (Some (Store.acc (45174%num) s)) a45169 G29306 H45174 H45169.
   pose e45172 := branch (active s (28545%num)) e45173 e45169.
   pose a45172 := choose s (28545%num) a45173 a45169.
   have H45172 : option_map (reference EPC (Store.acc (20529%num) s)) e45172 = a45172 := route (reference EPC (Store.acc (20529%num) s)) s (28545%num) (active s (28545%num)) e45173 e45169 a45173 a45169 Logic.eq_refl H45173 H45169.
   pose e45171 := branch (active s (28538%num)) e45172 e45169.
   pose a45171 := choose s (28538%num) a45172 a45169.
   have H45171 : option_map (reference EPC (Store.acc (20529%num) s)) e45171 = a45171 := route (reference EPC (Store.acc (20529%num) s)) s (28538%num) (active s (28538%num)) e45172 e45169 a45172 a45169 Logic.eq_refl H45172 H45169.
   pose e45170 := branch (active s (28500%num)) e45171 e45169.
   pose a45170 := choose s (28500%num) a45171 a45169.
   have H45170 : option_map (reference EPC (Store.acc (20529%num) s)) e45170 = a45170 := route (reference EPC (Store.acc (20529%num) s)) s (28500%num) (active s (28500%num)) e45171 e45169 a45171 a45169 Logic.eq_refl H45171 H45169.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e45170 e45169.
   pose a45163 := choose s (28418%num) a45170 a45169.
   have H45163 : option_map (reference EPC (Store.acc (20529%num) s)) e45163 = a45163 := route (reference EPC (Store.acc (20529%num) s)) s (28418%num) _ e45170 e45169 a45170 a45169 G28418 H45170 H45169.
   have G27136 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (27136%num) by rewrite /active C27136.
   pose e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op2 s))) e45163.
   pose a45167 := choose s (27136%num) (Some (Store.acc (45168%num) s)) a45163.
   have H45167 : option_map (reference EPC (Store.acc (20529%num) s)) e45167 = a45167 := route (reference EPC (Store.acc (20529%num) s)) s (27136%num) _ (Some (Software (op2 s))) e45163 (Some (Store.acc (45168%num) s)) a45163 G27136 H45168 H45163.
   pose e45166 := branch (active s (26375%num)) e45167 e45163.
   pose a45166 := choose s (26375%num) a45167 a45163.
   have H45166 : option_map (reference EPC (Store.acc (20529%num) s)) e45166 = a45166 := route (reference EPC (Store.acc (20529%num) s)) s (26375%num) (active s (26375%num)) e45167 e45163 a45167 a45163 Logic.eq_refl H45167 H45163.
   pose e45165 := branch (active s (26368%num)) e45166 e45163.
   pose a45165 := choose s (26368%num) a45166 a45163.
   have H45165 : option_map (reference EPC (Store.acc (20529%num) s)) e45165 = a45165 := route (reference EPC (Store.acc (20529%num) s)) s (26368%num) (active s (26368%num)) e45166 e45163 a45166 a45163 Logic.eq_refl H45166 H45163.
   pose e45164 := branch (active s (26329%num)) e45165 e45163.
   pose a45164 := choose s (26329%num) a45165 a45163.
   have H45164 : option_map (reference EPC (Store.acc (20529%num) s)) e45164 = a45164 := route (reference EPC (Store.acc (20529%num) s)) s (26329%num) (active s (26329%num)) e45165 e45163 a45165 a45163 Logic.eq_refl H45165 H45163.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e45164 e45163.
   pose a45158 := choose s (26247%num) a45164 a45163.
   have H45158 : option_map (reference EPC (Store.acc (20529%num) s)) e45158 = a45158 := route (reference EPC (Store.acc (20529%num) s)) s (26247%num) _ e45164 e45163 a45164 a45163 G26247 H45164 H45163.
   have G24931 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (24931%num) by rewrite /active C24931.
   pose e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op3 s))) e45158.
   pose a45161 := choose s (24931%num) (Some (Store.acc (45162%num) s)) a45158.
   have H45161 : option_map (reference EPC (Store.acc (20529%num) s)) e45161 = a45161 := route (reference EPC (Store.acc (20529%num) s)) s (24931%num) _ (Some (Software (op3 s))) e45158 (Some (Store.acc (45162%num) s)) a45158 G24931 H45162 H45158.
   pose e45160 := branch (active s (24168%num)) e45161 e45158.
   pose a45160 := choose s (24168%num) a45161 a45158.
   have H45160 : option_map (reference EPC (Store.acc (20529%num) s)) e45160 = a45160 := route (reference EPC (Store.acc (20529%num) s)) s (24168%num) (active s (24168%num)) e45161 e45158 a45161 a45158 Logic.eq_refl H45161 H45158.
   pose e45159 := branch (active s (24129%num)) e45160 e45158.
   pose a45159 := choose s (24129%num) a45160 a45158.
   have H45159 : option_map (reference EPC (Store.acc (20529%num) s)) e45159 = a45159 := route (reference EPC (Store.acc (20529%num) s)) s (24129%num) (active s (24129%num)) e45160 e45158 a45160 a45158 Logic.eq_refl H45160 H45158.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e45159 e45158.
   pose a45152 := choose s (24051%num) a45159 a45158.
   have H45152 : option_map (reference EPC (Store.acc (20529%num) s)) e45152 = a45152 := route (reference EPC (Store.acc (20529%num) s)) s (24051%num) _ e45159 e45158 a45159 a45158 G24051 H45159 H45158.
   have G22769 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (22769%num) by rewrite /active C22769.
   pose e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op4 s))) e45152.
   pose a45156 := choose s (22769%num) (Some (Store.acc (45157%num) s)) a45152.
   have H45156 : option_map (reference EPC (Store.acc (20529%num) s)) e45156 = a45156 := route (reference EPC (Store.acc (20529%num) s)) s (22769%num) _ (Some (Software (op4 s))) e45152 (Some (Store.acc (45157%num) s)) a45152 G22769 H45157 H45152.
   pose e45155 := branch (active s (22008%num)) e45156 e45152.
   pose a45155 := choose s (22008%num) a45156 a45152.
   have H45155 : option_map (reference EPC (Store.acc (20529%num) s)) e45155 = a45155 := route (reference EPC (Store.acc (20529%num) s)) s (22008%num) (active s (22008%num)) e45156 e45152 a45156 a45152 Logic.eq_refl H45156 H45152.
   pose e45154 := branch (active s (22003%num)) e45155 e45152.
   pose a45154 := choose s (22003%num) a45155 a45152.
   have H45154 : option_map (reference EPC (Store.acc (20529%num) s)) e45154 = a45154 := route (reference EPC (Store.acc (20529%num) s)) s (22003%num) (active s (22003%num)) e45155 e45152 a45155 a45152 Logic.eq_refl H45155 H45152.
   pose e45153 := branch (active s (21965%num)) e45154 e45152.
   pose a45153 := choose s (21965%num) a45154 a45152.
   have H45153 : option_map (reference EPC (Store.acc (20529%num) s)) e45153 = a45153 := route (reference EPC (Store.acc (20529%num) s)) s (21965%num) (active s (21965%num)) e45154 e45152 a45154 a45152 Logic.eq_refl H45154 H45152.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e45153 e45152.
   pose a45146 := choose s (21887%num) a45153 a45152.
   have H45146 : option_map (reference EPC (Store.acc (20529%num) s)) e45146 = a45146 := route (reference EPC (Store.acc (20529%num) s)) s (21887%num) _ e45153 e45152 a45153 a45152 G21887 H45153 H45152.
   have G20437 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) = active s (20437%num) by rewrite /active C20437.
   pose e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 833)))) (Some (Software (op5 s))) e45146.
   pose a45150 := choose s (20437%num) (Some (Store.acc (45151%num) s)) a45146.
   have H45150 : option_map (reference EPC (Store.acc (20529%num) s)) e45150 = a45150 := route (reference EPC (Store.acc (20529%num) s)) s (20437%num) _ (Some (Software (op5 s))) e45146 (Some (Store.acc (45151%num) s)) a45146 G20437 H45151 H45146.
   pose e45149 := branch (active s (19676%num)) e45150 e45146.
   pose a45149 := choose s (19676%num) a45150 a45146.
   have H45149 : option_map (reference EPC (Store.acc (20529%num) s)) e45149 = a45149 := route (reference EPC (Store.acc (20529%num) s)) s (19676%num) (active s (19676%num)) e45150 e45146 a45150 a45146 Logic.eq_refl H45150 H45146.
   pose e45148 := branch (active s (19670%num)) e45149 e45146.
   pose a45148 := choose s (19670%num) a45149 a45146.
   have H45148 : option_map (reference EPC (Store.acc (20529%num) s)) e45148 = a45148 := route (reference EPC (Store.acc (20529%num) s)) s (19670%num) (active s (19670%num)) e45149 e45146 a45149 a45146 Logic.eq_refl H45149 H45146.
   pose e45147 := branch (active s (19631%num)) e45148 e45146.
   pose a45147 := choose s (19631%num) a45148 a45146.
   have H45147 : option_map (reference EPC (Store.acc (20529%num) s)) e45147 = a45147 := route (reference EPC (Store.acc (20529%num) s)) s (19631%num) (active s (19631%num)) e45148 e45146 a45148 a45146 Logic.eq_refl H45148 H45146.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e45147 e45146.
   pose a45136 := choose s (19553%num) a45147 a45146.
   have H45136 : option_map (reference EPC (Store.acc (20529%num) s)) e45136 = a45136 := route (reference EPC (Store.acc (20529%num) s)) s (19553%num) _ e45147 e45146 a45147 a45146 G19553 H45147 H45146.
   pose e45139 := branch (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) e45136.
   pose a45139 := choose s (19334%num) (Some (Store.acc (19147%num) s)) a45136.
   have H45139 : option_map (reference EPC (Store.acc (20529%num) s)) e45139 = a45139 := route (reference EPC (Store.acc (20529%num) s)) s (19334%num) (active s (19334%num)) (Some (Trap (Store.acc (19147%num) s))) e45136 (Some (Store.acc (19147%num) s)) a45136 Logic.eq_refl H19147 H45136.
   pose e45138 := branch (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139.
   pose a45138 := choose s (19328%num) (Some (Store.acc (19147%num) s)) a45139.
   have H45138 : option_map (reference EPC (Store.acc (20529%num) s)) e45138 = a45138 := route (reference EPC (Store.acc (20529%num) s)) s (19328%num) (active s (19328%num)) (Some (Trap (Store.acc (19147%num) s))) e45139 (Some (Store.acc (19147%num) s)) a45139 Logic.eq_refl H19147 H45139.
   pose e45137 := branch (active s (19320%num)) e45136 e45138.
   pose a45137 := choose s (19320%num) a45136 a45138.
   have H45137 : option_map (reference EPC (Store.acc (20529%num) s)) e45137 = a45137 := route (reference EPC (Store.acc (20529%num) s)) s (19320%num) (active s (19320%num)) e45136 e45138 a45136 a45138 Logic.eq_refl H45136 H45138.
   pose e45135 := branch (active s (19315%num)) e45137 e45136.
   pose a45135 := choose s (19315%num) a45137 a45136.
   have H45135 : option_map (reference EPC (Store.acc (20529%num) s)) e45135 = a45135 := route (reference EPC (Store.acc (20529%num) s)) s (19315%num) (active s (19315%num)) e45137 e45136 a45137 a45136 Logic.eq_refl H45137 H45136.
   pose e45134 := branch (active s (11610%num)) e45135 None.
   pose a45134 := choose s (11610%num) a45135 None.
   have H45134 : option_map (reference EPC (Store.acc (20529%num) s)) e45134 = a45134 := route (reference EPC (Store.acc (20529%num) s)) s (11610%num) (active s (11610%num)) e45135 None a45135 None Logic.eq_refl H45135 H20529.
   exact H45134.
Qed.
Definition mtvec_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 773))))) then Some (Software (ex_request s)) else None).
Definition mtvec_reference (s:Store.t) : option command :=
 let e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op0 s))) None in
 let e41524 := branch (active s (30706%num)) e41525 None in
 let e41523 := branch (active s (30666%num)) e41524 None in
 let e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41523 None in
 let e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op1 s))) e41517 in
 let e41520 := branch (active s (28545%num)) e41521 e41517 in
 let e41519 := branch (active s (28538%num)) e41520 e41517 in
 let e41518 := branch (active s (28500%num)) e41519 e41517 in
 let e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41518 e41517 in
 let e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op2 s))) e41511 in
 let e41514 := branch (active s (26375%num)) e41515 e41511 in
 let e41513 := branch (active s (26368%num)) e41514 e41511 in
 let e41512 := branch (active s (26329%num)) e41513 e41511 in
 let e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41512 e41511 in
 let e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op3 s))) e41506 in
 let e41508 := branch (active s (24168%num)) e41509 e41506 in
 let e41507 := branch (active s (24129%num)) e41508 e41506 in
 let e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41507 e41506 in
 let e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op4 s))) e41500 in
 let e41503 := branch (active s (22008%num)) e41504 e41500 in
 let e41502 := branch (active s (22003%num)) e41503 e41500 in
 let e41501 := branch (active s (21965%num)) e41502 e41500 in
 let e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41501 e41500 in
 let e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op5 s))) e41494 in
 let e41497 := branch (active s (19676%num)) e41498 e41494 in
 let e41496 := branch (active s (19670%num)) e41497 e41494 in
 let e41495 := branch (active s (19631%num)) e41496 e41494 in
 let e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41495 e41494 in
 let e41492 := branch (active s (11610%num)) e41493 None in
 e41492.
Lemma mtvec_projection s : operands s -> mtvec_effects s ->
 option_map (candidate VEC (Store.acc (76595%num) s)) (mtvec_issue s) = issue s (79154%num) (79153%num) /\
 option_map (reference VEC (Store.acc (19340%num) s)) (mtvec_reference s) = mtvec_write s /\ size (Store.acc (19340%num) s) = 64.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41499 [M41505 [M41510 [M41516 [M41522 [M41543 [M79141 [C20447 [C22779 [C24941 [C27146 [C29316 [C41491 [Gate Wide]]]]]]]]]]]]]].
 split.
 - unfold issue,mtvec_issue. case: (reset s); first reflexivity.
   change (option_map (candidate VEC (Store.acc (76595%num) s)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 773))))) then Some (Software (ex_request s)) else None) = (choose s (77895%num) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None))).
   unfold choose,active. rewrite Gate M79141 DUT.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 773))))); reflexivity.
 - split; last exact Wide. have H19340 : option_map (reference VEC (Store.acc (19340%num) s)) None = None by reflexivity.
   have H41499 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op5 s))) = Some (Store.acc (41499%num) s) by rewrite M41499 R5.
   have H41505 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op4 s))) = Some (Store.acc (41505%num) s) by rewrite M41505 R4.
   have H41510 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op3 s))) = Some (Store.acc (41510%num) s) by rewrite M41510 R3.
   have H41516 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op2 s))) = Some (Store.acc (41516%num) s) by rewrite M41516 R2.
   have H41522 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op1 s))) = Some (Store.acc (41522%num) s) by rewrite M41522 R1.
   have H41543 : option_map (reference VEC (Store.acc (19340%num) s)) (Some (Software (op0 s))) = Some (Store.acc (41543%num) s) by rewrite M41543 R0.
   have G41491 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (41491%num) by rewrite /active C41491.
   pose e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op0 s))) None.
   pose a41525 := choose s (41491%num) (Some (Store.acc (41543%num) s)) None.
   have H41525 : option_map (reference VEC (Store.acc (19340%num) s)) e41525 = a41525 := route (reference VEC (Store.acc (19340%num) s)) s (41491%num) _ (Some (Software (op0 s))) None (Some (Store.acc (41543%num) s)) None G41491 H41543 H19340.
   pose e41524 := branch (active s (30706%num)) e41525 None.
   pose a41524 := choose s (30706%num) a41525 None.
   have H41524 : option_map (reference VEC (Store.acc (19340%num) s)) e41524 = a41524 := route (reference VEC (Store.acc (19340%num) s)) s (30706%num) (active s (30706%num)) e41525 None a41525 None Logic.eq_refl H41525 H19340.
   pose e41523 := branch (active s (30666%num)) e41524 None.
   pose a41523 := choose s (30666%num) a41524 None.
   have H41523 : option_map (reference VEC (Store.acc (19340%num) s)) e41523 = a41523 := route (reference VEC (Store.acc (19340%num) s)) s (30666%num) (active s (30666%num)) e41524 None a41524 None Logic.eq_refl H41524 H19340.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41523 None.
   pose a41517 := choose s (30588%num) a41523 None.
   have H41517 : option_map (reference VEC (Store.acc (19340%num) s)) e41517 = a41517 := route (reference VEC (Store.acc (19340%num) s)) s (30588%num) _ e41523 None a41523 None G30588 H41523 H19340.
   have G29316 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (29316%num) by rewrite /active C29316.
   pose e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op1 s))) e41517.
   pose a41521 := choose s (29316%num) (Some (Store.acc (41522%num) s)) a41517.
   have H41521 : option_map (reference VEC (Store.acc (19340%num) s)) e41521 = a41521 := route (reference VEC (Store.acc (19340%num) s)) s (29316%num) _ (Some (Software (op1 s))) e41517 (Some (Store.acc (41522%num) s)) a41517 G29316 H41522 H41517.
   pose e41520 := branch (active s (28545%num)) e41521 e41517.
   pose a41520 := choose s (28545%num) a41521 a41517.
   have H41520 : option_map (reference VEC (Store.acc (19340%num) s)) e41520 = a41520 := route (reference VEC (Store.acc (19340%num) s)) s (28545%num) (active s (28545%num)) e41521 e41517 a41521 a41517 Logic.eq_refl H41521 H41517.
   pose e41519 := branch (active s (28538%num)) e41520 e41517.
   pose a41519 := choose s (28538%num) a41520 a41517.
   have H41519 : option_map (reference VEC (Store.acc (19340%num) s)) e41519 = a41519 := route (reference VEC (Store.acc (19340%num) s)) s (28538%num) (active s (28538%num)) e41520 e41517 a41520 a41517 Logic.eq_refl H41520 H41517.
   pose e41518 := branch (active s (28500%num)) e41519 e41517.
   pose a41518 := choose s (28500%num) a41519 a41517.
   have H41518 : option_map (reference VEC (Store.acc (19340%num) s)) e41518 = a41518 := route (reference VEC (Store.acc (19340%num) s)) s (28500%num) (active s (28500%num)) e41519 e41517 a41519 a41517 Logic.eq_refl H41519 H41517.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41518 e41517.
   pose a41511 := choose s (28418%num) a41518 a41517.
   have H41511 : option_map (reference VEC (Store.acc (19340%num) s)) e41511 = a41511 := route (reference VEC (Store.acc (19340%num) s)) s (28418%num) _ e41518 e41517 a41518 a41517 G28418 H41518 H41517.
   have G27146 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (27146%num) by rewrite /active C27146.
   pose e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op2 s))) e41511.
   pose a41515 := choose s (27146%num) (Some (Store.acc (41516%num) s)) a41511.
   have H41515 : option_map (reference VEC (Store.acc (19340%num) s)) e41515 = a41515 := route (reference VEC (Store.acc (19340%num) s)) s (27146%num) _ (Some (Software (op2 s))) e41511 (Some (Store.acc (41516%num) s)) a41511 G27146 H41516 H41511.
   pose e41514 := branch (active s (26375%num)) e41515 e41511.
   pose a41514 := choose s (26375%num) a41515 a41511.
   have H41514 : option_map (reference VEC (Store.acc (19340%num) s)) e41514 = a41514 := route (reference VEC (Store.acc (19340%num) s)) s (26375%num) (active s (26375%num)) e41515 e41511 a41515 a41511 Logic.eq_refl H41515 H41511.
   pose e41513 := branch (active s (26368%num)) e41514 e41511.
   pose a41513 := choose s (26368%num) a41514 a41511.
   have H41513 : option_map (reference VEC (Store.acc (19340%num) s)) e41513 = a41513 := route (reference VEC (Store.acc (19340%num) s)) s (26368%num) (active s (26368%num)) e41514 e41511 a41514 a41511 Logic.eq_refl H41514 H41511.
   pose e41512 := branch (active s (26329%num)) e41513 e41511.
   pose a41512 := choose s (26329%num) a41513 a41511.
   have H41512 : option_map (reference VEC (Store.acc (19340%num) s)) e41512 = a41512 := route (reference VEC (Store.acc (19340%num) s)) s (26329%num) (active s (26329%num)) e41513 e41511 a41513 a41511 Logic.eq_refl H41513 H41511.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41512 e41511.
   pose a41506 := choose s (26247%num) a41512 a41511.
   have H41506 : option_map (reference VEC (Store.acc (19340%num) s)) e41506 = a41506 := route (reference VEC (Store.acc (19340%num) s)) s (26247%num) _ e41512 e41511 a41512 a41511 G26247 H41512 H41511.
   have G24941 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (24941%num) by rewrite /active C24941.
   pose e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op3 s))) e41506.
   pose a41509 := choose s (24941%num) (Some (Store.acc (41510%num) s)) a41506.
   have H41509 : option_map (reference VEC (Store.acc (19340%num) s)) e41509 = a41509 := route (reference VEC (Store.acc (19340%num) s)) s (24941%num) _ (Some (Software (op3 s))) e41506 (Some (Store.acc (41510%num) s)) a41506 G24941 H41510 H41506.
   pose e41508 := branch (active s (24168%num)) e41509 e41506.
   pose a41508 := choose s (24168%num) a41509 a41506.
   have H41508 : option_map (reference VEC (Store.acc (19340%num) s)) e41508 = a41508 := route (reference VEC (Store.acc (19340%num) s)) s (24168%num) (active s (24168%num)) e41509 e41506 a41509 a41506 Logic.eq_refl H41509 H41506.
   pose e41507 := branch (active s (24129%num)) e41508 e41506.
   pose a41507 := choose s (24129%num) a41508 a41506.
   have H41507 : option_map (reference VEC (Store.acc (19340%num) s)) e41507 = a41507 := route (reference VEC (Store.acc (19340%num) s)) s (24129%num) (active s (24129%num)) e41508 e41506 a41508 a41506 Logic.eq_refl H41508 H41506.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41507 e41506.
   pose a41500 := choose s (24051%num) a41507 a41506.
   have H41500 : option_map (reference VEC (Store.acc (19340%num) s)) e41500 = a41500 := route (reference VEC (Store.acc (19340%num) s)) s (24051%num) _ e41507 e41506 a41507 a41506 G24051 H41507 H41506.
   have G22779 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (22779%num) by rewrite /active C22779.
   pose e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op4 s))) e41500.
   pose a41504 := choose s (22779%num) (Some (Store.acc (41505%num) s)) a41500.
   have H41504 : option_map (reference VEC (Store.acc (19340%num) s)) e41504 = a41504 := route (reference VEC (Store.acc (19340%num) s)) s (22779%num) _ (Some (Software (op4 s))) e41500 (Some (Store.acc (41505%num) s)) a41500 G22779 H41505 H41500.
   pose e41503 := branch (active s (22008%num)) e41504 e41500.
   pose a41503 := choose s (22008%num) a41504 a41500.
   have H41503 : option_map (reference VEC (Store.acc (19340%num) s)) e41503 = a41503 := route (reference VEC (Store.acc (19340%num) s)) s (22008%num) (active s (22008%num)) e41504 e41500 a41504 a41500 Logic.eq_refl H41504 H41500.
   pose e41502 := branch (active s (22003%num)) e41503 e41500.
   pose a41502 := choose s (22003%num) a41503 a41500.
   have H41502 : option_map (reference VEC (Store.acc (19340%num) s)) e41502 = a41502 := route (reference VEC (Store.acc (19340%num) s)) s (22003%num) (active s (22003%num)) e41503 e41500 a41503 a41500 Logic.eq_refl H41503 H41500.
   pose e41501 := branch (active s (21965%num)) e41502 e41500.
   pose a41501 := choose s (21965%num) a41502 a41500.
   have H41501 : option_map (reference VEC (Store.acc (19340%num) s)) e41501 = a41501 := route (reference VEC (Store.acc (19340%num) s)) s (21965%num) (active s (21965%num)) e41502 e41500 a41502 a41500 Logic.eq_refl H41502 H41500.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41501 e41500.
   pose a41494 := choose s (21887%num) a41501 a41500.
   have H41494 : option_map (reference VEC (Store.acc (19340%num) s)) e41494 = a41494 := route (reference VEC (Store.acc (19340%num) s)) s (21887%num) _ e41501 e41500 a41501 a41500 G21887 H41501 H41500.
   have G20447 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) = active s (20447%num) by rewrite /active C20447.
   pose e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 773)))) (Some (Software (op5 s))) e41494.
   pose a41498 := choose s (20447%num) (Some (Store.acc (41499%num) s)) a41494.
   have H41498 : option_map (reference VEC (Store.acc (19340%num) s)) e41498 = a41498 := route (reference VEC (Store.acc (19340%num) s)) s (20447%num) _ (Some (Software (op5 s))) e41494 (Some (Store.acc (41499%num) s)) a41494 G20447 H41499 H41494.
   pose e41497 := branch (active s (19676%num)) e41498 e41494.
   pose a41497 := choose s (19676%num) a41498 a41494.
   have H41497 : option_map (reference VEC (Store.acc (19340%num) s)) e41497 = a41497 := route (reference VEC (Store.acc (19340%num) s)) s (19676%num) (active s (19676%num)) e41498 e41494 a41498 a41494 Logic.eq_refl H41498 H41494.
   pose e41496 := branch (active s (19670%num)) e41497 e41494.
   pose a41496 := choose s (19670%num) a41497 a41494.
   have H41496 : option_map (reference VEC (Store.acc (19340%num) s)) e41496 = a41496 := route (reference VEC (Store.acc (19340%num) s)) s (19670%num) (active s (19670%num)) e41497 e41494 a41497 a41494 Logic.eq_refl H41497 H41494.
   pose e41495 := branch (active s (19631%num)) e41496 e41494.
   pose a41495 := choose s (19631%num) a41496 a41494.
   have H41495 : option_map (reference VEC (Store.acc (19340%num) s)) e41495 = a41495 := route (reference VEC (Store.acc (19340%num) s)) s (19631%num) (active s (19631%num)) e41496 e41494 a41496 a41494 Logic.eq_refl H41496 H41494.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41495 e41494.
   pose a41493 := choose s (19553%num) a41495 a41494.
   have H41493 : option_map (reference VEC (Store.acc (19340%num) s)) e41493 = a41493 := route (reference VEC (Store.acc (19340%num) s)) s (19553%num) _ e41495 e41494 a41495 a41494 G19553 H41495 H41494.
   pose e41492 := branch (active s (11610%num)) e41493 None.
   pose a41492 := choose s (11610%num) a41493 None.
   have H41492 : option_map (reference VEC (Store.acc (19340%num) s)) e41492 = a41492 := route (reference VEC (Store.acc (19340%num) s)) s (11610%num) (active s (11610%num)) e41493 None a41493 None Logic.eq_refl H41493 H19340.
   exact H41492.
Qed.
Definition mideleg_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 771))))) then Some (Software (ex_request s)) else None).
Definition mideleg_reference (s:Store.t) : option command :=
 let e30746 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op0 s))) None in
 let e30745 := branch (active s (30706%num)) e30746 None in
 let e30744 := branch (active s (30666%num)) e30745 None in
 let e30738 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30744 None in
 let e30742 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op1 s))) e30738 in
 let e30741 := branch (active s (28545%num)) e30742 e30738 in
 let e30740 := branch (active s (28538%num)) e30741 e30738 in
 let e30739 := branch (active s (28500%num)) e30740 e30738 in
 let e30732 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30739 e30738 in
 let e30736 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op2 s))) e30732 in
 let e30735 := branch (active s (26375%num)) e30736 e30732 in
 let e30734 := branch (active s (26368%num)) e30735 e30732 in
 let e30733 := branch (active s (26329%num)) e30734 e30732 in
 let e30727 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30733 e30732 in
 let e30730 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op3 s))) e30727 in
 let e30729 := branch (active s (24168%num)) e30730 e30727 in
 let e30728 := branch (active s (24129%num)) e30729 e30727 in
 let e30721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30728 e30727 in
 let e30725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op4 s))) e30721 in
 let e30724 := branch (active s (22008%num)) e30725 e30721 in
 let e30723 := branch (active s (22003%num)) e30724 e30721 in
 let e30722 := branch (active s (21965%num)) e30723 e30721 in
 let e30715 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30722 e30721 in
 let e30719 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op5 s))) e30715 in
 let e30718 := branch (active s (19676%num)) e30719 e30715 in
 let e30717 := branch (active s (19670%num)) e30718 e30715 in
 let e30716 := branch (active s (19631%num)) e30717 e30715 in
 let e30714 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30716 e30715 in
 let e30713 := branch (active s (11610%num)) e30714 None in
 e30713.
Lemma mideleg_projection s : operands s -> mideleg_effects s ->
 option_map (candidate IRQ (Store.acc (76589%num) s)) (mideleg_issue s) = issue s (79070%num) (79069%num) /\
 option_map (reference IRQ (Store.acc (21020%num) s)) (mideleg_reference s) = mideleg_write s /\ size (Store.acc (21020%num) s) = 64.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M30720 [M30726 [M30731 [M30737 [M30743 [M30769 [M79057 [C19680 [C22012 [C24174 [C26379 [C28549 [C30712 [Gate Wide]]]]]]]]]]]]]].
 split.
 - unfold issue,mideleg_issue. case: (reset s); first reflexivity.
   change (option_map (candidate IRQ (Store.acc (76589%num) s)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 771))))) then Some (Software (ex_request s)) else None) = (choose s (77895%num) (choose s (79070%num) (Some (Store.acc (79069%num) s)) None) (choose s (79070%num) (Some (Store.acc (79069%num) s)) None))).
   unfold choose,active. rewrite Gate M79057 DUT.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 771))))); reflexivity.
 - split; last exact Wide. have H21020 : option_map (reference IRQ (Store.acc (21020%num) s)) None = None by reflexivity.
   have H30720 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op5 s))) = Some (Store.acc (30720%num) s) by rewrite M30720 R5.
   have H30726 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op4 s))) = Some (Store.acc (30726%num) s) by rewrite M30726 R4.
   have H30731 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op3 s))) = Some (Store.acc (30731%num) s) by rewrite M30731 R3.
   have H30737 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op2 s))) = Some (Store.acc (30737%num) s) by rewrite M30737 R2.
   have H30743 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op1 s))) = Some (Store.acc (30743%num) s) by rewrite M30743 R1.
   have H30769 : option_map (reference IRQ (Store.acc (21020%num) s)) (Some (Software (op0 s))) = Some (Store.acc (30769%num) s) by rewrite M30769 R0.
   have G30712 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (30712%num) by rewrite /active C30712.
   pose e30746 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op0 s))) None.
   pose a30746 := choose s (30712%num) (Some (Store.acc (30769%num) s)) None.
   have H30746 : option_map (reference IRQ (Store.acc (21020%num) s)) e30746 = a30746 := route (reference IRQ (Store.acc (21020%num) s)) s (30712%num) _ (Some (Software (op0 s))) None (Some (Store.acc (30769%num) s)) None G30712 H30769 H21020.
   pose e30745 := branch (active s (30706%num)) e30746 None.
   pose a30745 := choose s (30706%num) a30746 None.
   have H30745 : option_map (reference IRQ (Store.acc (21020%num) s)) e30745 = a30745 := route (reference IRQ (Store.acc (21020%num) s)) s (30706%num) (active s (30706%num)) e30746 None a30746 None Logic.eq_refl H30746 H21020.
   pose e30744 := branch (active s (30666%num)) e30745 None.
   pose a30744 := choose s (30666%num) a30745 None.
   have H30744 : option_map (reference IRQ (Store.acc (21020%num) s)) e30744 = a30744 := route (reference IRQ (Store.acc (21020%num) s)) s (30666%num) (active s (30666%num)) e30745 None a30745 None Logic.eq_refl H30745 H21020.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e30738 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30744 None.
   pose a30738 := choose s (30588%num) a30744 None.
   have H30738 : option_map (reference IRQ (Store.acc (21020%num) s)) e30738 = a30738 := route (reference IRQ (Store.acc (21020%num) s)) s (30588%num) _ e30744 None a30744 None G30588 H30744 H21020.
   have G28549 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (28549%num) by rewrite /active C28549.
   pose e30742 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op1 s))) e30738.
   pose a30742 := choose s (28549%num) (Some (Store.acc (30743%num) s)) a30738.
   have H30742 : option_map (reference IRQ (Store.acc (21020%num) s)) e30742 = a30742 := route (reference IRQ (Store.acc (21020%num) s)) s (28549%num) _ (Some (Software (op1 s))) e30738 (Some (Store.acc (30743%num) s)) a30738 G28549 H30743 H30738.
   pose e30741 := branch (active s (28545%num)) e30742 e30738.
   pose a30741 := choose s (28545%num) a30742 a30738.
   have H30741 : option_map (reference IRQ (Store.acc (21020%num) s)) e30741 = a30741 := route (reference IRQ (Store.acc (21020%num) s)) s (28545%num) (active s (28545%num)) e30742 e30738 a30742 a30738 Logic.eq_refl H30742 H30738.
   pose e30740 := branch (active s (28538%num)) e30741 e30738.
   pose a30740 := choose s (28538%num) a30741 a30738.
   have H30740 : option_map (reference IRQ (Store.acc (21020%num) s)) e30740 = a30740 := route (reference IRQ (Store.acc (21020%num) s)) s (28538%num) (active s (28538%num)) e30741 e30738 a30741 a30738 Logic.eq_refl H30741 H30738.
   pose e30739 := branch (active s (28500%num)) e30740 e30738.
   pose a30739 := choose s (28500%num) a30740 a30738.
   have H30739 : option_map (reference IRQ (Store.acc (21020%num) s)) e30739 = a30739 := route (reference IRQ (Store.acc (21020%num) s)) s (28500%num) (active s (28500%num)) e30740 e30738 a30740 a30738 Logic.eq_refl H30740 H30738.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e30732 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30739 e30738.
   pose a30732 := choose s (28418%num) a30739 a30738.
   have H30732 : option_map (reference IRQ (Store.acc (21020%num) s)) e30732 = a30732 := route (reference IRQ (Store.acc (21020%num) s)) s (28418%num) _ e30739 e30738 a30739 a30738 G28418 H30739 H30738.
   have G26379 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (26379%num) by rewrite /active C26379.
   pose e30736 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op2 s))) e30732.
   pose a30736 := choose s (26379%num) (Some (Store.acc (30737%num) s)) a30732.
   have H30736 : option_map (reference IRQ (Store.acc (21020%num) s)) e30736 = a30736 := route (reference IRQ (Store.acc (21020%num) s)) s (26379%num) _ (Some (Software (op2 s))) e30732 (Some (Store.acc (30737%num) s)) a30732 G26379 H30737 H30732.
   pose e30735 := branch (active s (26375%num)) e30736 e30732.
   pose a30735 := choose s (26375%num) a30736 a30732.
   have H30735 : option_map (reference IRQ (Store.acc (21020%num) s)) e30735 = a30735 := route (reference IRQ (Store.acc (21020%num) s)) s (26375%num) (active s (26375%num)) e30736 e30732 a30736 a30732 Logic.eq_refl H30736 H30732.
   pose e30734 := branch (active s (26368%num)) e30735 e30732.
   pose a30734 := choose s (26368%num) a30735 a30732.
   have H30734 : option_map (reference IRQ (Store.acc (21020%num) s)) e30734 = a30734 := route (reference IRQ (Store.acc (21020%num) s)) s (26368%num) (active s (26368%num)) e30735 e30732 a30735 a30732 Logic.eq_refl H30735 H30732.
   pose e30733 := branch (active s (26329%num)) e30734 e30732.
   pose a30733 := choose s (26329%num) a30734 a30732.
   have H30733 : option_map (reference IRQ (Store.acc (21020%num) s)) e30733 = a30733 := route (reference IRQ (Store.acc (21020%num) s)) s (26329%num) (active s (26329%num)) e30734 e30732 a30734 a30732 Logic.eq_refl H30734 H30732.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e30727 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30733 e30732.
   pose a30727 := choose s (26247%num) a30733 a30732.
   have H30727 : option_map (reference IRQ (Store.acc (21020%num) s)) e30727 = a30727 := route (reference IRQ (Store.acc (21020%num) s)) s (26247%num) _ e30733 e30732 a30733 a30732 G26247 H30733 H30732.
   have G24174 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (24174%num) by rewrite /active C24174.
   pose e30730 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op3 s))) e30727.
   pose a30730 := choose s (24174%num) (Some (Store.acc (30731%num) s)) a30727.
   have H30730 : option_map (reference IRQ (Store.acc (21020%num) s)) e30730 = a30730 := route (reference IRQ (Store.acc (21020%num) s)) s (24174%num) _ (Some (Software (op3 s))) e30727 (Some (Store.acc (30731%num) s)) a30727 G24174 H30731 H30727.
   pose e30729 := branch (active s (24168%num)) e30730 e30727.
   pose a30729 := choose s (24168%num) a30730 a30727.
   have H30729 : option_map (reference IRQ (Store.acc (21020%num) s)) e30729 = a30729 := route (reference IRQ (Store.acc (21020%num) s)) s (24168%num) (active s (24168%num)) e30730 e30727 a30730 a30727 Logic.eq_refl H30730 H30727.
   pose e30728 := branch (active s (24129%num)) e30729 e30727.
   pose a30728 := choose s (24129%num) a30729 a30727.
   have H30728 : option_map (reference IRQ (Store.acc (21020%num) s)) e30728 = a30728 := route (reference IRQ (Store.acc (21020%num) s)) s (24129%num) (active s (24129%num)) e30729 e30727 a30729 a30727 Logic.eq_refl H30729 H30727.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e30721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30728 e30727.
   pose a30721 := choose s (24051%num) a30728 a30727.
   have H30721 : option_map (reference IRQ (Store.acc (21020%num) s)) e30721 = a30721 := route (reference IRQ (Store.acc (21020%num) s)) s (24051%num) _ e30728 e30727 a30728 a30727 G24051 H30728 H30727.
   have G22012 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (22012%num) by rewrite /active C22012.
   pose e30725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op4 s))) e30721.
   pose a30725 := choose s (22012%num) (Some (Store.acc (30726%num) s)) a30721.
   have H30725 : option_map (reference IRQ (Store.acc (21020%num) s)) e30725 = a30725 := route (reference IRQ (Store.acc (21020%num) s)) s (22012%num) _ (Some (Software (op4 s))) e30721 (Some (Store.acc (30726%num) s)) a30721 G22012 H30726 H30721.
   pose e30724 := branch (active s (22008%num)) e30725 e30721.
   pose a30724 := choose s (22008%num) a30725 a30721.
   have H30724 : option_map (reference IRQ (Store.acc (21020%num) s)) e30724 = a30724 := route (reference IRQ (Store.acc (21020%num) s)) s (22008%num) (active s (22008%num)) e30725 e30721 a30725 a30721 Logic.eq_refl H30725 H30721.
   pose e30723 := branch (active s (22003%num)) e30724 e30721.
   pose a30723 := choose s (22003%num) a30724 a30721.
   have H30723 : option_map (reference IRQ (Store.acc (21020%num) s)) e30723 = a30723 := route (reference IRQ (Store.acc (21020%num) s)) s (22003%num) (active s (22003%num)) e30724 e30721 a30724 a30721 Logic.eq_refl H30724 H30721.
   pose e30722 := branch (active s (21965%num)) e30723 e30721.
   pose a30722 := choose s (21965%num) a30723 a30721.
   have H30722 : option_map (reference IRQ (Store.acc (21020%num) s)) e30722 = a30722 := route (reference IRQ (Store.acc (21020%num) s)) s (21965%num) (active s (21965%num)) e30723 e30721 a30723 a30721 Logic.eq_refl H30723 H30721.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e30715 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30722 e30721.
   pose a30715 := choose s (21887%num) a30722 a30721.
   have H30715 : option_map (reference IRQ (Store.acc (21020%num) s)) e30715 = a30715 := route (reference IRQ (Store.acc (21020%num) s)) s (21887%num) _ e30722 e30721 a30722 a30721 G21887 H30722 H30721.
   have G19680 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) = active s (19680%num) by rewrite /active C19680.
   pose e30719 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 771)))) (Some (Software (op5 s))) e30715.
   pose a30719 := choose s (19680%num) (Some (Store.acc (30720%num) s)) a30715.
   have H30719 : option_map (reference IRQ (Store.acc (21020%num) s)) e30719 = a30719 := route (reference IRQ (Store.acc (21020%num) s)) s (19680%num) _ (Some (Software (op5 s))) e30715 (Some (Store.acc (30720%num) s)) a30715 G19680 H30720 H30715.
   pose e30718 := branch (active s (19676%num)) e30719 e30715.
   pose a30718 := choose s (19676%num) a30719 a30715.
   have H30718 : option_map (reference IRQ (Store.acc (21020%num) s)) e30718 = a30718 := route (reference IRQ (Store.acc (21020%num) s)) s (19676%num) (active s (19676%num)) e30719 e30715 a30719 a30715 Logic.eq_refl H30719 H30715.
   pose e30717 := branch (active s (19670%num)) e30718 e30715.
   pose a30717 := choose s (19670%num) a30718 a30715.
   have H30717 : option_map (reference IRQ (Store.acc (21020%num) s)) e30717 = a30717 := route (reference IRQ (Store.acc (21020%num) s)) s (19670%num) (active s (19670%num)) e30718 e30715 a30718 a30715 Logic.eq_refl H30718 H30715.
   pose e30716 := branch (active s (19631%num)) e30717 e30715.
   pose a30716 := choose s (19631%num) a30717 a30715.
   have H30716 : option_map (reference IRQ (Store.acc (21020%num) s)) e30716 = a30716 := route (reference IRQ (Store.acc (21020%num) s)) s (19631%num) (active s (19631%num)) e30717 e30715 a30717 a30715 Logic.eq_refl H30717 H30715.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e30714 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30716 e30715.
   pose a30714 := choose s (19553%num) a30716 a30715.
   have H30714 : option_map (reference IRQ (Store.acc (21020%num) s)) e30714 = a30714 := route (reference IRQ (Store.acc (21020%num) s)) s (19553%num) _ e30716 e30715 a30716 a30715 G19553 H30716 H30715.
   pose e30713 := branch (active s (11610%num)) e30714 None.
   pose a30713 := choose s (11610%num) a30714 None.
   have H30713 : option_map (reference IRQ (Store.acc (21020%num) s)) e30713 = a30713 := route (reference IRQ (Store.acc (21020%num) s)) s (11610%num) (active s (11610%num)) e30714 None a30714 None Logic.eq_refl H30714 H21020.
   exact H30713.
Qed.
Definition medeleg_issue (s:Store.t) :=
 if reset s then None else
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 770))))) then Some (Software (ex_request s)) else None).
Definition medeleg_reference (s:Store.t) : option command :=
 let e30810 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op0 s))) None in
 let e30809 := branch (active s (30706%num)) e30810 None in
 let e30808 := branch (active s (30666%num)) e30809 None in
 let e30802 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30808 None in
 let e30806 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op1 s))) e30802 in
 let e30805 := branch (active s (28545%num)) e30806 e30802 in
 let e30804 := branch (active s (28538%num)) e30805 e30802 in
 let e30803 := branch (active s (28500%num)) e30804 e30802 in
 let e30796 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30803 e30802 in
 let e30800 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op2 s))) e30796 in
 let e30799 := branch (active s (26375%num)) e30800 e30796 in
 let e30798 := branch (active s (26368%num)) e30799 e30796 in
 let e30797 := branch (active s (26329%num)) e30798 e30796 in
 let e30791 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30797 e30796 in
 let e30794 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op3 s))) e30791 in
 let e30793 := branch (active s (24168%num)) e30794 e30791 in
 let e30792 := branch (active s (24129%num)) e30793 e30791 in
 let e30785 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30792 e30791 in
 let e30789 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op4 s))) e30785 in
 let e30788 := branch (active s (22008%num)) e30789 e30785 in
 let e30787 := branch (active s (22003%num)) e30788 e30785 in
 let e30786 := branch (active s (21965%num)) e30787 e30785 in
 let e30779 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30786 e30785 in
 let e30783 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op5 s))) e30779 in
 let e30782 := branch (active s (19676%num)) e30783 e30779 in
 let e30781 := branch (active s (19670%num)) e30782 e30779 in
 let e30780 := branch (active s (19631%num)) e30781 e30779 in
 let e30778 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30780 e30779 in
 let e30777 := branch (active s (11610%num)) e30778 None in
 e30777.
Lemma medeleg_projection s : operands s -> medeleg_effects s ->
 option_map (candidate EXC (Store.acc (76591%num) s)) (medeleg_issue s) = issue s (79208%num) (79207%num) /\
 option_map (reference EXC (Store.acc (21023%num) s)) (medeleg_reference s) = medeleg_write s /\ size (Store.acc (21023%num) s) = 64.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M30784 [M30790 [M30795 [M30801 [M30807 [M30828 [M79195 [C19684 [C22016 [C24178 [C26383 [C28553 [C30776 [Gate Wide]]]]]]]]]]]]]].
 split.
 - unfold issue,medeleg_issue. case: (reset s); first reflexivity.
   change (option_map (candidate EXC (Store.acc (76591%num) s)) (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 770))))) then Some (Software (ex_request s)) else None) = (choose s (77895%num) (choose s (79208%num) (Some (Store.acc (79207%num) s)) None) (choose s (79208%num) (Some (Store.acc (79207%num) s)) None))).
   unfold choose,active. rewrite Gate M79195 DUT.
   case: (is_zero (Store.acc (77895%num) s)); case: (is_zero (Store.acc (77999%num) s)); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 770))))); reflexivity.
 - split; last exact Wide. have H21023 : option_map (reference EXC (Store.acc (21023%num) s)) None = None by reflexivity.
   have H30784 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op5 s))) = Some (Store.acc (30784%num) s) by rewrite M30784 R5.
   have H30790 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op4 s))) = Some (Store.acc (30790%num) s) by rewrite M30790 R4.
   have H30795 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op3 s))) = Some (Store.acc (30795%num) s) by rewrite M30795 R3.
   have H30801 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op2 s))) = Some (Store.acc (30801%num) s) by rewrite M30801 R2.
   have H30807 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op1 s))) = Some (Store.acc (30807%num) s) by rewrite M30807 R1.
   have H30828 : option_map (reference EXC (Store.acc (21023%num) s)) (Some (Software (op0 s))) = Some (Store.acc (30828%num) s) by rewrite M30828 R0.
   have G30776 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (30776%num) by rewrite /active C30776.
   pose e30810 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op0 s))) None.
   pose a30810 := choose s (30776%num) (Some (Store.acc (30828%num) s)) None.
   have H30810 : option_map (reference EXC (Store.acc (21023%num) s)) e30810 = a30810 := route (reference EXC (Store.acc (21023%num) s)) s (30776%num) _ (Some (Software (op0 s))) None (Some (Store.acc (30828%num) s)) None G30776 H30828 H21023.
   pose e30809 := branch (active s (30706%num)) e30810 None.
   pose a30809 := choose s (30706%num) a30810 None.
   have H30809 : option_map (reference EXC (Store.acc (21023%num) s)) e30809 = a30809 := route (reference EXC (Store.acc (21023%num) s)) s (30706%num) (active s (30706%num)) e30810 None a30810 None Logic.eq_refl H30810 H21023.
   pose e30808 := branch (active s (30666%num)) e30809 None.
   pose a30808 := choose s (30666%num) a30809 None.
   have H30808 : option_map (reference EXC (Store.acc (21023%num) s)) e30808 = a30808 := route (reference EXC (Store.acc (21023%num) s)) s (30666%num) (active s (30666%num)) e30809 None a30809 None Logic.eq_refl H30809 H21023.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e30802 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30808 None.
   pose a30802 := choose s (30588%num) a30808 None.
   have H30802 : option_map (reference EXC (Store.acc (21023%num) s)) e30802 = a30802 := route (reference EXC (Store.acc (21023%num) s)) s (30588%num) _ e30808 None a30808 None G30588 H30808 H21023.
   have G28553 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (28553%num) by rewrite /active C28553.
   pose e30806 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op1 s))) e30802.
   pose a30806 := choose s (28553%num) (Some (Store.acc (30807%num) s)) a30802.
   have H30806 : option_map (reference EXC (Store.acc (21023%num) s)) e30806 = a30806 := route (reference EXC (Store.acc (21023%num) s)) s (28553%num) _ (Some (Software (op1 s))) e30802 (Some (Store.acc (30807%num) s)) a30802 G28553 H30807 H30802.
   pose e30805 := branch (active s (28545%num)) e30806 e30802.
   pose a30805 := choose s (28545%num) a30806 a30802.
   have H30805 : option_map (reference EXC (Store.acc (21023%num) s)) e30805 = a30805 := route (reference EXC (Store.acc (21023%num) s)) s (28545%num) (active s (28545%num)) e30806 e30802 a30806 a30802 Logic.eq_refl H30806 H30802.
   pose e30804 := branch (active s (28538%num)) e30805 e30802.
   pose a30804 := choose s (28538%num) a30805 a30802.
   have H30804 : option_map (reference EXC (Store.acc (21023%num) s)) e30804 = a30804 := route (reference EXC (Store.acc (21023%num) s)) s (28538%num) (active s (28538%num)) e30805 e30802 a30805 a30802 Logic.eq_refl H30805 H30802.
   pose e30803 := branch (active s (28500%num)) e30804 e30802.
   pose a30803 := choose s (28500%num) a30804 a30802.
   have H30803 : option_map (reference EXC (Store.acc (21023%num) s)) e30803 = a30803 := route (reference EXC (Store.acc (21023%num) s)) s (28500%num) (active s (28500%num)) e30804 e30802 a30804 a30802 Logic.eq_refl H30804 H30802.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e30796 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30803 e30802.
   pose a30796 := choose s (28418%num) a30803 a30802.
   have H30796 : option_map (reference EXC (Store.acc (21023%num) s)) e30796 = a30796 := route (reference EXC (Store.acc (21023%num) s)) s (28418%num) _ e30803 e30802 a30803 a30802 G28418 H30803 H30802.
   have G26383 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (26383%num) by rewrite /active C26383.
   pose e30800 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op2 s))) e30796.
   pose a30800 := choose s (26383%num) (Some (Store.acc (30801%num) s)) a30796.
   have H30800 : option_map (reference EXC (Store.acc (21023%num) s)) e30800 = a30800 := route (reference EXC (Store.acc (21023%num) s)) s (26383%num) _ (Some (Software (op2 s))) e30796 (Some (Store.acc (30801%num) s)) a30796 G26383 H30801 H30796.
   pose e30799 := branch (active s (26375%num)) e30800 e30796.
   pose a30799 := choose s (26375%num) a30800 a30796.
   have H30799 : option_map (reference EXC (Store.acc (21023%num) s)) e30799 = a30799 := route (reference EXC (Store.acc (21023%num) s)) s (26375%num) (active s (26375%num)) e30800 e30796 a30800 a30796 Logic.eq_refl H30800 H30796.
   pose e30798 := branch (active s (26368%num)) e30799 e30796.
   pose a30798 := choose s (26368%num) a30799 a30796.
   have H30798 : option_map (reference EXC (Store.acc (21023%num) s)) e30798 = a30798 := route (reference EXC (Store.acc (21023%num) s)) s (26368%num) (active s (26368%num)) e30799 e30796 a30799 a30796 Logic.eq_refl H30799 H30796.
   pose e30797 := branch (active s (26329%num)) e30798 e30796.
   pose a30797 := choose s (26329%num) a30798 a30796.
   have H30797 : option_map (reference EXC (Store.acc (21023%num) s)) e30797 = a30797 := route (reference EXC (Store.acc (21023%num) s)) s (26329%num) (active s (26329%num)) e30798 e30796 a30798 a30796 Logic.eq_refl H30798 H30796.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e30791 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30797 e30796.
   pose a30791 := choose s (26247%num) a30797 a30796.
   have H30791 : option_map (reference EXC (Store.acc (21023%num) s)) e30791 = a30791 := route (reference EXC (Store.acc (21023%num) s)) s (26247%num) _ e30797 e30796 a30797 a30796 G26247 H30797 H30796.
   have G24178 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (24178%num) by rewrite /active C24178.
   pose e30794 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op3 s))) e30791.
   pose a30794 := choose s (24178%num) (Some (Store.acc (30795%num) s)) a30791.
   have H30794 : option_map (reference EXC (Store.acc (21023%num) s)) e30794 = a30794 := route (reference EXC (Store.acc (21023%num) s)) s (24178%num) _ (Some (Software (op3 s))) e30791 (Some (Store.acc (30795%num) s)) a30791 G24178 H30795 H30791.
   pose e30793 := branch (active s (24168%num)) e30794 e30791.
   pose a30793 := choose s (24168%num) a30794 a30791.
   have H30793 : option_map (reference EXC (Store.acc (21023%num) s)) e30793 = a30793 := route (reference EXC (Store.acc (21023%num) s)) s (24168%num) (active s (24168%num)) e30794 e30791 a30794 a30791 Logic.eq_refl H30794 H30791.
   pose e30792 := branch (active s (24129%num)) e30793 e30791.
   pose a30792 := choose s (24129%num) a30793 a30791.
   have H30792 : option_map (reference EXC (Store.acc (21023%num) s)) e30792 = a30792 := route (reference EXC (Store.acc (21023%num) s)) s (24129%num) (active s (24129%num)) e30793 e30791 a30793 a30791 Logic.eq_refl H30793 H30791.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e30785 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30792 e30791.
   pose a30785 := choose s (24051%num) a30792 a30791.
   have H30785 : option_map (reference EXC (Store.acc (21023%num) s)) e30785 = a30785 := route (reference EXC (Store.acc (21023%num) s)) s (24051%num) _ e30792 e30791 a30792 a30791 G24051 H30792 H30791.
   have G22016 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (22016%num) by rewrite /active C22016.
   pose e30789 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op4 s))) e30785.
   pose a30789 := choose s (22016%num) (Some (Store.acc (30790%num) s)) a30785.
   have H30789 : option_map (reference EXC (Store.acc (21023%num) s)) e30789 = a30789 := route (reference EXC (Store.acc (21023%num) s)) s (22016%num) _ (Some (Software (op4 s))) e30785 (Some (Store.acc (30790%num) s)) a30785 G22016 H30790 H30785.
   pose e30788 := branch (active s (22008%num)) e30789 e30785.
   pose a30788 := choose s (22008%num) a30789 a30785.
   have H30788 : option_map (reference EXC (Store.acc (21023%num) s)) e30788 = a30788 := route (reference EXC (Store.acc (21023%num) s)) s (22008%num) (active s (22008%num)) e30789 e30785 a30789 a30785 Logic.eq_refl H30789 H30785.
   pose e30787 := branch (active s (22003%num)) e30788 e30785.
   pose a30787 := choose s (22003%num) a30788 a30785.
   have H30787 : option_map (reference EXC (Store.acc (21023%num) s)) e30787 = a30787 := route (reference EXC (Store.acc (21023%num) s)) s (22003%num) (active s (22003%num)) e30788 e30785 a30788 a30785 Logic.eq_refl H30788 H30785.
   pose e30786 := branch (active s (21965%num)) e30787 e30785.
   pose a30786 := choose s (21965%num) a30787 a30785.
   have H30786 : option_map (reference EXC (Store.acc (21023%num) s)) e30786 = a30786 := route (reference EXC (Store.acc (21023%num) s)) s (21965%num) (active s (21965%num)) e30787 e30785 a30787 a30785 Logic.eq_refl H30787 H30785.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e30779 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30786 e30785.
   pose a30779 := choose s (21887%num) a30786 a30785.
   have H30779 : option_map (reference EXC (Store.acc (21023%num) s)) e30779 = a30779 := route (reference EXC (Store.acc (21023%num) s)) s (21887%num) _ e30786 e30785 a30786 a30785 G21887 H30786 H30785.
   have G19684 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) = active s (19684%num) by rewrite /active C19684.
   pose e30783 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 770)))) (Some (Software (op5 s))) e30779.
   pose a30783 := choose s (19684%num) (Some (Store.acc (30784%num) s)) a30779.
   have H30783 : option_map (reference EXC (Store.acc (21023%num) s)) e30783 = a30783 := route (reference EXC (Store.acc (21023%num) s)) s (19684%num) _ (Some (Software (op5 s))) e30779 (Some (Store.acc (30784%num) s)) a30779 G19684 H30784 H30779.
   pose e30782 := branch (active s (19676%num)) e30783 e30779.
   pose a30782 := choose s (19676%num) a30783 a30779.
   have H30782 : option_map (reference EXC (Store.acc (21023%num) s)) e30782 = a30782 := route (reference EXC (Store.acc (21023%num) s)) s (19676%num) (active s (19676%num)) e30783 e30779 a30783 a30779 Logic.eq_refl H30783 H30779.
   pose e30781 := branch (active s (19670%num)) e30782 e30779.
   pose a30781 := choose s (19670%num) a30782 a30779.
   have H30781 : option_map (reference EXC (Store.acc (21023%num) s)) e30781 = a30781 := route (reference EXC (Store.acc (21023%num) s)) s (19670%num) (active s (19670%num)) e30782 e30779 a30782 a30779 Logic.eq_refl H30782 H30779.
   pose e30780 := branch (active s (19631%num)) e30781 e30779.
   pose a30780 := choose s (19631%num) a30781 a30779.
   have H30780 : option_map (reference EXC (Store.acc (21023%num) s)) e30780 = a30780 := route (reference EXC (Store.acc (21023%num) s)) s (19631%num) (active s (19631%num)) e30781 e30779 a30781 a30779 Logic.eq_refl H30781 H30779.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e30778 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30780 e30779.
   pose a30778 := choose s (19553%num) a30780 a30779.
   have H30778 : option_map (reference EXC (Store.acc (21023%num) s)) e30778 = a30778 := route (reference EXC (Store.acc (21023%num) s)) s (19553%num) _ e30780 e30779 a30780 a30779 G19553 H30780 H30779.
   pose e30777 := branch (active s (11610%num)) e30778 None.
   pose a30777 := choose s (11610%num) a30778 None.
   have H30777 : option_map (reference EXC (Store.acc (21023%num) s)) e30777 = a30777 := route (reference EXC (Store.acc (21023%num) s)) s (11610%num) (active s (11610%num)) e30778 None a30778 None Logic.eq_refl H30778 H21023.
   exact H30777.
Qed.
End Instructions.

