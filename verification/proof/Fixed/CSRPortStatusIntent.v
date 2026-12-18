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
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
From NutFixed Require Import CSRPortStatusPorts CSRPortStatusPacked CSRPortStatusMasks CSRPortStatusPolicy.
Module CSRPortStatusInstructions.
Import CSRPortALU.CSRPortALU CSRPortStatusMasks.CSRPortStatusMasks CSRPortWindow.CSRPortWindow CSRPortStatusPorts.CSRPortStatusPorts CSRPortStatusPolicy.CSRPortStatusPolicy.

Definition status_issue (s:Store.t) :=
 if reset s then None else
 choose s (77895%num) (Some (Exception (active s (77999%num)) (Store.acc (76658%num) s)))
 (choose s (78033%num) (Some ReturnU)
 (choose s (78131%num) (Some (ReturnS false))
 (choose s (78233%num) (Some ReturnM)
 (if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 768))))) then Some (Machine (ex_request s)) else
  if (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 256))))) then Some (Supervisor (ex_request s)) else None)))).
Definition status_reference (s:Store.t) : option command :=
 let e45348 := branch (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))) in
 let e45120 := branch (active s (45344%num)) e45348 None in
 let e45121 := branch (active s (45128%num)) (Some ReturnM) e45120 in
 let e41752 := branch (active s (45115%num)) e45121 e45120 in
 let e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 s))) e41752 in
 let e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 s))) e41756 in
 let e41754 := branch (active s (30706%num)) e41755 e41752 in
 let e41753 := branch (active s (30666%num)) e41754 e41752 in
 let e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41753 e41752 in
 let e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 s))) e41744 in
 let e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 s))) e41749 in
 let e41747 := branch (active s (28545%num)) e41748 e41744 in
 let e41746 := branch (active s (28538%num)) e41747 e41744 in
 let e41745 := branch (active s (28500%num)) e41746 e41744 in
 let e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41745 e41744 in
 let e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 s))) e41736 in
 let e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 s))) e41741 in
 let e41739 := branch (active s (26375%num)) e41740 e41736 in
 let e41738 := branch (active s (26368%num)) e41739 e41736 in
 let e41737 := branch (active s (26329%num)) e41738 e41736 in
 let e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41737 e41736 in
 let e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 s))) e41729 in
 let e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 s))) e41733 in
 let e41731 := branch (active s (24168%num)) e41732 e41729 in
 let e41730 := branch (active s (24129%num)) e41731 e41729 in
 let e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41730 e41729 in
 let e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 s))) e41721 in
 let e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 s))) e41726 in
 let e41724 := branch (active s (22008%num)) e41725 e41721 in
 let e41723 := branch (active s (22003%num)) e41724 e41721 in
 let e41722 := branch (active s (21965%num)) e41723 e41721 in
 let e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41722 e41721 in
 let e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 s))) e41713 in
 let e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 s))) e41718 in
 let e41716 := branch (active s (19676%num)) e41717 e41713 in
 let e41715 := branch (active s (19670%num)) e41716 e41713 in
 let e41714 := branch (active s (19631%num)) e41715 e41713 in
 let e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41714 e41713 in
 let e41711 := branch (active s (19315%num)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) e19335 in
 let e41710 := branch (active s (11610%num)) e41711 None in
 e41710.
Lemma status_projection s : operands s -> effects s ->
 option_map (candidate (Store.acc (76599%num) s)) (status_issue s) = issue s sstatus_port /\
 option_map (reference (Store.acc (21061%num) s)) (status_reference s) = sstatus_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M41712 [M41719 [M41720 [M41727 [M41728 [M41734 [M41735 [M41742 [M41743 [M41750 [M41751 [M41757 [M43401 [M45130 [M45356 [M77882 [M78020 [M78121 [M78223 [M79092 [M79148 [C19746 [C20460 [C22078 [C22792 [C24240 [C24954 [C26445 [C27159 [C28615 [C29329 [C31552 [C41709 [G79093 G79149]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 split.
 - unfold issue,status_issue,sstatus_port.
   case: (reset s); first reflexivity.
   unfold choose,active.
   rewrite G79093 G79149 M79092 M79148 M78223 M78121 M78020 M77882 DUT.
   case: (~~ is_zero (Store.acc (77895%num) s)); first reflexivity.
   case: (~~ is_zero (Store.acc (78033%num) s)); first reflexivity.
   case: (~~ is_zero (Store.acc (78131%num) s)); first reflexivity.
   case: (~~ is_zero (Store.acc (78233%num) s)); first reflexivity.
   case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 768))))); case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 256))))); reflexivity.
 - have H21061 : option_map (reference (Store.acc (21061%num) s)) None = None by reflexivity.
   have H41712 : option_map (reference (Store.acc (21061%num) s)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) = Some (Store.acc (41712%num) s) by rewrite M41712.
   have H41719 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op5 s))) = Some (Store.acc (41719%num) s) by rewrite M41719 R5.
   have H41720 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op5 s))) = Some (Store.acc (41720%num) s) by rewrite M41720 R5.
   have H41727 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op4 s))) = Some (Store.acc (41727%num) s) by rewrite M41727 R4.
   have H41728 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op4 s))) = Some (Store.acc (41728%num) s) by rewrite M41728 R4.
   have H41734 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op3 s))) = Some (Store.acc (41734%num) s) by rewrite M41734 R3.
   have H41735 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op3 s))) = Some (Store.acc (41735%num) s) by rewrite M41735 R3.
   have H41742 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op2 s))) = Some (Store.acc (41742%num) s) by rewrite M41742 R2.
   have H41743 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op2 s))) = Some (Store.acc (41743%num) s) by rewrite M41743 R2.
   have H41750 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op1 s))) = Some (Store.acc (41750%num) s) by rewrite M41750 R1.
   have H41751 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op1 s))) = Some (Store.acc (41751%num) s) by rewrite M41751 R1.
   have H41757 : option_map (reference (Store.acc (21061%num) s)) (Some (Supervisor (op0 s))) = Some (Store.acc (41757%num) s) by rewrite M41757 R0.
   have H43401 : option_map (reference (Store.acc (21061%num) s)) (Some (Machine (op0 s))) = Some (Store.acc (43401%num) s) by rewrite M43401 R0.
   have H45130 : option_map (reference (Store.acc (21061%num) s)) (Some ReturnM) = Some (Store.acc (45130%num) s) by rewrite M45130.
   have H45356 : option_map (reference (Store.acc (21061%num) s)) (Some (ReturnS (active s (45354%num)))) = Some (Store.acc (45356%num) s) by rewrite M45356.
   pose e45348 := branch (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))).
   pose a45348 := choose s (45354%num) None (Some (Store.acc (45356%num) s)).
   have H45348 : option_map (reference (Store.acc (21061%num) s)) e45348 = a45348 := route (reference (Store.acc (21061%num) s)) s (45354%num) (active s (45354%num)) None (Some (ReturnS (active s (45354%num)))) None (Some (Store.acc (45356%num) s)) Logic.eq_refl H21061 H45356.
   pose e45120 := branch (active s (45344%num)) e45348 None.
   pose a45120 := choose s (45344%num) a45348 None.
   have H45120 : option_map (reference (Store.acc (21061%num) s)) e45120 = a45120 := route (reference (Store.acc (21061%num) s)) s (45344%num) (active s (45344%num)) e45348 None a45348 None Logic.eq_refl H45348 H21061.
   pose e45121 := branch (active s (45128%num)) (Some ReturnM) e45120.
   pose a45121 := choose s (45128%num) (Some (Store.acc (45130%num) s)) a45120.
   have H45121 : option_map (reference (Store.acc (21061%num) s)) e45121 = a45121 := route (reference (Store.acc (21061%num) s)) s (45128%num) (active s (45128%num)) (Some ReturnM) e45120 (Some (Store.acc (45130%num) s)) a45120 Logic.eq_refl H45130 H45120.
   pose e41752 := branch (active s (45115%num)) e45121 e45120.
   pose a41752 := choose s (45115%num) a45121 a45120.
   have H41752 : option_map (reference (Store.acc (21061%num) s)) e41752 = a41752 := route (reference (Store.acc (21061%num) s)) s (45115%num) (active s (45115%num)) e45121 e45120 a45121 a45120 Logic.eq_refl H45121 H45120.
   have G41709 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (41709%num) by rewrite /active C41709.
   pose e41756 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op0 s))) e41752.
   pose a41756 := choose s (41709%num) (Some (Store.acc (43401%num) s)) a41752.
   have H41756 : option_map (reference (Store.acc (21061%num) s)) e41756 = a41756 := route (reference (Store.acc (21061%num) s)) s (41709%num) _ (Some (Machine (op0 s))) e41752 (Some (Store.acc (43401%num) s)) a41752 G41709 H43401 H41752.
   have G31552 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (31552%num) by rewrite /active C31552.
   pose e41755 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op0 s))) e41756.
   pose a41755 := choose s (31552%num) (Some (Store.acc (41757%num) s)) a41756.
   have H41755 : option_map (reference (Store.acc (21061%num) s)) e41755 = a41755 := route (reference (Store.acc (21061%num) s)) s (31552%num) _ (Some (Supervisor (op0 s))) e41756 (Some (Store.acc (41757%num) s)) a41756 G31552 H41757 H41756.
   pose e41754 := branch (active s (30706%num)) e41755 e41752.
   pose a41754 := choose s (30706%num) a41755 a41752.
   have H41754 : option_map (reference (Store.acc (21061%num) s)) e41754 = a41754 := route (reference (Store.acc (21061%num) s)) s (30706%num) (active s (30706%num)) e41755 e41752 a41755 a41752 Logic.eq_refl H41755 H41752.
   pose e41753 := branch (active s (30666%num)) e41754 e41752.
   pose a41753 := choose s (30666%num) a41754 a41752.
   have H41753 : option_map (reference (Store.acc (21061%num) s)) e41753 = a41753 := route (reference (Store.acc (21061%num) s)) s (30666%num) (active s (30666%num)) e41754 e41752 a41754 a41752 Logic.eq_refl H41754 H41752.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e41744 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e41753 e41752.
   pose a41744 := choose s (30588%num) a41753 a41752.
   have H41744 : option_map (reference (Store.acc (21061%num) s)) e41744 = a41744 := route (reference (Store.acc (21061%num) s)) s (30588%num) _ e41753 e41752 a41753 a41752 G30588 H41753 H41752.
   have G29329 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (29329%num) by rewrite /active C29329.
   pose e41749 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op1 s))) e41744.
   pose a41749 := choose s (29329%num) (Some (Store.acc (41751%num) s)) a41744.
   have H41749 : option_map (reference (Store.acc (21061%num) s)) e41749 = a41749 := route (reference (Store.acc (21061%num) s)) s (29329%num) _ (Some (Machine (op1 s))) e41744 (Some (Store.acc (41751%num) s)) a41744 G29329 H41751 H41744.
   have G28615 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (28615%num) by rewrite /active C28615.
   pose e41748 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op1 s))) e41749.
   pose a41748 := choose s (28615%num) (Some (Store.acc (41750%num) s)) a41749.
   have H41748 : option_map (reference (Store.acc (21061%num) s)) e41748 = a41748 := route (reference (Store.acc (21061%num) s)) s (28615%num) _ (Some (Supervisor (op1 s))) e41749 (Some (Store.acc (41750%num) s)) a41749 G28615 H41750 H41749.
   pose e41747 := branch (active s (28545%num)) e41748 e41744.
   pose a41747 := choose s (28545%num) a41748 a41744.
   have H41747 : option_map (reference (Store.acc (21061%num) s)) e41747 = a41747 := route (reference (Store.acc (21061%num) s)) s (28545%num) (active s (28545%num)) e41748 e41744 a41748 a41744 Logic.eq_refl H41748 H41744.
   pose e41746 := branch (active s (28538%num)) e41747 e41744.
   pose a41746 := choose s (28538%num) a41747 a41744.
   have H41746 : option_map (reference (Store.acc (21061%num) s)) e41746 = a41746 := route (reference (Store.acc (21061%num) s)) s (28538%num) (active s (28538%num)) e41747 e41744 a41747 a41744 Logic.eq_refl H41747 H41744.
   pose e41745 := branch (active s (28500%num)) e41746 e41744.
   pose a41745 := choose s (28500%num) a41746 a41744.
   have H41745 : option_map (reference (Store.acc (21061%num) s)) e41745 = a41745 := route (reference (Store.acc (21061%num) s)) s (28500%num) (active s (28500%num)) e41746 e41744 a41746 a41744 Logic.eq_refl H41746 H41744.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e41736 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e41745 e41744.
   pose a41736 := choose s (28418%num) a41745 a41744.
   have H41736 : option_map (reference (Store.acc (21061%num) s)) e41736 = a41736 := route (reference (Store.acc (21061%num) s)) s (28418%num) _ e41745 e41744 a41745 a41744 G28418 H41745 H41744.
   have G27159 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (27159%num) by rewrite /active C27159.
   pose e41741 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op2 s))) e41736.
   pose a41741 := choose s (27159%num) (Some (Store.acc (41743%num) s)) a41736.
   have H41741 : option_map (reference (Store.acc (21061%num) s)) e41741 = a41741 := route (reference (Store.acc (21061%num) s)) s (27159%num) _ (Some (Machine (op2 s))) e41736 (Some (Store.acc (41743%num) s)) a41736 G27159 H41743 H41736.
   have G26445 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (26445%num) by rewrite /active C26445.
   pose e41740 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op2 s))) e41741.
   pose a41740 := choose s (26445%num) (Some (Store.acc (41742%num) s)) a41741.
   have H41740 : option_map (reference (Store.acc (21061%num) s)) e41740 = a41740 := route (reference (Store.acc (21061%num) s)) s (26445%num) _ (Some (Supervisor (op2 s))) e41741 (Some (Store.acc (41742%num) s)) a41741 G26445 H41742 H41741.
   pose e41739 := branch (active s (26375%num)) e41740 e41736.
   pose a41739 := choose s (26375%num) a41740 a41736.
   have H41739 : option_map (reference (Store.acc (21061%num) s)) e41739 = a41739 := route (reference (Store.acc (21061%num) s)) s (26375%num) (active s (26375%num)) e41740 e41736 a41740 a41736 Logic.eq_refl H41740 H41736.
   pose e41738 := branch (active s (26368%num)) e41739 e41736.
   pose a41738 := choose s (26368%num) a41739 a41736.
   have H41738 : option_map (reference (Store.acc (21061%num) s)) e41738 = a41738 := route (reference (Store.acc (21061%num) s)) s (26368%num) (active s (26368%num)) e41739 e41736 a41739 a41736 Logic.eq_refl H41739 H41736.
   pose e41737 := branch (active s (26329%num)) e41738 e41736.
   pose a41737 := choose s (26329%num) a41738 a41736.
   have H41737 : option_map (reference (Store.acc (21061%num) s)) e41737 = a41737 := route (reference (Store.acc (21061%num) s)) s (26329%num) (active s (26329%num)) e41738 e41736 a41738 a41736 Logic.eq_refl H41738 H41736.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e41729 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e41737 e41736.
   pose a41729 := choose s (26247%num) a41737 a41736.
   have H41729 : option_map (reference (Store.acc (21061%num) s)) e41729 = a41729 := route (reference (Store.acc (21061%num) s)) s (26247%num) _ e41737 e41736 a41737 a41736 G26247 H41737 H41736.
   have G24954 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (24954%num) by rewrite /active C24954.
   pose e41733 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op3 s))) e41729.
   pose a41733 := choose s (24954%num) (Some (Store.acc (41735%num) s)) a41729.
   have H41733 : option_map (reference (Store.acc (21061%num) s)) e41733 = a41733 := route (reference (Store.acc (21061%num) s)) s (24954%num) _ (Some (Machine (op3 s))) e41729 (Some (Store.acc (41735%num) s)) a41729 G24954 H41735 H41729.
   have G24240 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (24240%num) by rewrite /active C24240.
   pose e41732 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op3 s))) e41733.
   pose a41732 := choose s (24240%num) (Some (Store.acc (41734%num) s)) a41733.
   have H41732 : option_map (reference (Store.acc (21061%num) s)) e41732 = a41732 := route (reference (Store.acc (21061%num) s)) s (24240%num) _ (Some (Supervisor (op3 s))) e41733 (Some (Store.acc (41734%num) s)) a41733 G24240 H41734 H41733.
   pose e41731 := branch (active s (24168%num)) e41732 e41729.
   pose a41731 := choose s (24168%num) a41732 a41729.
   have H41731 : option_map (reference (Store.acc (21061%num) s)) e41731 = a41731 := route (reference (Store.acc (21061%num) s)) s (24168%num) (active s (24168%num)) e41732 e41729 a41732 a41729 Logic.eq_refl H41732 H41729.
   pose e41730 := branch (active s (24129%num)) e41731 e41729.
   pose a41730 := choose s (24129%num) a41731 a41729.
   have H41730 : option_map (reference (Store.acc (21061%num) s)) e41730 = a41730 := route (reference (Store.acc (21061%num) s)) s (24129%num) (active s (24129%num)) e41731 e41729 a41731 a41729 Logic.eq_refl H41731 H41729.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e41721 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e41730 e41729.
   pose a41721 := choose s (24051%num) a41730 a41729.
   have H41721 : option_map (reference (Store.acc (21061%num) s)) e41721 = a41721 := route (reference (Store.acc (21061%num) s)) s (24051%num) _ e41730 e41729 a41730 a41729 G24051 H41730 H41729.
   have G22792 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (22792%num) by rewrite /active C22792.
   pose e41726 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op4 s))) e41721.
   pose a41726 := choose s (22792%num) (Some (Store.acc (41728%num) s)) a41721.
   have H41726 : option_map (reference (Store.acc (21061%num) s)) e41726 = a41726 := route (reference (Store.acc (21061%num) s)) s (22792%num) _ (Some (Machine (op4 s))) e41721 (Some (Store.acc (41728%num) s)) a41721 G22792 H41728 H41721.
   have G22078 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (22078%num) by rewrite /active C22078.
   pose e41725 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op4 s))) e41726.
   pose a41725 := choose s (22078%num) (Some (Store.acc (41727%num) s)) a41726.
   have H41725 : option_map (reference (Store.acc (21061%num) s)) e41725 = a41725 := route (reference (Store.acc (21061%num) s)) s (22078%num) _ (Some (Supervisor (op4 s))) e41726 (Some (Store.acc (41727%num) s)) a41726 G22078 H41727 H41726.
   pose e41724 := branch (active s (22008%num)) e41725 e41721.
   pose a41724 := choose s (22008%num) a41725 a41721.
   have H41724 : option_map (reference (Store.acc (21061%num) s)) e41724 = a41724 := route (reference (Store.acc (21061%num) s)) s (22008%num) (active s (22008%num)) e41725 e41721 a41725 a41721 Logic.eq_refl H41725 H41721.
   pose e41723 := branch (active s (22003%num)) e41724 e41721.
   pose a41723 := choose s (22003%num) a41724 a41721.
   have H41723 : option_map (reference (Store.acc (21061%num) s)) e41723 = a41723 := route (reference (Store.acc (21061%num) s)) s (22003%num) (active s (22003%num)) e41724 e41721 a41724 a41721 Logic.eq_refl H41724 H41721.
   pose e41722 := branch (active s (21965%num)) e41723 e41721.
   pose a41722 := choose s (21965%num) a41723 a41721.
   have H41722 : option_map (reference (Store.acc (21061%num) s)) e41722 = a41722 := route (reference (Store.acc (21061%num) s)) s (21965%num) (active s (21965%num)) e41723 e41721 a41723 a41721 Logic.eq_refl H41723 H41721.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e41713 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e41722 e41721.
   pose a41713 := choose s (21887%num) a41722 a41721.
   have H41713 : option_map (reference (Store.acc (21061%num) s)) e41713 = a41713 := route (reference (Store.acc (21061%num) s)) s (21887%num) _ e41722 e41721 a41722 a41721 G21887 H41722 H41721.
   have G20460 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) = active s (20460%num) by rewrite /active C20460.
   pose e41718 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768)))) (Some (Machine (op5 s))) e41713.
   pose a41718 := choose s (20460%num) (Some (Store.acc (41720%num) s)) a41713.
   have H41718 : option_map (reference (Store.acc (21061%num) s)) e41718 = a41718 := route (reference (Store.acc (21061%num) s)) s (20460%num) _ (Some (Machine (op5 s))) e41713 (Some (Store.acc (41720%num) s)) a41713 G20460 H41720 H41713.
   have G19746 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) = active s (19746%num) by rewrite /active C19746.
   pose e41717 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256)))) (Some (Supervisor (op5 s))) e41718.
   pose a41717 := choose s (19746%num) (Some (Store.acc (41719%num) s)) a41718.
   have H41717 : option_map (reference (Store.acc (21061%num) s)) e41717 = a41717 := route (reference (Store.acc (21061%num) s)) s (19746%num) _ (Some (Supervisor (op5 s))) e41718 (Some (Store.acc (41719%num) s)) a41718 G19746 H41719 H41718.
   pose e41716 := branch (active s (19676%num)) e41717 e41713.
   pose a41716 := choose s (19676%num) a41717 a41713.
   have H41716 : option_map (reference (Store.acc (21061%num) s)) e41716 = a41716 := route (reference (Store.acc (21061%num) s)) s (19676%num) (active s (19676%num)) e41717 e41713 a41717 a41713 Logic.eq_refl H41717 H41713.
   pose e41715 := branch (active s (19670%num)) e41716 e41713.
   pose a41715 := choose s (19670%num) a41716 a41713.
   have H41715 : option_map (reference (Store.acc (21061%num) s)) e41715 = a41715 := route (reference (Store.acc (21061%num) s)) s (19670%num) (active s (19670%num)) e41716 e41713 a41716 a41713 Logic.eq_refl H41716 H41713.
   pose e41714 := branch (active s (19631%num)) e41715 e41713.
   pose a41714 := choose s (19631%num) a41715 a41713.
   have H41714 : option_map (reference (Store.acc (21061%num) s)) e41714 = a41714 := route (reference (Store.acc (21061%num) s)) s (19631%num) (active s (19631%num)) e41715 e41713 a41715 a41713 Logic.eq_refl H41715 H41713.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e19335 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e41714 e41713.
   pose a19335 := choose s (19553%num) a41714 a41713.
   have H19335 : option_map (reference (Store.acc (21061%num) s)) e19335 = a19335 := route (reference (Store.acc (21061%num) s)) s (19553%num) _ e41714 e41713 a41714 a41713 G19553 H41714 H41713.
   pose e41711 := branch (active s (19315%num)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) e19335.
   pose a41711 := choose s (19315%num) (Some (Store.acc (41712%num) s)) a19335.
   have H41711 : option_map (reference (Store.acc (21061%num) s)) e41711 = a41711 := route (reference (Store.acc (21061%num) s)) s (19315%num) (active s (19315%num)) (Some (Exception (active s (19320%num)) (Store.acc (19164%num) s))) e19335 (Some (Store.acc (41712%num) s)) a19335 Logic.eq_refl H41712 H19335.
   pose e41710 := branch (active s (11610%num)) e41711 None.
   pose a41710 := choose s (11610%num) a41711 None.
   have H41710 : option_map (reference (Store.acc (21061%num) s)) e41710 = a41710 := route (reference (Store.acc (21061%num) s)) s (11610%num) (active s (11610%num)) e41711 None a41711 None Logic.eq_refl H41711 H21061.
   exact H41710.
Qed.
End CSRPortStatusInstructions.
