From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel TLBExecution CheckerRows
 CSRPortData ActualEdgeSnapshot RFPortRun RFPortObservation RFPortJointWindow CSRPortPhysical
 CSRPortGuardIntent CSRPortGuardPolicy CSRPortALU RFPortJointGuardVisible.
From NutFixed Require LatestVisibleWrite.
Module RFJointGuardOrigin.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortGuardIntent.Instructions RFJointGuardLedger.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Definition trap (q:option command) :=
 match q with Some (Trap pc)=>Some (nth false pc 0)|_=>None end.
Lemma edge c l r:trap (branch c l r)=(if c then trap l else trap r).
Proof. by case:c. Qed.
Lemma four a b c d op rest:
 trap rest=None ->
 trap (branch a (branch b (branch c (branch d (Some (Software op)) rest) rest) rest) rest)=None.
Proof. move=> E. by rewrite !edge E;case:a;case:b;case:c;case:d. Qed.
Lemma five a b c d e op rest:
 trap rest=None ->
 trap (branch a (branch b (branch c (branch d (branch e (Some (Software op)) rest) rest) rest) rest) rest)=None.
Proof. move=> E. case:a;last exact E. exact (four b c d e op rest E). Qed.
Lemma gate_saved go alert delegated a b pc rest:
 trap rest=None ->
 trap (branch go (branch alert (branch delegated rest
    (branch a (Some (Trap pc)) (branch b (Some (Trap pc)) rest))) rest) None)=
 if go && alert && ~~delegated && (a || b) then Some (nth false pc 0) else None.
Proof. move=> E. rewrite !edge E. by case:go;case:alert;case:delegated;case:a;case:b. Qed.
Definition machine x:=
 active x 11610%num && active x 19315%num && ~~active x 19320%num &&
 (active x 19328%num || active x 19334%num).
Import CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode.
Theorem mepc x:
 trap (mepc_reference x)=if machine x then Some (nth false (Store.acc 19147%num x) 0) else None.
Proof.
 pose e45177 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op0 x))) None.
 pose e45176 := branch (active x (30706%num)) e45177 None.
 pose e45175 := branch (active x (30666%num)) e45176 None.
 pose e45169 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) x)))) e45175 None.
 have He45169:trap e45169=None.
 { apply four. exact Logic.eq_refl. }
 pose e45173 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op1 x))) e45169.
 pose e45172 := branch (active x (28545%num)) e45173 e45169.
 pose e45171 := branch (active x (28538%num)) e45172 e45169.
 pose e45170 := branch (active x (28500%num)) e45171 e45169.
 pose e45163 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) x)))) e45170 e45169.
 have He45163:trap e45163=None.
 { apply five. exact He45169. }
 pose e45167 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op2 x))) e45163.
 pose e45166 := branch (active x (26375%num)) e45167 e45163.
 pose e45165 := branch (active x (26368%num)) e45166 e45163.
 pose e45164 := branch (active x (26329%num)) e45165 e45163.
 pose e45158 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) x)))) e45164 e45163.
 have He45158:trap e45158=None.
 { apply five. exact He45163. }
 pose e45161 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op3 x))) e45158.
 pose e45160 := branch (active x (24168%num)) e45161 e45158.
 pose e45159 := branch (active x (24129%num)) e45160 e45158.
 pose e45152 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) x)))) e45159 e45158.
 have He45152:trap e45152=None.
 { apply four. exact He45158. }
 pose e45156 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op4 x))) e45152.
 pose e45155 := branch (active x (22008%num)) e45156 e45152.
 pose e45154 := branch (active x (22003%num)) e45155 e45152.
 pose e45153 := branch (active x (21965%num)) e45154 e45152.
 pose e45146 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) x)))) e45153 e45152.
 have He45146:trap e45146=None.
 { apply five. exact He45152. }
 pose e45150 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 833)))) (Some (Software (op5 x))) e45146.
 pose e45149 := branch (active x (19676%num)) e45150 e45146.
 pose e45148 := branch (active x (19670%num)) e45149 e45146.
 pose e45147 := branch (active x (19631%num)) e45148 e45146.
 pose e45136 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) x)))) e45147 e45146.
 have He45136:trap e45136=None.
 { apply five. exact He45146. }
 exact (gate_saved (active x 11610%num) (active x 19315%num) (active x 19320%num) (active x 19328%num) (active x 19334%num) (Store.acc 19147%num x) e45136 He45136).
Qed.
Lemma no_trap c q:trap q=None ->trap (branch c q None)=None.
Proof. by move=> E;rewrite edge E;case:c. Qed.
Theorem mtvec x:trap (mtvec_reference x)=None.
Proof.
 pose e41525 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op0 x))) None.
 pose e41524 := branch (active x (30706%num)) e41525 None.
 pose e41523 := branch (active x (30666%num)) e41524 None.
 pose e41517 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) x)))) e41523 None.
 have He41517:trap e41517=None.
 { apply four. exact Logic.eq_refl. }
 pose e41521 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op1 x))) e41517.
 pose e41520 := branch (active x (28545%num)) e41521 e41517.
 pose e41519 := branch (active x (28538%num)) e41520 e41517.
 pose e41518 := branch (active x (28500%num)) e41519 e41517.
 pose e41511 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) x)))) e41518 e41517.
 have He41511:trap e41511=None.
 { apply five. exact He41517. }
 pose e41515 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op2 x))) e41511.
 pose e41514 := branch (active x (26375%num)) e41515 e41511.
 pose e41513 := branch (active x (26368%num)) e41514 e41511.
 pose e41512 := branch (active x (26329%num)) e41513 e41511.
 pose e41506 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) x)))) e41512 e41511.
 have He41506:trap e41506=None.
 { apply five. exact He41511. }
 pose e41509 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op3 x))) e41506.
 pose e41508 := branch (active x (24168%num)) e41509 e41506.
 pose e41507 := branch (active x (24129%num)) e41508 e41506.
 pose e41500 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) x)))) e41507 e41506.
 have He41500:trap e41500=None.
 { apply four. exact He41506. }
 pose e41504 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op4 x))) e41500.
 pose e41503 := branch (active x (22008%num)) e41504 e41500.
 pose e41502 := branch (active x (22003%num)) e41503 e41500.
 pose e41501 := branch (active x (21965%num)) e41502 e41500.
 pose e41494 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) x)))) e41501 e41500.
 have He41494:trap e41494=None.
 { apply five. exact He41500. }
 pose e41498 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) x) (literal 12 (from_nat 12 773)))) (Some (Software (op5 x))) e41494.
 pose e41497 := branch (active x (19676%num)) e41498 e41494.
 pose e41496 := branch (active x (19670%num)) e41497 e41494.
 pose e41495 := branch (active x (19631%num)) e41496 e41494.
 pose e41493 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) x)))) e41495 e41494.
 have He41493:trap e41493=None.
 { apply five. exact He41494. }
 exact (no_trap (active x 11610%num) e41493 He41493).
Qed.
(* The reference mask keeps bit one of mtvec across every software write.
   Bit zero of mepc can also be replaced by the saved machine trap PC. *)
Definition saved (x:Store.t) :=
 if active x 10444%num then Some false else
 if machine x then Some (nth false (Store.acc 19147%num x) 0) else None.
Definition recent:=LatestVisibleWrite.latest saved (fun x=>x) false.
Definition old (b:bool) (past:seq Store.t):=if b then false else recent past.
Lemma exception_false x:exception_source false (true,x)=saved x.
Proof.
 change ((if active x 10444%num then Some false else trap (mepc_reference x))=saved x).
 by rewrite mepc.
Qed.
Lemma exception_true x:exception_source true (true,x)=if active x 10444%num then Some false else None.
Proof.
 have No:forall q,trap q=None ->(match q with Some (Trap pc)=>Some (nth false pc 1)|_=>None end)=None.
 { by case=>[[op|pc]|]. }
 change ((if active x 10444%num then Some false else
  match mtvec_reference x with Some (Trap pc)=>Some (nth false pc 1)|_=>None end)=(if active x 10444%num then Some false else None)).
 case:(active x 10444%num);first reflexivity.
 exact (No _ (mtvec x)).
Qed.
Lemma prior_bit b past:nth false (spec b past) (offset b)=old b past.
Proof.
 have L:offset b<64 by destruct b;reflexivity.
 rewrite (ref_bit b past _ L).
 elim:past=>[|x past IH];first by destruct b.
 change (LatestVisibleWrite.latest (rport b (offset b)) (fun a=>a) false ((true,x)::tagged past)=old b (x::past)).
 cbn [LatestVisibleWrite.latest]. rewrite raw_reference.
 destruct b.
 - rewrite exception_true. case:(active x 10444%num);first reflexivity. exact IH.
 rewrite exception_false. change (match saved x with Some z=>z|None=>LatestVisibleWrite.latest (rport false (offset false)) (fun a=>a) false (tagged past) end=match saved x with Some z=>z|None=>recent past end).
 case:(saved x)=>[z|];[reflexivity|exact IH].
Qed.
Definition raw (b:bool):=if b then 19340%num else 20529%num.
Theorem physical_bit choices init start xs final x past b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (x::past) ->
 nth false (Store.acc (raw b) x) (offset b)=old b past.
Proof.
 move=> Init Log.
 have [p [s [i [v [Tail [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [[_ [_ Register]] _]]]:=history b _ _ _ _ _ _ Init Tail.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Carry:Store.acc (physical b) (lane_store v)=Store.acc (physical b) (C.next_registers st).
 { destruct b.
   - exact (proj2 (proj2 (mtvec_carry v Eval st Root))).
   exact (proj2 (proj2 (mepc_carry v Eval st Root))). }
 have Read:Store.acc (raw b) (lane_store v)=norm (Store.acc (physical b) (lane_store v)).
 { destruct b.
   - exact (CSRPortPhysical.CSRPortPhysical.current Snap CSRPortPhysical.CSRPortPhysical.RMtvec).
   exact (CSRPortPhysical.CSRPortPhysical.current Snap CSRPortPhysical.CSRPortPhysical.RMepc). }
 rewrite X Read Carry Register -(canon _ (spec_size _ _)).
 exact (prior_bit _ _).
Qed.
End RFJointGuardOrigin.
Definition guard_origin_audit :=
 (@RFJointGuardOrigin.mepc,@RFJointGuardOrigin.mtvec,
  @RFJointGuardOrigin.prior_bit,@RFJointGuardOrigin.physical_bit).
Print Assumptions guard_origin_audit.

