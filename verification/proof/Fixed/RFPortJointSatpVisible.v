From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQTrace CSRPortIRQCones CSRPortIRQMasks
 CSRPortIRQIntent CSRPortIRQPolicy CSRPortSatpStep CSRPortSatpMode CSRPortDecode CSRPortReserved CSRPortArithmetic
 CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

(* Independent read and update paths taken from the certified
   SATP chain in CSRPortIRQPorts. Keep the readback wire separate
   from the masked or disabled paths of the actual DUT. *)
Module RFJointSatpPaths.
Import CSRPortIRQWriteCones CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma satp_output choices phase te s :
 equations choices phase te s satp_slice -> widths te satp_widths ->
 TE.vtyp 76565%num te=Fuint 64 -> TE.vtyp 76566%num te=Fuint 64 ->
 TE.vtyp 11069%num te=Fuint 64 ->
 Store.acc 76565%num s=norm (Store.acc 76565%num s) ->
 Store.acc 76566%num s=norm (Store.acc 76566%num s) ->
 Store.acc 11069%num s=norm (Store.acc 11069%num s) ->
 active s 10430%num=false ->
 Store.acc 9672%num s=Store.acc 76566%num s /\
 Store.acc 10487%num s=norm (resolve (satp_write s) (Store.acc 11069%num s)) /\
 Store.acc 21029%num s=Store.acc 11069%num s /\
 wire te s 11619%num (zeros 64) /\
 wire te s 11618%num (resolve (satp_write s) (Store.acc 11069%num s)) /\
 wire te s 76669%num (resolve (satp_port s) (Store.acc 76565%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76553:wire te s 76565%num (Store.acc 76565%num s):=conj Tv V.
 have H76554:wire te s 76566%num (Store.acc 76566%num s):=conj Td D.
 have H11069:wire te s 11069%num (Store.acc 11069%num s):=conj Tr R.
 destruct T as [T9672 T].
 destruct T as [T9072 T].
 destruct T as [T7706 T].
 destruct T as [T8620 T].
 destruct T as [T76114 T].
 destruct T as [T10487 T].
 destruct T as [T12156 T].
 destruct T as [T30913 T].
 destruct T as [T30919 T].
 destruct T as [T30924 T].
 destruct T as [T30930 T].
 destruct T as [T30936 T].
 destruct T as [T30967 T].
 destruct T as [T11070 T].
 destruct T as [T10162 T].
 destruct T as [T79222 T].
 destruct E as [E76685 E].
 destruct E as [E76114 E].
 destruct E as [E8620 E].
 destruct E as [E7705 E].
 destruct E as [E7706 E].
 destruct E as [E9071 E].
 destruct E as [E9072 E].
 destruct E as [E9672 E].
 destruct E as [E30913 E].
 destruct E as [E30919 E].
 destruct E as [E30924 E].
 destruct E as [E30930 E].
 destruct E as [E30936 E].
 destruct E as [E30967 E].
 destruct E as [E11070 E].
 destruct E as [E21029 E].
 destruct E as [E30939 E].
 destruct E as [E30938 E].
 destruct E as [E30937 E].
 destruct E as [E30931 E].
 destruct E as [E30935 E].
 destruct E as [E30934 E].
 destruct E as [E30933 E].
 destruct E as [E30932 E].
 destruct E as [E30925 E].
 destruct E as [E30929 E].
 destruct E as [E30928 E].
 destruct E as [E30927 E].
 destruct E as [E30926 E].
 destruct E as [E30920 E].
 destruct E as [E30923 E].
 destruct E as [E30922 E].
 destruct E as [E30921 E].
 destruct E as [E30914 E].
 destruct E as [E30918 E].
 destruct E as [E30917 E].
 destruct E as [E30916 E].
 destruct E as [E30915 E].
 destruct E as [E30908 E].
 destruct E as [E30912 E].
 destruct E as [E30911 E].
 destruct E as [E30910 E].
 destruct E as [E30909 E].
 destruct E as [E30907 E].
 destruct E as [E30906 E].
 destruct E as [E13538 E].
 destruct E as [E12156 E].
 destruct E as [E10487 E].
 destruct E as [E9974 E].
 destruct E as [E13034 E].
 destruct E as [E13033 E].
 destruct E as [E11619 E].
 destruct E as [E10162 E].
 destruct E as [E11618 E].
 destruct E as [E79222 E].
 destruct E as [E76657 E].
 have H76685 := alias choices phase te s (76697%num) (76566%num) _ E76685 H76554.
 have H76114 := connect choices phase te s (76126%num) (76697%num) _ E76114 T76114 H76685.
 have H8620 := connect choices phase te s (8620%num) (76126%num) _ E8620 T8620 H76114.
 have H7705 := alias choices phase te s (7705%num) (8620%num) _ E7705 H8620.
 have H7706 := connect choices phase te s (7706%num) (7705%num) _ E7706 T7706 H7705.
 have H9071 := alias choices phase te s (9071%num) (7706%num) _ E9071 H7706.
 have H9072 := connect choices phase te s (9072%num) (9071%num) _ E9072 T9072 H9071.
 have H9672 := connect choices phase te s (9672%num) (9072%num) _ E9672 T9672 H9072.
 have H30913 := leaf choices phase te s (30913%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30961%num)) (@Eref VarOrder.T (30960%num))) E30913 T30913.
 have H30919 := leaf choices phase te s (30919%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30956%num)) (@Eref VarOrder.T (30955%num))) E30919 T30919.
 have H30924 := leaf choices phase te s (30924%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30951%num)) (@Eref VarOrder.T (30950%num))) E30924 T30924.
 have H30930 := leaf choices phase te s (30930%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30946%num)) (@Eref VarOrder.T (30945%num))) E30930 T30930.
 have H30936 := leaf choices phase te s (30936%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30941%num)) (@Eref VarOrder.T (30940%num))) E30936 T30936.
 have H30967 := leaf choices phase te s (30967%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30969%num)) (@Eref VarOrder.T (30968%num))) E30967 T30967.
 have H11070 := connect choices phase te s (11070%num) (11069%num) _ E11070 T11070 H11069.
 have H21029 := alias choices phase te s (21029%num) (11070%num) _ E21029 H11070.
 pose e30939 := choose s (30905%num) (Some (Store.acc (30967%num) s)) None.
 have H30939 := branch choices phase te s (30939%num) (30905%num) (30967%num) (21029%num) (Some (Store.acc (30967%num) s)) None (Store.acc (11069%num) s) E30939 H30967 H21029.
 pose e30938 := choose s (30706%num) e30939 None.
 have H30938 := branch choices phase te s (30938%num) (30706%num) (30939%num) (21029%num) e30939 None (Store.acc (11069%num) s) E30938 H30939 H21029.
 pose e30937 := choose s (30666%num) e30938 None.
 have H30937 := branch choices phase te s (30937%num) (30666%num) (30938%num) (21029%num) e30938 None (Store.acc (11069%num) s) E30937 H30938 H21029.
 pose e30931 := choose s (30588%num) e30937 None.
 have H30931 := branch choices phase te s (30931%num) (30588%num) (30937%num) (21029%num) e30937 None (Store.acc (11069%num) s) E30931 H30937 H21029.
 pose e30935 := choose s (28562%num) (Some (Store.acc (30936%num) s)) e30931.
 have H30935 := branch choices phase te s (30935%num) (28562%num) (30936%num) (30931%num) (Some (Store.acc (30936%num) s)) e30931 (Store.acc (11069%num) s) E30935 H30936 H30931.
 pose e30934 := choose s (28545%num) e30935 e30931.
 have H30934 := branch choices phase te s (30934%num) (28545%num) (30935%num) (30931%num) e30935 e30931 (Store.acc (11069%num) s) E30934 H30935 H30931.
 pose e30933 := choose s (28538%num) e30934 e30931.
 have H30933 := branch choices phase te s (30933%num) (28538%num) (30934%num) (30931%num) e30934 e30931 (Store.acc (11069%num) s) E30933 H30934 H30931.
 pose e30932 := choose s (28500%num) e30933 e30931.
 have H30932 := branch choices phase te s (30932%num) (28500%num) (30933%num) (30931%num) e30933 e30931 (Store.acc (11069%num) s) E30932 H30933 H30931.
 pose e30925 := choose s (28418%num) e30932 e30931.
 have H30925 := branch choices phase te s (30925%num) (28418%num) (30932%num) (30931%num) e30932 e30931 (Store.acc (11069%num) s) E30925 H30932 H30931.
 pose e30929 := choose s (26392%num) (Some (Store.acc (30930%num) s)) e30925.
 have H30929 := branch choices phase te s (30929%num) (26392%num) (30930%num) (30925%num) (Some (Store.acc (30930%num) s)) e30925 (Store.acc (11069%num) s) E30929 H30930 H30925.
 pose e30928 := choose s (26375%num) e30929 e30925.
 have H30928 := branch choices phase te s (30928%num) (26375%num) (30929%num) (30925%num) e30929 e30925 (Store.acc (11069%num) s) E30928 H30929 H30925.
 pose e30927 := choose s (26368%num) e30928 e30925.
 have H30927 := branch choices phase te s (30927%num) (26368%num) (30928%num) (30925%num) e30928 e30925 (Store.acc (11069%num) s) E30927 H30928 H30925.
 pose e30926 := choose s (26329%num) e30927 e30925.
 have H30926 := branch choices phase te s (30926%num) (26329%num) (30927%num) (30925%num) e30927 e30925 (Store.acc (11069%num) s) E30926 H30927 H30925.
 pose e30920 := choose s (26247%num) e30926 e30925.
 have H30920 := branch choices phase te s (30920%num) (26247%num) (30926%num) (30925%num) e30926 e30925 (Store.acc (11069%num) s) E30920 H30926 H30925.
 pose e30923 := choose s (24187%num) (Some (Store.acc (30924%num) s)) e30920.
 have H30923 := branch choices phase te s (30923%num) (24187%num) (30924%num) (30920%num) (Some (Store.acc (30924%num) s)) e30920 (Store.acc (11069%num) s) E30923 H30924 H30920.
 pose e30922 := choose s (24168%num) e30923 e30920.
 have H30922 := branch choices phase te s (30922%num) (24168%num) (30923%num) (30920%num) e30923 e30920 (Store.acc (11069%num) s) E30922 H30923 H30920.
 pose e30921 := choose s (24129%num) e30922 e30920.
 have H30921 := branch choices phase te s (30921%num) (24129%num) (30922%num) (30920%num) e30922 e30920 (Store.acc (11069%num) s) E30921 H30922 H30920.
 pose e30914 := choose s (24051%num) e30921 e30920.
 have H30914 := branch choices phase te s (30914%num) (24051%num) (30921%num) (30920%num) e30921 e30920 (Store.acc (11069%num) s) E30914 H30921 H30920.
 pose e30918 := choose s (22025%num) (Some (Store.acc (30919%num) s)) e30914.
 have H30918 := branch choices phase te s (30918%num) (22025%num) (30919%num) (30914%num) (Some (Store.acc (30919%num) s)) e30914 (Store.acc (11069%num) s) E30918 H30919 H30914.
 pose e30917 := choose s (22008%num) e30918 e30914.
 have H30917 := branch choices phase te s (30917%num) (22008%num) (30918%num) (30914%num) e30918 e30914 (Store.acc (11069%num) s) E30917 H30918 H30914.
 pose e30916 := choose s (22003%num) e30917 e30914.
 have H30916 := branch choices phase te s (30916%num) (22003%num) (30917%num) (30914%num) e30917 e30914 (Store.acc (11069%num) s) E30916 H30917 H30914.
 pose e30915 := choose s (21965%num) e30916 e30914.
 have H30915 := branch choices phase te s (30915%num) (21965%num) (30916%num) (30914%num) e30916 e30914 (Store.acc (11069%num) s) E30915 H30916 H30914.
 pose e30908 := choose s (21887%num) e30915 e30914.
 have H30908 := branch choices phase te s (30908%num) (21887%num) (30915%num) (30914%num) e30915 e30914 (Store.acc (11069%num) s) E30908 H30915 H30914.
 pose e30912 := choose s (19693%num) (Some (Store.acc (30913%num) s)) e30908.
 have H30912 := branch choices phase te s (30912%num) (19693%num) (30913%num) (30908%num) (Some (Store.acc (30913%num) s)) e30908 (Store.acc (11069%num) s) E30912 H30913 H30908.
 pose e30911 := choose s (19676%num) e30912 e30908.
 have H30911 := branch choices phase te s (30911%num) (19676%num) (30912%num) (30908%num) e30912 e30908 (Store.acc (11069%num) s) E30911 H30912 H30908.
 pose e30910 := choose s (19670%num) e30911 e30908.
 have H30910 := branch choices phase te s (30910%num) (19670%num) (30911%num) (30908%num) e30911 e30908 (Store.acc (11069%num) s) E30910 H30911 H30908.
 pose e30909 := choose s (19631%num) e30910 e30908.
 have H30909 := branch choices phase te s (30909%num) (19631%num) (30910%num) (30908%num) e30910 e30908 (Store.acc (11069%num) s) E30909 H30910 H30908.
 pose e30907 := choose s (19553%num) e30909 e30908.
 have H30907 := branch choices phase te s (30907%num) (19553%num) (30909%num) (30908%num) e30909 e30908 (Store.acc (11069%num) s) E30907 H30909 H30908.
 pose e30906 := choose s (11610%num) e30907 None.
 have H30906 := branch choices phase te s (30906%num) (11610%num) (30907%num) (21029%num) e30907 None (Store.acc (11069%num) s) E30906 H30907 H21029.
 change (wire te s (30906%num) (resolve (satp_write s) (Store.acc (11069%num) s))) in H30906.
 have H13538 := alias choices phase te s (13538%num) (30906%num) _ E13538 H30906.
 have H12156 := connect choices phase te s (12156%num) (13538%num) _ E12156 T12156 H13538.
 have H10487 := connect choices phase te s (10487%num) (12156%num) _ E10487 T10487 H12156.
 have H13034 : wire te s (13034%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13034%num) _ E13034 Logic.eq_refl.
 have H13033 := alias choices phase te s (13033%num) (13034%num) _ E13033 H13034.
 have H11619 := alias choices phase te s (11619%num) (13033%num) _ E11619 H13033.
 have H10162 := connect choices phase te s (10162%num) (9672%num) _ E10162 T10162 H9672.
 have H11618 := select choices phase te s (11618%num) (10430%num) (10162%num) (12156%num) _ _ E11618 H10162 H12156.
 have H79222 := leaf choices phase te s (79234%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79237%num)) (@Eref VarOrder.T (79236%num))) E79222 T79222.
 have H76657 := select choices phase te s (76669%num) (79235%num) (79234%num) (76565%num) _ _ E76657 H79222 H76553.
 split;first exact (Logic.eq_trans (proj2 H9672) (Logic.eq_sym D)).
 split;first exact (proj2 H10487).
 split;first exact (Logic.eq_trans (proj2 H21029) (Logic.eq_sym R)).
 split;first exact H11619. split.
 - destruct H11618 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 unfold satp_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76657.
Qed.
End RFJointSatpPaths.
Module RFJointSatpLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortIRQBindings CSRPortIRQPorts.CSRPortIRQPorts CSRPortIRQTrace.CSRPortIRQTrace
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.

Import CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions.
Local Notation supported := CSRPortSatpMode.CSRPortSatpMode.valid_mode.
Definition datum cmd:=match cmd with Access _ op=>data op end.
Definition direct (op:option command):=forall old,
 option_map (reference old) op=option_map datum op.
Lemma choose_direct c a b: direct a -> direct b -> direct (branch c a b).
Proof. case:c=> A B;[exact A|exact B]. Qed.
Lemma direct_spec s:direct (satp_reference s).
Proof.
 have N:direct None by move=>old.
 have L op:direct (Some (Access Satp op)) by move=>old.
 pose e30939:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None.
 have He30939:direct e30939:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op0 s))) None (L (op0 s)) N.
 pose e30938:=branch (active s (30706%num)) e30939 None.
 have He30938:direct e30938:=choose_direct (active s (30706%num)) e30939 None He30939 N.
 pose e30937:=branch (active s (30666%num)) e30938 None.
 have He30937:direct e30937:=choose_direct (active s (30666%num)) e30938 None He30938 N.
 pose e30931:=branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None.
 have He30931:direct e30931:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e30937 None He30937 N.
 pose e30935:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931.
 have He30935:direct e30935:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op1 s))) e30931 (L (op1 s)) He30931.
 pose e30934:=branch (active s (28545%num)) e30935 e30931.
 have He30934:direct e30934:=choose_direct (active s (28545%num)) e30935 e30931 He30935 He30931.
 pose e30933:=branch (active s (28538%num)) e30934 e30931.
 have He30933:direct e30933:=choose_direct (active s (28538%num)) e30934 e30931 He30934 He30931.
 pose e30932:=branch (active s (28500%num)) e30933 e30931.
 have He30932:direct e30932:=choose_direct (active s (28500%num)) e30933 e30931 He30933 He30931.
 pose e30925:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931.
 have He30925:direct e30925:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e30932 e30931 He30932 He30931.
 pose e30929:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925.
 have He30929:direct e30929:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op2 s))) e30925 (L (op2 s)) He30925.
 pose e30928:=branch (active s (26375%num)) e30929 e30925.
 have He30928:direct e30928:=choose_direct (active s (26375%num)) e30929 e30925 He30929 He30925.
 pose e30927:=branch (active s (26368%num)) e30928 e30925.
 have He30927:direct e30927:=choose_direct (active s (26368%num)) e30928 e30925 He30928 He30925.
 pose e30926:=branch (active s (26329%num)) e30927 e30925.
 have He30926:direct e30926:=choose_direct (active s (26329%num)) e30927 e30925 He30927 He30925.
 pose e30920:=branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925.
 have He30920:direct e30920:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e30926 e30925 He30926 He30925.
 pose e30923:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920.
 have He30923:direct e30923:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op3 s))) e30920 (L (op3 s)) He30920.
 pose e30922:=branch (active s (24168%num)) e30923 e30920.
 have He30922:direct e30922:=choose_direct (active s (24168%num)) e30923 e30920 He30923 He30920.
 pose e30921:=branch (active s (24129%num)) e30922 e30920.
 have He30921:direct e30921:=choose_direct (active s (24129%num)) e30922 e30920 He30922 He30920.
 pose e30914:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920.
 have He30914:direct e30914:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e30921 e30920 He30921 He30920.
 pose e30918:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914.
 have He30918:direct e30918:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op4 s))) e30914 (L (op4 s)) He30914.
 pose e30917:=branch (active s (22008%num)) e30918 e30914.
 have He30917:direct e30917:=choose_direct (active s (22008%num)) e30918 e30914 He30918 He30914.
 pose e30916:=branch (active s (22003%num)) e30917 e30914.
 have He30916:direct e30916:=choose_direct (active s (22003%num)) e30917 e30914 He30917 He30914.
 pose e30915:=branch (active s (21965%num)) e30916 e30914.
 have He30915:direct e30915:=choose_direct (active s (21965%num)) e30916 e30914 He30916 He30914.
 pose e30908:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914.
 have He30908:direct e30908:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e30915 e30914 He30915 He30914.
 pose e30912:=branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908.
 have He30912:direct e30912:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 384)))) (Some (Access Satp (op5 s))) e30908 (L (op5 s)) He30908.
 pose e30911:=branch (active s (19676%num)) e30912 e30908.
 have He30911:direct e30911:=choose_direct (active s (19676%num)) e30912 e30908 He30912 He30908.
 pose e30910:=branch (active s (19670%num)) e30911 e30908.
 have He30910:direct e30910:=choose_direct (active s (19670%num)) e30911 e30908 He30911 He30908.
 pose e30909:=branch (active s (19631%num)) e30910 e30908.
 have He30909:direct e30909:=choose_direct (active s (19631%num)) e30910 e30908 He30910 He30908.
 pose e30907:=branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908.
 have He30907:direct e30907:=choose_direct (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e30909 e30908 He30909 He30908.
 pose e30906:=branch (active s (11610%num)) e30907 None.
 have He30906:direct e30906:=choose_direct (active s (11610%num)) e30907 None He30907 N.
 exact He30906.
Qed.
Definition dport s :=if reset s then Some (zeros 64) else option_map datum (satp_issue s).
Definition rport (entry:bool*Store.t) :=
 if entry.1 && active entry.2 10444%num then Some (zeros 64) else option_map datum (satp_reference entry.2).
Definition tagged (past:seq Store.t):=List.map (pair true) past.
Definition samples_at_output (xs:seq Store.t):=
 if xs is y::past then (false,y)::tagged past else [::].
Definition core := LatestVisibleWrite.latest dport norm (zeros 64).
Definition spec xs := LatestVisibleWrite.latest rport norm (zeros 64) (tagged xs).
Definition visible xs := LatestVisibleWrite.latest rport norm (zeros 64) (samples_at_output xs).
Lemma sized {A:Type} (op:A->option bits) xs :
 size (LatestVisibleWrite.latest op norm (zeros 64) xs)=64.
Proof.
 elim:xs=>[|x xs IH];first reflexivity.
 cbn [LatestVisibleWrite.latest]. case:(op x)=>[v|];last exact IH.
 by rewrite /norm fit_uint_low size_low.
Qed.
Lemma core_size xs:size (core xs)=64.
Proof. exact (sized dport xs). Qed.
Lemma spec_size xs:size (spec xs)=64.
Proof. exact (sized rport (tagged xs)). Qed.
Lemma visible_size xs:size (visible xs)=64.
Proof. exact (sized rport (samples_at_output xs)). Qed.
Lemma canon a:size a=64 -> a=norm a.
Proof. by move=> W;rewrite /norm fit_at_width. Qed.
Lemma current s xs:visible (s::xs)=norm (resolve (option_map datum (satp_reference s)) (spec xs)).
Proof.
 change ((if option_map datum (satp_reference s) is Some a then norm a else spec xs)=
   norm (resolve (option_map datum (satp_reference s)) (spec xs))).
 case:(option_map datum (satp_reference s))=>[v|];first reflexivity.
 exact (canon _ (spec_size xs)).
Qed.
Lemma issued s old:
 option_map (candidate old) (satp_issue s)=option_map datum (satp_issue s).
Proof.
 unfold satp_issue. case:(reset s);first reflexivity.
 case:ifP;reflexivity.
Qed.
Definition held (xs:seq Store.t) (a:C.module_state):=
 Store.acc 76565%num (C.next_registers a)=core xs /\
 Store.acc 76566%num (C.next_registers a)=core (behead xs) /\
 Store.acc 11069%num (C.next_registers a)=spec xs.
Definition ports (xs:seq Store.t) (s:Store.t):=
 Store.acc 9672%num s=core (behead (behead xs)) /\
 Store.acc 10487%num s=visible xs.
Lemma input_view {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortIRQWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortIRQWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76565%num x=Store.acc 76565%num (C.next_registers old) /\
 Store.acc 76566%num x=Store.acc 76566%num (C.next_registers old) /\
 Store.acc 11069%num x=Store.acc 11069%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76565%num ltac:(by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ satp_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76566%num ltac:(right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ satp_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11069%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ satp_spec_binding Curr)).
Qed.

Lemma step old past :
 C.state_at [::] prev=Some old -> held past old ->
 held (x::past) (view_state v) /\ ports (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76565%num x=norm (Store.acc 76565%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76566%num x=norm (Store.acc 76566%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11069%num x=norm (Store.acc 11069%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [Eq _]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [T _]:=widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   RFJointSatpPaths.satp_output choices phase _ _ Eq T
    (proj1 Types) (proj1 (proj2 Types))
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good (view_root v) in Good.
 have [IX IY]:=satp_projection x (proj1 Good) (proj1 (proj2 Good)).
 rewrite (issued x _) in IX. rewrite (direct_spec x _) in IY.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    satp_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    satp_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    satp_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76669%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (mux te x 10444%num 11619%num 11618%num _ _ Boot RefPort).
 change (Store.acc 76566%num (C.next_registers (view_state v))=norm (Store.acc 76565%num x)) in NextL.

 have Read:Store.acc 10487%num x=visible (x::past).
 { by rewrite Right R1 current IY. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76565%num (C.next_registers (view_state v))=core (x::past)).
   rewrite Dut D0. change ((if reset x then norm (zeros 64) else norm (resolve (satp_port x) (core past))) =
     (if dport x is Some value then norm value else core past)).
   rewrite /dport IX /issue. case:(reset x);first reflexivity.
   case:(satp_port x)=>[y|];first reflexivity.
   exact (Logic.eq_sym (canon _ (core_size past))).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11069%num (C.next_registers (view_state v))=spec (x::past)).
 rewrite Ref R1. change ((if active x 10444%num then norm (zeros 64) else norm (resolve (satp_write x) (spec past))) =
     (if rport (true,x) is Some value then norm value else spec past)).
 have Head:rport (true,x)=(if active x 10444%num then Some (zeros 64) else option_map datum (satp_reference x)) by reflexivity.
 rewrite Head IY.
 case:(active x 10444%num);first reflexivity.
 case:(satp_write x)=>[y|];first reflexivity.
 exact (Logic.eq_sym (canon _ (spec_size past))).
Qed.
End Edge.

(* Every actual update either holds the satp register or writes a
   supported MODE. Use the existing unconditional register induction. *)
Theorem history choices init initial xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final stores ->
 CSRPortSatpStep.CSRPortSatpStep.saved final /\
 supported (core (behead stores)) /\ supported (core (behead (behead stores))) /\
 exists state, C.state_at [::] final=Some state /\ held stores state /\
  (stores<>[::] -> ports stores (C.current_values state)).
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - split;first exact (CSRPortSatpStep.CSRPortSatpStep.initial _ _ _ Init).
   split;first reflexivity. split;first reflexivity.
   have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
     RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   have [_ Z]:=CSRPortIRQStep.satp_initialize choices F.Initial None _ _ _ _ _ Logic.I Open.
   exists next. split;first exact Here. split;last exact (fun N => False_rect _ (N Logic.eq_refl)).
   change (C.next_registers next = i) in Fin. unfold held. rewrite Fin. exact Z.
 move:IH=>[Save [Mode [_ [old [Before [Hold _]]]]]].
 have [Next Now]:=CSRPortSatpStep.CSRPortSatpStep.step _ _ _ _ _ Save Eval.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [Data Out]:=step v Eval old prior Before Hold.
 split;first exact Next. split.
 - have Now0:supported (Store.acc 76565%num (lane_store v)):=Now _ (view_root v).
   rewrite (proj1 (carry v Eval old Before)) (proj1 Hold) in Now0. exact Now0.
 split;first exact Mode.
 exists (view_state v). split;first exact (view_root v).
 exact (conj Data (fun _=>Out)).
Qed.
Definition action {A:Type} (port:A->option bits) i e :=
 option_map (fun value=>nth false (norm value) i) (port e).
Lemma source_bit {A:Type} (port:A->option bits) i xs :
 nth false (LatestVisibleWrite.latest port norm (zeros 64) xs) i =
 LatestVisibleWrite.latest (action port i) (fun bit=>bit) false xs.
Proof.
 elim:xs=>[|e xs IH];first by cbn [LatestVisibleWrite.latest];rewrite /zeros nth_nseq;case:(i<64).
 cbn [LatestVisibleWrite.latest]. rewrite /action. case:(port e)=>[a|];first reflexivity.
 exact IH.
Qed.
Definition agreement stores :=
 forall i,i<64 -> LatestBoolSources.LatestBoolSources.source_agreement
   (action dport i) (action rport i) false false (behead (behead stores)) (samples_at_output stores).
Lemma whole stores:agreement stores <-> core (behead (behead stores))=visible stores.
Proof.
 split.
 - move=> Bits. apply (@eq_from_nth _ false);first by rewrite core_size visible_size.
   move=> i. rewrite core_size. move=> Bound.
   rewrite /core /visible !source_bit.
   exact (proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) (Bits i Bound)).
 move=> Eq i Bound. apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 rewrite -(source_bit dport i (behead (behead stores))) -(source_bit rport i (samples_at_output stores)).
 exact (f_equal (fun w => nth false w i) Eq).
Qed.
Lemma observed:List.In CSR_satp rows.
Proof. do 13 right; by left. Qed.
Definition preserved stores:=supported (visible stores) /\ agreement stores.
Section Terminal.
Context {choices:F.invalid_choices} {inputs:seq (VarOrder.T*seq bits)} {result:C.execution}.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Lemma ready past:
 RFObservation.logged choices initial (samples inputs) (C.final_state result) past ->
 CheckerRows.CheckerRows.enabled CSR_satp choices (R.observation_phase inputs) state ->
 supported (core (behead (behead past))) /\ ports past (C.current_values state).
Proof.
 move=> Log On.
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit CSR_satp 9975%num
   choices (R.observation_phase inputs) state Logic.eq_refl On.
 have Active:is_zero (Store.acc 8990%num (C.current_values state))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values state)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [q [older Shape]]:=CSRPortPCResolved77.CSRPortPCResolved77.live _ _ _ _ _ _ _
    Init Log (S.root Snap) Active.
 have [_ [_ [Mode [st [Root [_ Raw]]]]]]:=history _ _ _ _ _ _ Init Log.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst st.
 exact (conj Mode (Raw ltac:(by rewrite Shape))).
Qed.
Lemma local_iff stores :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (CheckerRows.CheckerRows.property CSR_satp choices (R.observation_phase inputs) (C.final_state result) <->
  (CheckerRows.CheckerRows.enabled CSR_satp choices (R.observation_phase inputs) state -> preserved stores)).
Proof.
 move=> Log. split.
 - move=> Check On. have [Mode [D R0]]:=ready stores Log On.
   
   have L:size (Store.acc 9672%num (C.current_values state))=64.
   { by rewrite D core_size. }
   have W:size (Store.acc 10487%num (C.current_values state))=64.
   { by rewrite R0 visible_size. }
   have Eq:=CheckerRowsExact.CheckerRowsExact.operands_necessary Snap CSR_satp observed L W Check On.
   have Raw:Store.acc 9672%num (C.current_values state)=Store.acc 10487%num (C.current_values state):=Eq.
   have Same:=Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans Raw R0).
   split;last exact (proj2 (whole stores) Same).
   by rewrite -Same.
 move=> Consistent. apply (CheckerRows.CheckerRows.from_operands Snap CSR_satp observed).
 move=> On. have [_ [D R0]]:=ready stores Log On.
 exact (Logic.eq_trans D (Logic.eq_trans (proj1 (whole stores) (proj2 (Consistent On))) (Logic.eq_sym R0))).
Qed.
End Terminal.
Definition scope choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled CSR_satp choices (R.observation_phase inputs) state ->
 preserved stores.
Theorem run_iff choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_68_19 choices (R.observation_phase inputs) (C.final_state result) <->
  scope choices inputs result).
Proof.
 move=> Run. have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores state Init Log Root.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (local_iff initial Init st te Snap stores Log) Check).
 move=> Policy.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff start Init st te Snap stores Log) (Policy start stores st Init Log (S.root Snap))).
Qed.

Theorem unsupported_last choices inputs result start stores state newer e older value :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled CSR_satp choices (R.observation_phase inputs) state ->
 samples_at_output stores=List.app newer (e::older) ->
 List.Forall (fun t=>rport t=None) newer ->
 rport e=Some value -> ~supported (norm value) ->
 ~lo_assert_backend_wbu_checker_checker_assert_68_19 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Init Log Root On Split Quiet Write Bad Check.
 have [Mode _]:=proj1 (run_iff _ _ _ Run) Check start stores state Init Log Root On.
 rewrite /visible Split (LatestVisibleWrite.latest_skip rport norm (zeros 64) newer (e::older) Quiet) in Mode.
 cbn [LatestVisibleWrite.latest] in Mode. rewrite Write in Mode. exact (Bad Mode).
Qed.
End RFJointSatpLedger.
Definition satp_visible_audit :=
 (@RFJointSatpPaths.satp_output,
  @RFJointSatpLedger.direct_spec,
  @RFJointSatpLedger.issued,
  @RFJointSatpLedger.step,
  @RFJointSatpLedger.history,
  @RFJointSatpLedger.source_bit,
  @RFJointSatpLedger.whole,
  @RFJointSatpLedger.local_iff,
  @RFJointSatpLedger.run_iff,
  @RFJointSatpLedger.unsupported_last).
Print Assumptions satp_visible_audit.
