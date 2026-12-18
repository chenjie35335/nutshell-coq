From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CSRZero CSRRegister CSRIdCones CSRIdBindings.

Module CSRIdStep.
Module B := CSRRegister.CSRRegister.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module Z := CSRZero.CSRZero.
Module Q := CSRIdCones.CSRIdCones.
Module D := CSRIdBindings.CSRIdBindings.

Local Opaque lo_module_0_stmts C.reg_ids.
(* The delayed DUT copy, its source register, and the reference register
   are the only state carried between observations for each ID. *)

Definition mhartid_zero (s : Store.t) :=
 Store.acc (76601%num) s = zeros 64 /\ Store.acc (76602%num) s = zeros 64 /\
 Store.acc (11527%num) s = zeros 64.

Theorem mhartid_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mhartid_zero (C.next_registers p) end) ->
 R.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mhartid_zero s' /\ mhartid_zero rs'.
Proof.
 move=> Prev Init.
 have A := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mhartid_dut_binding.
 have B0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mhartid_delay_binding.
 have C0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mhartid_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem mhartid_edge choices phase known s te initial raw final :
 Q.equations choices phase te s Q.mhartid_slice ->
 Q.widths te Q.mhartid_widths ->
 TE.vtyp (76601%num) te = Fuint 64 -> TE.vtyp (76602%num) te = Fuint 64 ->
 TE.vtyp (11527%num) te = Fuint 64 ->
 mhartid_zero s ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (10016%num) s = [::true] /\ mhartid_zero final.
Proof.
 move=> E W Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset Sync]] := Q.mhartid_predicate_and_feedback choices phase te s E W
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold mhartid_zero. split.
 - apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    D.mhartid_dut_binding Drives Fits Logic.eq_refl).
   exact (B.hold (76601%num) (76042%num) s te (conj Tv V)).
 - split.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mhartid_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mhartid_spec_binding Drives Fits Logic.eq_refl).
     exact (B.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions mhartid_initialize.
Print Assumptions mhartid_edge.

Definition mimpid_zero (s : Store.t) :=
 Store.acc (76603%num) s = zeros 64 /\ Store.acc (76604%num) s = zeros 64 /\
 Store.acc (11529%num) s = zeros 64.

Theorem mimpid_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mimpid_zero (C.next_registers p) end) ->
 R.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mimpid_zero s' /\ mimpid_zero rs'.
Proof.
 move=> Prev Init.
 have A := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mimpid_dut_binding.
 have B0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mimpid_delay_binding.
 have C0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mimpid_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem mimpid_edge choices phase known s te initial raw final :
 Q.equations choices phase te s Q.mimpid_slice ->
 Q.widths te Q.mimpid_widths ->
 TE.vtyp (76603%num) te = Fuint 64 -> TE.vtyp (76604%num) te = Fuint 64 ->
 TE.vtyp (11529%num) te = Fuint 64 ->
 mimpid_zero s ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (10018%num) s = [::true] /\ mimpid_zero final.
Proof.
 move=> E W Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset Sync]] := Q.mimpid_predicate_and_feedback choices phase te s E W
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold mimpid_zero. split.
 - apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    D.mimpid_dut_binding Drives Fits Logic.eq_refl).
   exact (B.hold (76603%num) (76042%num) s te (conj Tv V)).
 - split.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mimpid_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mimpid_spec_binding Drives Fits Logic.eq_refl).
     exact (B.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions mimpid_initialize.
Print Assumptions mimpid_edge.

Definition marchid_zero (s : Store.t) :=
 Store.acc (76605%num) s = zeros 64 /\ Store.acc (76606%num) s = zeros 64 /\
 Store.acc (11531%num) s = zeros 64.

Theorem marchid_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => marchid_zero (C.next_registers p) end) ->
 R.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 marchid_zero s' /\ marchid_zero rs'.
Proof.
 move=> Prev Init.
 have A := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.marchid_dut_binding.
 have B0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.marchid_delay_binding.
 have C0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.marchid_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem marchid_edge choices phase known s te initial raw final :
 Q.equations choices phase te s Q.marchid_slice ->
 Q.widths te Q.marchid_widths ->
 TE.vtyp (76605%num) te = Fuint 64 -> TE.vtyp (76606%num) te = Fuint 64 ->
 TE.vtyp (11531%num) te = Fuint 64 ->
 marchid_zero s ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (10020%num) s = [::true] /\ marchid_zero final.
Proof.
 move=> E W Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset Sync]] := Q.marchid_predicate_and_feedback choices phase te s E W
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold marchid_zero. split.
 - apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    D.marchid_dut_binding Drives Fits Logic.eq_refl).
   exact (B.hold (76605%num) (76042%num) s te (conj Tv V)).
 - split.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.marchid_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.marchid_spec_binding Drives Fits Logic.eq_refl).
     exact (B.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions marchid_initialize.
Print Assumptions marchid_edge.

Definition mvendorid_zero (s : Store.t) :=
 Store.acc (76607%num) s = zeros 64 /\ Store.acc (76608%num) s = zeros 64 /\
 Store.acc (11533%num) s = zeros 32.

Theorem mvendorid_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mvendorid_zero (C.next_registers p) end) ->
 R.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mvendorid_zero s' /\ mvendorid_zero rs'.
Proof.
 move=> Prev Init.
 have A := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mvendorid_dut_binding.
 have B0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mvendorid_delay_binding.
 have C0 := B.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ D.mvendorid_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem mvendorid_edge choices phase known s te initial raw final :
 Q.equations choices phase te s Q.mvendorid_slice ->
 Q.widths te Q.mvendorid_widths ->
 TE.vtyp (76607%num) te = Fuint 64 -> TE.vtyp (76608%num) te = Fuint 64 ->
 TE.vtyp (11533%num) te = Fuint 32 ->
 mvendorid_zero s ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (10022%num) s = [::true] /\ mvendorid_zero final.
Proof.
 move=> E W Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset Sync]] := Q.mvendorid_predicate_and_feedback choices phase te s E W
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold mvendorid_zero. split.
 - apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    D.mvendorid_dut_binding Drives Fits Logic.eq_refl).
   exact (B.hold (76607%num) (76042%num) s te (conj Tv V)).
 - split.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mvendorid_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (B.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       D.mvendorid_spec_binding Drives Fits Logic.eq_refl).
     exact (B.feedback _ _ (10444%num) s te 32 Reset Sync).
Qed.
Print Assumptions mvendorid_initialize.
Print Assumptions mvendorid_edge.

End CSRIdStep.
