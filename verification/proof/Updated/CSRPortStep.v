From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero CSRRegister CSRPortCones CSRPortBindings.

Module CSRPortStep.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
(* The delayed DUT copy, its source register, and the reference register
   are the only state carried between observations for each ID. *)

Definition mscratch_zero (s : Store.t) :=
 Store.acc (76585%num) s = zeros 64 /\ Store.acc (76586%num) s = zeros 64 /\
 Store.acc (11505%num) s = zeros 64.

Theorem mscratch_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mscratch_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mscratch_zero s' /\ mscratch_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem mscratch_edge choices phase known s te initial raw final :
 CSRPortCones.CSRPortCones.equations choices phase te s CSRPortCones.CSRPortCones.mscratch_slice ->
 CSRPortCones.CSRPortCones.widths te CSRPortCones.CSRPortCones.mscratch_widths -> CSRPortCones.CSRPortCones.mscratch_quiet s ->
 TE.vtyp (76585%num) te = Fuint 64 -> TE.vtyp (76586%num) te = Fuint 64 ->
 TE.vtyp (11505%num) te = Fuint 64 ->
 mscratch_zero s ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (10012%num) s = [::true] /\ mscratch_zero final.
Proof.
 move=> E W Quiet Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset [Sync Hold]]] := CSRPortCones.CSRPortCones.mscratch_predicate_and_feedback choices phase te s E W Quiet (conj Tv V)
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold mscratch_zero. split.
 - apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.mscratch_dut_binding Drives Fits Logic.eq_refl).
   exact (CSRRegister.CSRRegister.hold (76667%num) (76030%num) s te Hold).
 - split.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.mscratch_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.mscratch_spec_binding Drives Fits Logic.eq_refl).
     exact (CSRRegister.CSRRegister.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions mscratch_initialize.
Print Assumptions mscratch_edge.

Definition sscratch_zero (s : Store.t) :=
 Store.acc (76555%num) s = zeros 64 /\ Store.acc (76556%num) s = zeros 64 /\
 Store.acc (11077%num) s = zeros 64.

Theorem sscratch_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => sscratch_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 sscratch_zero s' /\ sscratch_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem sscratch_edge choices phase known s te initial raw final :
 CSRPortCones.CSRPortCones.equations choices phase te s CSRPortCones.CSRPortCones.sscratch_slice ->
 CSRPortCones.CSRPortCones.widths te CSRPortCones.CSRPortCones.sscratch_widths -> CSRPortCones.CSRPortCones.sscratch_quiet s ->
 TE.vtyp (76555%num) te = Fuint 64 -> TE.vtyp (76556%num) te = Fuint 64 ->
 TE.vtyp (11077%num) te = Fuint 64 ->
 sscratch_zero s ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (9976%num) s = [::true] /\ sscratch_zero final.
Proof.
 move=> E W Quiet Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset [Sync Hold]]] := CSRPortCones.CSRPortCones.sscratch_predicate_and_feedback choices phase te s E W Quiet (conj Tv V)
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold sscratch_zero. split.
 - apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.sscratch_dut_binding Drives Fits Logic.eq_refl).
   exact (CSRRegister.CSRRegister.hold (76653%num) (76030%num) s te Hold).
 - split.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.sscratch_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.sscratch_spec_binding Drives Fits Logic.eq_refl).
     exact (CSRRegister.CSRRegister.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions sscratch_initialize.
Print Assumptions sscratch_edge.

Definition pmpcfg0_zero (s : Store.t) :=
 Store.acc (76551%num) s = zeros 64 /\ Store.acc (76552%num) s = zeros 64 /\
 Store.acc (11487%num) s = zeros 64.

Theorem pmpcfg0_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpcfg0_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpcfg0_zero s' /\ pmpcfg0_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem pmpcfg0_edge choices phase known s te initial raw final :
 CSRPortCones.CSRPortCones.equations choices phase te s CSRPortCones.CSRPortCones.pmpcfg0_slice ->
 CSRPortCones.CSRPortCones.widths te CSRPortCones.CSRPortCones.pmpcfg0_widths -> CSRPortCones.CSRPortCones.pmpcfg0_quiet s ->
 TE.vtyp (76551%num) te = Fuint 64 -> TE.vtyp (76552%num) te = Fuint 64 ->
 TE.vtyp (11487%num) te = Fuint 64 ->
 pmpcfg0_zero s ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (9972%num) s = [::true] /\ pmpcfg0_zero final.
Proof.
 move=> E W Quiet Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset [Sync Hold]]] := CSRPortCones.CSRPortCones.pmpcfg0_predicate_and_feedback choices phase te s E W Quiet (conj Tv V)
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold pmpcfg0_zero. split.
 - apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg0_dut_binding Drives Fits Logic.eq_refl).
   exact (CSRRegister.CSRRegister.hold (76666%num) (76030%num) s te Hold).
 - split.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.pmpcfg0_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.pmpcfg0_spec_binding Drives Fits Logic.eq_refl).
     exact (CSRRegister.CSRRegister.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions pmpcfg0_initialize.
Print Assumptions pmpcfg0_edge.

Definition pmpcfg1_zero (s : Store.t) :=
 Store.acc (76549%num) s = zeros 64 /\ Store.acc (76550%num) s = zeros 64 /\
 Store.acc (11485%num) s = zeros 64.

Theorem pmpcfg1_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpcfg1_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpcfg1_zero s' /\ pmpcfg1_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Theorem pmpcfg1_edge choices phase known s te initial raw final :
 CSRPortCones.CSRPortCones.equations choices phase te s CSRPortCones.CSRPortCones.pmpcfg1_slice ->
 CSRPortCones.CSRPortCones.widths te CSRPortCones.CSRPortCones.pmpcfg1_widths -> CSRPortCones.CSRPortCones.pmpcfg1_quiet s ->
 TE.vtyp (76549%num) te = Fuint 64 -> TE.vtyp (76550%num) te = Fuint 64 ->
 TE.vtyp (11485%num) te = Fuint 64 ->
 pmpcfg1_zero s ->
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc (9970%num) s = [::true] /\ pmpcfg1_zero final.
Proof.
 move=> E W Quiet Tv Td Tr [V [Delay Ref]] Drives Fits.
 have [Check [Reset [Sync Hold]]] := CSRPortCones.CSRPortCones.pmpcfg1_predicate_and_feedback choices phase te s E W Quiet (conj Tv V)
    (conj Td Delay) (conj Tr Ref).
 split; first exact Check.
 unfold pmpcfg1_zero. split.
 - apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg1_dut_binding Drives Fits Logic.eq_refl).
   exact (CSRRegister.CSRRegister.hold (76665%num) (76030%num) s te Hold).
 - split.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.pmpcfg1_delay_binding Drives Fits Logic.eq_refl). exact V.
   + apply (CSRRegister.CSRRegister.next_zero choices phase [::] _ known s te initial raw final _ _ _ _ _ _
       CSRPortBindings.CSRPortBindings.pmpcfg1_spec_binding Drives Fits Logic.eq_refl).
     exact (CSRRegister.CSRRegister.feedback _ _ (10444%num) s te 64 Reset Sync).
Qed.
Print Assumptions pmpcfg1_initialize.
Print Assumptions pmpcfg1_edge.

End CSRPortStep.
