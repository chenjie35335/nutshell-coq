From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutFixed Require Import TLBBindings TLBAddressBindings.
From NutFixed Require Import TLBReadMuxGeneral.
Import AddressBindings.
Module TLBAddressReport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
(* This is the unchanged DUT report mux, including all non-response and
   reset cases. Its 32-bit physical address bound is proved, not assumed. *)
Theorem report : size (Store.acc 3649%num s) = 32 /\
 Store.acc 4278%num s =
 (if TLBReadMuxGeneral.TLBReadMuxGeneral.selected s then zext 32 (Store.acc 3649%num s) else zeros 64).
Proof.
 have T4298 := (typ snap 4298%num 3 ltac:(unfold fields; do 0 right; by left)).
 have T3605 := (typ snap 3605%num 64 ltac:(unfold fields; do 1 right; by left)).
 have T3649 := (typ snap 3649%num 32 ltac:(unfold fields; do 2 right; by left)).
 have T3644 := (typ snap 3644%num 1 ltac:(unfold fields; do 3 right; by left)).
 have T3607 := (typ snap 3607%num 1 ltac:(unfold fields; do 4 right; by left)).
 have N5017 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5017%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. left. reflexivity. }
 have N5042 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5042%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. left. reflexivity. }
 have N5059 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5059%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (4298%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. left. reflexivity. }
 have N4282 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4282%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. left. reflexivity. }
 have N5093 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5093%num)
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3644%num)) (@Eref VarOrder.T (3607%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. left. reflexivity. }
 have N5025 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5025%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. left. reflexivity. }
 have N5027 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5027%num)
  (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. left. reflexivity. }
 have N5029 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5029%num)
  (@Econst VarOrder.T (Fuint 1) [:: false]).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. left. reflexivity. }
 have N5072 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5072%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3605%num)) (@Eref VarOrder.T (5025%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5073 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5073%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (3649%num)) (@Eref VarOrder.T (5027%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5074 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5074%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5029%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5051 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5051%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5072%num)) (@Eref VarOrder.T (5025%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5052 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5052%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5073%num)) (@Eref VarOrder.T (5027%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5053 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5053%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5074%num)) (@Eref VarOrder.T (5029%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5024 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5024%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5051%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5026 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5026%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5052%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N5028 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (5028%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5053%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4589 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4589%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5025%num)) (@Eref VarOrder.T (5024%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4590 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4590%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5027%num)) (@Eref VarOrder.T (5026%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4591 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4591%num)
  (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5029%num)) (@Eref VarOrder.T (5028%num))).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4275 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4275%num)
  (@Eref VarOrder.T (4589%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4278 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4278%num)
  (@Eref VarOrder.T (4590%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have N4280 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s (4280%num)
  (@Eref VarOrder.T (4591%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have Width : size (Store.acc (3649%num) s) = 32.
 { have [word [Ev Fit]] := S.connections snap (3649%num) (@Eref VarOrder.T (4321%num)) ProtocolConnections.member98488.
   by rewrite Fit T3649 fit_uint_low size_low. }
 have [T4282 [T4275 [T4278 [T4280 Captured]]]] := TLBReadMuxGeneral.TLBReadMuxGeneral.capture
 choices phase te s T4298 T3605 T3649 T3644 T3607
 N5017 N5042 N5059 N4282 N5093 N5025 N5027 N5029 N5072 N5073 N5074 N5051 N5052 N5053 N5024 N5026 N5028 N4589 N4590 N4591 N4275 N4278 N4280 Width.
 exact (conj Width (proj1 (proj2 Captured))).
Qed.
Theorem report_size : size (Store.acc 4278%num s) = 64.
Proof.
 have [Width Formula] := report.
 rewrite Formula. case: (TLBReadMuxGeneral.TLBReadMuxGeneral.selected s).
 - by rewrite size_zext Width.
 - exact (size_zeros 64).
Qed.
Theorem report_upper_zero : high 32 (Store.acc 4278%num s) = zeros 32.
Proof.
 have [Width Formula] := report.
 rewrite Formula. case: (TLBReadMuxGeneral.TLBReadMuxGeneral.selected s).
 - unfold zext. exact (@high_size_cat 32 _ _ (size_zeros 32)).
 - exact (high_zeros 32 64).
Qed.
End Runtime.
End TLBAddressReport.
Print Assumptions TLBAddressReport.report.
Print Assumptions TLBAddressReport.report_upper_zero.
