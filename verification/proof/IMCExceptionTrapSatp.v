From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRSoftwareWriteEnableZero DUTTrapRedirectBindings DUTLSUSATPTypes MscratchWriteOwnerZero ParameterizedRFTransitionCone ActualRegisterLane.
Module IMCExceptionTrapSatp.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).

(* Legal IMC permits jump-class CSR uses and excludes register writes.
   This is sufficient to eliminate the higher priority SATP redirect. *)
Lemma satp_clear :
 (is_zero (Store.acc 41543%num wires)=true \/ Store.acc 41539%num wires=from_nat 7 0) ->
 is_zero (Store.acc 43136%num wires)=true.
Proof.
 move=>Nonwrite.
 have Disable:=CSRSoftwareWriteEnableZero.CSRSoftwareWriteEnableZero.actual_nonwrite_path view Nonwrite.
 have Compare:List.In lo_module_0_stmt_19682 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending.
   cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In]. tauto. }
 have Satp:List.In lo_module_0_stmt_19683 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending.
   cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In]. tauto. }
 unfold lo_module_0_stmt_19682 in Compare. unfold lo_module_0_stmt_19683 in Satp.
 have T:=proj1(at_node _ _ Compare).
 change(TE.vtyp 43723%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T.
 have U:=DUTLSUSATPTypes.DUTLSUSATPTypes.node_type_1 _ _ _ _ _ view 43314%num
    ltac:(cbn[DUTLSUSATPTypes.DUTLSUSATPTypes.targets_1 List.In];tauto).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ Satp) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite T U in V. rewrite V. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Disable).
Qed.

End Actual.
Print Assumptions satp_clear.
End IMCExceptionTrapSatp.
