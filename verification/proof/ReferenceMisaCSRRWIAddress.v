From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceMscratchCSRRWIAddressBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.

Module ReferenceMisaCSRRWIAddress.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma instruction_wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.canonical_wire. unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.checked_wire in Check.
 rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9773%num) (Fuint 32) Found).
Qed.
Theorem actual_csrrwi_address {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (14936%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false;true;false;false;false;false;false;false;false;true;true;false;false] ->
 Store.acc (15513%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true;false;false;false;false;false;false;false;true;true;false;false].
Proof.
 move=> Valid Instruction.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.source_nodes NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier. constructor; first exact (instruction_wire_type view). constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1 (Fuint 1) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert1.
 have T15269:=Types1 (15269%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 0 right;left;reflexivity).
 have T15276:=Types1 (15276%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 1 right;left;reflexivity).
 have T16207:=Types1 (16207%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 2 right;left;reflexivity).
 have T17133:=Types1 (17133%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 3 right;left;reflexivity).
 have T40063:=Types1 (40063%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 4 right;left;reflexivity).
 have T40062:=Types1 (40062%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets1;do 5 right;left;reflexivity).
 have Types2:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets2 (Fuint 2) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert2.
 have Types3:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets3 (Fuint 3) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert3.
 have Types4:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets4 (Fuint 4) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert4.
 have Types5:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets5 (Fuint 5) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert5.
 have Types6:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets6 (Fuint 6) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert6.
 have Types7:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets7 (Fuint 7) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert7.
 have Types8:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets8 (Fuint 8) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert8.
 have Types9:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets9 (Fuint 9) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert9.
 have Types10:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets10 (Fuint 10) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert10.
 have Types11:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets11 (Fuint 11) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert11.
 have Types12:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12 (Fuint 12) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert12.
 have T40076:=Types12 (40076%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 0 right;left;reflexivity).
 have T40078:=Types12 (40078%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 1 right;left;reflexivity).
 have T40080:=Types12 (40080%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 2 right;left;reflexivity).
 have T40082:=Types12 (40082%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 3 right;left;reflexivity).
 have T40081:=Types12 (40081%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 71 right;left;reflexivity).
 have T40079:=Types12 (40079%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 72 right;left;reflexivity).
 have T40077:=Types12 (40077%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 73 right;left;reflexivity).
 have T40075:=Types12 (40075%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 74 right;left;reflexivity).
 have T40074:=Types12 (40074%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 75 right;left;reflexivity).
 have T40073:=Types12 (40073%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 76 right;left;reflexivity).
 have T39490:=Types12 (39490%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 77 right;left;reflexivity).
 have T35937:=Types12 (35937%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 84 right;left;reflexivity).
 have T35939:=Types12 (35939%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 85 right;left;reflexivity).
 have T35941:=Types12 (35941%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 86 right;left;reflexivity).
 have T35940:=Types12 (35940%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 92 right;left;reflexivity).
 have T35938:=Types12 (35938%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 93 right;left;reflexivity).
 have T35936:=Types12 (35936%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 94 right;left;reflexivity).
 have T35935:=Types12 (35935%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 95 right;left;reflexivity).
 have T35934:=Types12 (35934%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets12;do 96 right;left;reflexivity).
 have Types13:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets13 (Fuint 13) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert13.
 have Types20:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets20 (Fuint 20) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert20.
 have Types21:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets21 (Fuint 21) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert21.
 have Types32:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32 (Fuint 32) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert32.
 have T14936:=Types32 (14936%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32;do 2 right;left;reflexivity).
 have T40511:=Types32 (40511%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32;do 3 right;left;reflexivity).
 have T40510:=Types32 (40510%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32;do 4 right;left;reflexivity).
 have T40509:=Types32 (40509%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32;do 5 right;left;reflexivity).
 have T40508:=Types32 (40508%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets32;do 6 right;left;reflexivity).
 have Types43:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets43 (Fuint 43) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert43.
 have Types51:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets51 (Fuint 51) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert51.
 have Types52:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets52 (Fuint 52) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert52.
 have T40061:=Types52 (40061%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets52;do 3 right;left;reflexivity).
 have Types55:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets55 (Fuint 55) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert55.
 have Types58:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets58 (Fuint 58) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert58.
 have Types64:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.frontier NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64 (Fuint 64) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.cert64.
 have T39354:=Types64 (39354%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 0 right;left;reflexivity).
 have T39356:=Types64 (39356%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 1 right;left;reflexivity).
 have T39358:=Types64 (39358%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 2 right;left;reflexivity).
 have T39360:=Types64 (39360%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 3 right;left;reflexivity).
 have T39359:=Types64 (39359%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 130 right;left;reflexivity).
 have T39357:=Types64 (39357%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 131 right;left;reflexivity).
 have T39355:=Types64 (39355%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 132 right;left;reflexivity).
 have T39353:=Types64 (39353%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 133 right;left;reflexivity).
 have T39352:=Types64 (39352%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 134 right;left;reflexivity).
 have T39351:=Types64 (39351%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 135 right;left;reflexivity).
 have T23896:=Types64 (23896%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.targets64;do 136 right;left;reflexivity).
 have N40511:=Get lo_module_0_stmt_23786 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 3 right;left;reflexivity).
 have [Q40511 E40511]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40511%num) _ N40511 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40511.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40511.
 rewrite T14936 in E40511.
 rewrite Instruction in E40511.
 change (Store.acc (40511%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40511.
 have N15269:=Get lo_module_0_stmt_23787 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 4 right;left;reflexivity).
 have [Q15269 E15269]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15269%num) _ N15269 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15269.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15269.
 rewrite T40511 in E15269.
 rewrite E40511 in E15269.
 change (Store.acc (15269%num) store=[::false]) in E15269.
 have N40510:=Get lo_module_0_stmt_23790 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 5 right;left;reflexivity).
 have [Q40510 E40510]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40510%num) _ N40510 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40510.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40510.
 rewrite T14936 in E40510.
 rewrite Instruction in E40510.
 change (Store.acc (40510%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40510.
 have N15276:=Get lo_module_0_stmt_23791 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 6 right;left;reflexivity).
 have [Q15276 E15276]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15276%num) _ N15276 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15276.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15276.
 rewrite T40510 in E15276.
 rewrite E40510 in E15276.
 change (Store.acc (15276%num) store=[::false]) in E15276.
 have N40509:=Get lo_module_0_stmt_23794 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 7 right;left;reflexivity).
 have [Q40509 E40509]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40509%num) _ N40509 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40509.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40509.
 rewrite T14936 in E40509.
 rewrite Instruction in E40509.
 change (Store.acc (40509%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40509.
 have N16207:=Get lo_module_0_stmt_23795 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 8 right;left;reflexivity).
 have [Q16207 E16207]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16207%num) _ N16207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E16207.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16207.
 rewrite T40509 in E16207.
 rewrite E40509 in E16207.
 change (Store.acc (16207%num) store=[::false]) in E16207.
 have N40508:=Get lo_module_0_stmt_23798 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 9 right;left;reflexivity).
 have [Q40508 E40508]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40508.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40508.
 rewrite T14936 in E40508.
 rewrite Instruction in E40508.
 change (Store.acc (40508%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40508.
 have N17133:=Get lo_module_0_stmt_23799 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 10 right;left;reflexivity).
 have [Q17133 E17133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E17133.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17133.
 rewrite T40508 in E17133.
 rewrite E40508 in E17133.
 change (Store.acc (17133%num) store=[::true]) in E17133.
 have N40082:=Get lo_module_0_stmt_24436 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 14 right;left;reflexivity).
 have [Q40082 E40082]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40082%num) _ N40082 Logic.eq_refl.
 change (Store.acc (40082%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 12) (extract 31 20 (Store.acc (14936%num) store))) in E40082.
 rewrite Instruction in E40082.
 change (Store.acc (40082%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40082.
 have N40079:=Get lo_module_0_stmt_24505 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 83 right;left;reflexivity).
 have [Q40079 E40079]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40079%num) _ N40079 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40079.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40079.
 rewrite T40082 T40081 in E40079.
 rewrite E17133 in E40079.
 rewrite !zext0 in E40079.
 rewrite E40082 in E40079.
 change (Store.acc (40079%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40079.
 have N40077:=Get lo_module_0_stmt_24506 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 84 right;left;reflexivity).
 have [Q40077 E40077]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40077%num) _ N40077 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40077.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40077.
 rewrite T40080 T40079 in E40077.
 rewrite E16207 in E40077.
 rewrite !zext0 in E40077.
 rewrite E40079 in E40077.
 change (Store.acc (40077%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40077.
 have N40075:=Get lo_module_0_stmt_24507 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 85 right;left;reflexivity).
 have [Q40075 E40075]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40075%num) _ N40075 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40075.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40075.
 rewrite T40078 T40077 in E40075.
 rewrite E15276 in E40075.
 rewrite !zext0 in E40075.
 rewrite E40077 in E40075.
 change (Store.acc (40075%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40075.
 have N40074:=Get lo_module_0_stmt_24508 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 86 right;left;reflexivity).
 have [Q40074 E40074]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40074%num) _ N40074 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40074.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40074.
 rewrite T40076 T40075 in E40074.
 rewrite E15269 in E40074.
 rewrite !zext0 in E40074.
 rewrite E40075 in E40074.
 change (Store.acc (40074%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40074.
 have N40073:=Get lo_module_0_stmt_24509 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 87 right;left;reflexivity).
 have [Q40073 E40073]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40073%num) _ N40073 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40073.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40073.
 rewrite T40074 in E40073.
 rewrite Valid in E40073.
 rewrite !zext0 in E40073.
 rewrite E40074 in E40073.
 change (Store.acc (40073%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E40073.
 have N39490:=Get lo_module_0_stmt_24510 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 88 right;left;reflexivity).
 have [Q39490 E39490]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39490%num) _ N39490 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39490.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39490.
 rewrite T40073 in E39490.
 rewrite E40073 in E39490.
 change (Store.acc (39490%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E39490.
 have N40063:=Get lo_module_0_stmt_24523 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 95 right;left;reflexivity).
 have [Q40063 E40063]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40063%num) _ N40063 Logic.eq_refl.
 change (Store.acc (40063%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 11 11 (Store.acc (39490%num) store))) in E40063.
 rewrite E39490 in E40063.
 change (Store.acc (40063%num) store=[::false]) in E40063.
 have N40062:=Get lo_module_0_stmt_24524 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 96 right;left;reflexivity).
 have [Q40062 E40062]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40062%num) _ N40062 Logic.eq_refl.
 change (Store.acc (40062%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (40063%num) store))) in E40062.
 rewrite E40063 in E40062.
 change (Store.acc (40062%num) store=[::false]) in E40062.
 have N40061:=Get lo_module_0_stmt_24525 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 97 right;left;reflexivity).
 have [Q40061 E40061]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40061%num) _ N40061 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40061.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40061.
 rewrite E40062 in E40061.
 rewrite !zext0 in E40061.
 change (Store.acc (40061%num) store=[::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40061.
 have N39360:=Get lo_module_0_stmt_24526 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 98 right;left;reflexivity).
 have [Q39360 E39360]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39360%num) _ N39360 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39360.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39360.
 rewrite T40061 T39490 in E39360.
 rewrite E40061 in E39360.
 rewrite E39490 in E39360.
 change (Store.acc (39360%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39360.
 have N39357:=Get lo_module_0_stmt_25246 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 640 right;left;reflexivity).
 have [Q39357 E39357]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39357%num) _ N39357 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39357.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39357.
 rewrite T39360 T39359 in E39357.
 rewrite E17133 in E39357.
 rewrite !zext0 in E39357.
 rewrite E39360 in E39357.
 change (Store.acc (39357%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39357.
 have N39355:=Get lo_module_0_stmt_25247 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 641 right;left;reflexivity).
 have [Q39355 E39355]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39355%num) _ N39355 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39355.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39355.
 rewrite T39358 T39357 in E39355.
 rewrite E16207 in E39355.
 rewrite !zext0 in E39355.
 rewrite E39357 in E39355.
 change (Store.acc (39355%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39355.
 have N39353:=Get lo_module_0_stmt_25248 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 642 right;left;reflexivity).
 have [Q39353 E39353]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39353%num) _ N39353 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39353.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39353.
 rewrite T39356 T39355 in E39353.
 rewrite E15276 in E39353.
 rewrite !zext0 in E39353.
 rewrite E39355 in E39353.
 change (Store.acc (39353%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39353.
 have N39352:=Get lo_module_0_stmt_25249 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 643 right;left;reflexivity).
 have [Q39352 E39352]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39352%num) _ N39352 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39352.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39352.
 rewrite T39354 T39353 in E39352.
 rewrite E15269 in E39352.
 rewrite !zext0 in E39352.
 rewrite E39353 in E39352.
 change (Store.acc (39352%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39352.
 have N39351:=Get lo_module_0_stmt_25250 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 644 right;left;reflexivity).
 have [Q39351 E39351]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39351%num) _ N39351 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39351.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E39351.
 rewrite T39352 in E39351.
 rewrite Valid in E39351.
 rewrite !zext0 in E39351.
 rewrite E39352 in E39351.
 change (Store.acc (39351%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E39351.
 have N23896:=Get lo_module_0_stmt_25251 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 645 right;left;reflexivity).
 have [Q23896 E23896]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (23896%num) _ N23896 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E23896.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E23896.
 rewrite T39351 in E23896.
 rewrite E39351 in E23896.
 change (Store.acc (23896%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E23896.
 have N35941:=Get lo_module_0_stmt_29062 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 648 right;left;reflexivity).
 have [Q35941 E35941]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35941%num) _ N35941 Logic.eq_refl.
 change (Store.acc (35941%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 12) (extract 11 0 (Store.acc (23896%num) store))) in E35941.
 rewrite E23896 in E35941.
 change (Store.acc (35941%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E35941.
 have N35938:=Get lo_module_0_stmt_29069 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 655 right;left;reflexivity).
 have [Q35938 E35938]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35938%num) _ N35938 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35938.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35938.
 rewrite T35941 T35940 in E35938.
 rewrite E17133 in E35938.
 rewrite !zext0 in E35938.
 rewrite E35941 in E35938.
 change (Store.acc (35938%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E35938.
 have N35936:=Get lo_module_0_stmt_29070 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 656 right;left;reflexivity).
 have [Q35936 E35936]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35936%num) _ N35936 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35936.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35936.
 rewrite T35939 T35938 in E35936.
 rewrite E16207 in E35936.
 rewrite !zext0 in E35936.
 rewrite E35938 in E35936.
 change (Store.acc (35936%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E35936.
 have N35935:=Get lo_module_0_stmt_29071 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 657 right;left;reflexivity).
 have [Q35935 E35935]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35935%num) _ N35935 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35935.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35935.
 rewrite T35937 T35936 in E35935.
 rewrite E15276 in E35935.
 rewrite !zext0 in E35935.
 rewrite E35936 in E35935.
 change (Store.acc (35935%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E35935.
 have N35934:=Get lo_module_0_stmt_29072 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 658 right;left;reflexivity).
 have [Q35934 E35934]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (35934%num) _ N35934 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E35934.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E35934.
 rewrite T35935 in E35934.
 rewrite Valid in E35934.
 rewrite !zext0 in E35934.
 rewrite E35935 in E35934.
 change (Store.acc (35934%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E35934.
 have N15513:=Get lo_module_0_stmt_29073 ltac:(unfold NutProof.ReferenceMscratchCSRRWIAddressBindings.ReferenceMscratchCSRRWIAddressBindings.statements;do 659 right;left;reflexivity).
 have [Q15513 E15513]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15513%num) _ N15513 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15513.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15513.
 rewrite T35934 in E15513.
 rewrite E35934 in E15513.
 change (Store.acc (15513%num) store=[::true;false;false;false;false;false;false;false;true;true;false;false]) in E15513.
 exact E15513.
Qed.
Print Assumptions actual_csrrwi_address.
End ReferenceMisaCSRRWIAddress.
