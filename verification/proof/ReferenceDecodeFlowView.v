From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Membership
 ReferenceDecodeNodes ReferenceDecodeView ReferenceDecodeViewTypes ReferenceDecodeValueFlow
 ActualFlatEdgeView ReferenceOutputConditions.
Module FV := ActualFlatEdgeView.ActualFlatEdgeView.
Definition reference_decode_flow_indices : seq nat := [::19;20;21;22;23;24;25;26;27;28;29;30;31;32;33;34;35;36;37;38;39;40;41;42;43;44;45;46;47;48;49;50;51;52;53;54;55;56;209;210;211;212;57;58;59;60;61;3;4;5;6;7;8;9;213;214;215;216;217;218;219;220;62;63;64;65;66;67;68;69;70;71;72;73;74;75;76;77;186;187;188;189;190;191;192;193;194;195;196;197;198;199;200;201;202;203;78;79;80;81;82;83;84;85;86;87;88;221;222;223;224;225;89;90;91;92;93;94;95;96;97;98;99;100;101;102;103;104;105;106;107;108;109;110;111;112;113;114;115;116;117;118;119;120;121;204;205;206;10;11;12;13;14;15;16;17;18;122;123;124;125;126;127;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159;160;161;162;163;164;165;207;208;166;167;168;169;170;171;172;173;174;175;176;177;178;179;180;181;182;183;184;185].
Lemma reference_decode_flow_slice :
 map (nth (@Sskip VarOrder.T) reference_decode_statements) reference_decode_flow_indices = reference_decode_flow_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_decode_flow_bounds :
 all (fun i => i < size reference_decode_statements) reference_decode_flow_indices = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_decode_flow_member statement :
 List.In statement reference_decode_flow_nodes -> List.In statement reference_decode_statements.
Proof.
 rewrite <- reference_decode_flow_slice. apply selected_nth_member. move=> i Member.
 exact (DAN.all_list_member _ _ _ i reference_decode_flow_bounds Member).
Qed.
Theorem reference_decode_flow_in_view choices phase previous sample states
 (view:FV.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (FV.C.current_values (FV.view_state view)) = from_nat 32 3211443 ->
 forall identifier expected, List.In (identifier,expected) reference_decode_flow_targets ->
 Store.acc identifier (FV.C.current_values (FV.view_state view)) = [::expected].
Proof.
 move=> Instruction. apply (reference_decode_flow_values choices phase [::] (FV.view_types view)
 (FV.C.current_values (FV.view_state view))).
 - exact (reference_decode_view_instruction_type choices phase previous sample states view).
 - exact Instruction.
 - apply List.Forall_forall. move=> statement Member.
   have Equations := reference_decode_view_equations choices phase previous sample states view.
   have Actual := reference_decode_flow_member statement Member.
   exact (proj1 (List.Forall_forall _ _) Equations statement Actual).
Qed.
Theorem reference_output_guards_in_view choices phase previous sample states
 (view:FV.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (FV.C.current_values (FV.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (FV.C.current_values (FV.view_state view)) = [::true] ->
 forall identifier expected, List.In (identifier,expected) reference_output_guard_values ->
 Store.acc identifier (FV.C.current_values (FV.view_state view)) = [::expected].
Proof.
 move=> Instruction Valid identifier expected Member.
 change ((9772%num,true) = (identifier,expected) \/ List.In (identifier,expected) reference_decode_flow_targets) in Member.
 destruct Member as [Equal|Member].
 - inversion Equal; subst. exact Valid.
 - exact (reference_decode_flow_in_view choices phase previous sample states view Instruction identifier expected Member).
Qed.
Print Assumptions reference_decode_flow_in_view.
Print Assumptions reference_output_guards_in_view.
