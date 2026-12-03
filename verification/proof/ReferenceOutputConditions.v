From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPath LoSelectedPathFacts ReferenceADDOutputPath.
Definition reference_output_guard_values : seq (VarOrder.T * bool) := [::(9772%num,true);(15276%num,false);(16207%num,false);(17133%num,false);(18066%num,false);(18992%num,false);(19917%num,false);(22386%num,false);(22472%num,false);(22568%num,false);(22654%num,false);(22754%num,false);(22838%num,false);(22919%num,false);(23013%num,false);(23094%num,false);(23191%num,false);(23269%num,false);(23352%num,false);(23433%num,false);(23511%num,false);(23665%num,false);(23817%num,false);(24204%num,false);(24778%num,false);(25100%num,false);(25246%num,false);(25391%num,false);(25536%num,false);(25679%num,false);(25755%num,false);(25830%num,false);(25944%num,false);(26061%num,false);(26176%num,false);(26257%num,false);(26383%num,false);(26510%num,false);(26604%num,false);(26790%num,false);(26816%num,false);(27167%num,false);(27790%num,false);(28347%num,false);(28704%num,false);(29060%num,false);(29145%num,false);(29230%num,false);(29314%num,false);(29398%num,false);(29483%num,false);(29563%num,false);(29641%num,false);(29719%num,false);(29801%num,false);(29881%num,false);(29962%num,false);(30039%num,false);(30114%num,false);(30189%num,false);(31021%num,false);(31377%num,false);(31682%num,false);(32041%num,false);(32400%num,false);(32893%num,false);(33018%num,false);(33131%num,false);(33211%num,false);(33289%num,false);(33367%num,false);(33445%num,false);(33522%num,false);(33599%num,false);(33676%num,false);(33754%num,false);(33834%num,true)].
Theorem reference_output_conditions_from_values choices phase path te store :
 (forall identifier expected, List.In (identifier,expected) reference_output_guard_values -> Store.acc identifier store = [::expected]) ->
 TE.vtyp (15936%num) te = Fuint 5 -> Store.acc (15936%num) store = from_nat 5 1 ->
 List.Forall (selected_edge_condition choices phase path te store) reference_add_output_edges.
Proof.
 move=> Guards RDType RDValue.
 apply List.Forall_forall. move=> edge Member.
 cbn [reference_add_output_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: try (apply f_equal; apply Guards; unfold reference_output_guard_values; repeat (first [left; reflexivity | right])).
 rewrite RDType RDValue. reflexivity.
Qed.
Print Assumptions reference_output_conditions_from_values.
