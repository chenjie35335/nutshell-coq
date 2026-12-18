From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ValueFlowCertificates.
Module ValueFlowBitTargets.
Definition check_nonzero_bit guard target index (result:option(TE.env*Store.t)) :=
 match result with
 | Some(table,values)=>match TE.find guard table,TE.find target table with
   | Some _,Some _ => is_zero(Store.acc guard values) || nth false(Store.acc target values)index
   | _,_=>false end
 | None=>false end.
Theorem checked_nonzero_bit_sound fields statements guard target index choices phase path actual_types actual_store :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts actual_types actual_store fields ->
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path actual_types actual_store)statements ->
 check_nonzero_bit guard target index(ValueFlowCertificates.ValueFlowCertificates.run_value_flow fields statements)=true ->
 is_zero(Store.acc guard actual_store)=false -> nth false(Store.acc target actual_store)index=true.
Proof.
 move=> Frontiers Equations Check.
 unfold ValueFlowCertificates.ValueFlowCertificates.run_value_flow in Check.
 case Seed:(ValueFlowCertificates.ValueFlowCertificates.frontier_tables fields)=>[table values]in Check.
 case Run:(ValueFlowCertificates.ValueFlowCertificates.propagate_node_values statements table values)
 =>[[final_types final_values]|]in Check; last discriminate.
 have Initial:=ValueFlowCertificates.ValueFlowCertificates.frontier_tables_agree fields actual_types actual_store Frontiers.
 rewrite Seed in Initial. cbn in Initial.
 have[Types Values]:=ValueFlowCertificates.ValueFlowCertificates.propagated_values_agree statements choices phase path
 actual_types actual_store Equations table values final_types final_values Initial Run.
 cbn[check_nonzero_bit]in Check.
 case Guard:(TE.find guard final_types)=>[guard_type|]in Check; last discriminate.
 case Target:(TE.find target final_types)=>[target_type|]in Check; last discriminate.
 move=> Live. rewrite(Values guard guard_type Guard)in Live.
 rewrite(Values target target_type Target).
 move/orP:Check=>[Empty|Bit]; last exact Bit.
 rewrite Empty in Live. discriminate Live.
Qed.
Print Assumptions checked_nonzero_bit_sound.
End ValueFlowBitTargets.
