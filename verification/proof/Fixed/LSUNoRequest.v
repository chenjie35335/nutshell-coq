(* Thin public facade: reuse the checked proof without exporting large helper-module copies. *)
From NutFixed Require Import LSUNoRequestSlim.
Module LSUNoRequest := LSUNoRequestSlim.LSUNoRequestSlim.
Print Assumptions LSUNoRequest.waiting.
