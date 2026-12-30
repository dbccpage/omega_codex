import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.GradedModules

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {m D d : κ → ℕ} (E : Graded sec (m + D))

abbrev drop : Graded sec D where
  L := E.L
  top a := E.top (m + a)
  bot a := E.bot (m + a)
  bot_le _ := E.bot_le _
  act a b := E.act (m + a) (m + b)
  act_top e l := E.act_top (by rw [add_assoc, e]) (by gcongr)
  act_bot e l := E.act_bot (by rw [add_assoc, e]) (by gcongr)
  act_one l := E.act_one (by gcongr)
  act_add e l := E.act_add (by rw [add_assoc, e]) (by gcongr)
  act_mul e f l := E.act_mul (by rw [add_assoc, e]) (by rw [add_assoc, f]) (by gcongr)

variable {E}

abbrev Sub.drop (A : E.Sub) : E.drop.Sub :=
  ⟨fun a => A.obj (m + a), fun _ => A.bot_le _, fun _ => A.le_top _, fun e l => A.act_mem (by rw [add_assoc, e]) (by gcongr)⟩

theorem Kills.drop {s} (h : E.Kills d s) : E.drop.Kills d s := fun a l => by
  simpa only [KillsAt, add_assoc] using h (m + a) (by grw [add_assoc, l])

theorem Regular.drop [DecidableEq κ] {n : κ → ℕ} {s : ∀ j, Fin (n j) → S} {ε} (h : E.Regular s ε) : E.drop.Regular s ε := fun j a l => by
  simpa only [defect, chains, koszul, add_assoc] using h j (m + a) (by grw [add_assoc, l])

end SteinbergRankThree.Picard.Graded
