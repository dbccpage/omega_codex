import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.HammingFactors
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.Basic

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass

variable {K L : Ground} {T : ℕ → Set Site} {S V : Set Site} {I : Finset ℕ} {Y C H : ℕ → (Fun K.k).Sub Unit} {N A R : (Fun K.k).Sub Unit} {Λ : ℝ} {m q r s : ℕ}

theorem hamming_factors_eq {O : Origin₃ K} {B : Ball} {T : Set Site} {g : ℕ → Perm Site} {Y} (z : Centre K L) (c : Copies S T g) (y : On T Y) (e : sys ⊤ Y = O.prod B.members) (m : ℕ) :
    subsystemClassMk (Fun.const _ (z.value (atLeast (range m) (fun i => perm (g i) Y) ⌈B.radius * m⌉₊))) ⊤ (Fun.map z.emb ((range m).sup fun i => perm (g i) Y)) = O.ham z B m := by
  have f : K.S.V.field Y := (Sys.over_sys.1 (e ▸ Taylor.over_prod₃ O _)).2.1
  rw [Origin₃.ham, ← e, z.vanishing_sys (Class.top _) f, emb_atLeast _ (by simpa)]
  simpa [z.value.map_perm _ f] using (hamming_top c ((Fun.const _).on (z.value.on f y)) ((Fun.map z.emb).on y) m _).symm

end RankTwoForms.Binomial
