import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.RankOneConstant

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Maass
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X Z : L.Sub ι} {Y Y' N : L.Sub Unit} {θ v ε η : ℝ} {P : SubField L}

theorem Spectator.excess_mul_excess_down_le (s : Spectator P S Y' Y ε v) (o : On s.Tᶜ X) (o' : On s.c.newᶜ X) (z : On (S ∪ s.T ∪ s.c.new)ᶜ Z) (e : 0 ≤ ε) :
    exc Y Y' * (exc (s.down X) Z - Nat.card ι * ε) ≤ exc X (Z ⊔ Y'.pow ι) := by
  obtain ⟨y', _, k⟩ := s.on; have := s.disjoint; have pos := s.corank_pos₂; have m := exc_nonneg Y Y'
  have h₁ := s.c.excess_down_left_eq_div (s.on_part o') z
  rw [rk_bot, sub_zero, eq_div_iff s.pos.ne', ← down, Lin.Sub.pow_bot, sup_bot_eq, part, inf_right_idem] at h₁
  have h₂ := Multiply.pow_inf_mark (A := Z) (K := Y' ⊔ s.K) s.c.on_top (by sites) (by sites)
  rw [inf_comm _ s.N, s.inf_eq, Lin.Sub.pow_bot, bot_sup_eq] at h₂
  have h₃ : exc (s.down X) Z * rk s.N ≤ exc X (Z ⊔ Y'.pow ι) * (1 - rk s.K) := by
    grw [h₁, excess_mono₃ le_rfl (h₂.le.trans inf_le_left), inf_comm (s.N.pow ι), excess_inf_right_le, Lin.Sub.pow_sup, ← sup_assoc, ← sup_assoc,
      excess_sup_pow₂ (by sites) (by sites), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (a := Z)), add_zero]
  have h₄ : exc (s.down X) Z ≤ Nat.card ι := (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := s.down X)))
  have := exc_nonneg (s.down X) Z
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination h₃ + exc (s.down X) Z * s.rank + ε * exc Y Y' * (1 - rk s.K) * h₄

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {x : PrimePlace L}

theorem reductionRankModulo_left (X Z : L.Sub ι) (n : ℕ) : Q.reductionRankModulo x θ (X.left (Fin n)) (Z.left (Fin n)) = n * Q.reductionRankModulo x θ X Z := by
  induction n with
  | zero => simpa using (Q.reductionRankModulo_le_card x θ (X.left (Fin 0)) (Z.left _)).antisymm (by simp)
  | succ n ih =>
    let e : (ι × Fin n) ⊕ ι ≃ ι × Fin (n + 1) := ⟨Sum.elim (fun p => (p.1, p.2.succ)) (·, 0), fun p => Fin.cases (.inr p.1) (fun k => .inl (p.1, k)) p.2,
      by rintro (_ | _) <;> simp, fun ⟨_, k⟩ => by cases k using Fin.cases <;> simp⟩
    have (X : L.Sub ι) : X.left (Fin (n + 1)) = ((X.left (Fin n)).prod X).reindex e := by ext; simp [e, Fin.forall_fin_succ, and_comm]
    simp [this, ih, add_mul]

theorem reductionRankModulo_image (u : 0 < Q.unit x) (t : 0 < θ) (f : L.Map ι κ) (X Z : L.Sub ι) : Q.reductionRankModulo x θ (f.image X) (f.image Z) ≤
    Q.reductionRankModulo x θ X Z + (Q.loss x θ f.graph (Lin.Sub.ker .fst) + Q.loss x θ (X.comap .fst ⊓ f.graph) (Lin.Sub.ker .snd)) := by
  have all : f.graph ⊔ Lin.Sub.ker .fst = ⊤ := by
    rw [← Lin.Sub.comap_map]; ext y; simpa [Lin.Map.mem_graph] using ⟨Sum.elim (fun i => y (.inl i)) (f fun i => y (.inl i)), rfl, rfl⟩
  have le : Lin.Sub.ker .fst ≤ Z.comap (.fst : Mat (ι ⊕ κ) ι) := Lin.Sub.comap_mono _ bot_le
  have h := Q.reductionRankModulo_sup_le x θ f.graph (Lin.Sub.ker .fst) (Z.comap .fst)
  rw [all, Q.reductionRankModulo_of_ge _ _ u t le_top, Q.reductionRankModulo_of_le x θ le] at h
  have e : Q.reductionRankModulo x θ (X.comap (.fst : Mat (ι ⊕ κ) ι)) (Z.comap .fst) = Q.reductionRankModulo x θ X Z := by simp [Lin.Sub.comap_fst]
  grw [Lin.Map.image, Lin.Map.image, relImage, relImage, Q.reductionRankModulo_map_le, inf_comm (Z.comap _), Q.reductionRankModulo_inf_le, Q.reductionRankModulo_of_le x θ (inf_le_right (b := f.graph)),
    Q.reductionRankModulo_mono x θ (inf_le_left (b := f.graph)) le_rfl, e, loss.eq_1 Q x θ _ (Z.comap _), exc]
  linarith [rk_mono (le_top (a := f.graph ⊔ Z.comap .fst))]

theorem reductionRankModulo_down (c : Cancel S ⊥ N) (n : P N) (h : c.In P.toClass) (m : P X) (o : On c.newᶜ X) (l : X ≤ N.pow ι) (t : 0 < θ) (e : 0 < η) :
    ∀ᶠ x in Q.hugeFor P, ∀ Z, On (S ∪ c.new)ᶜ Z → Q.reductionRankModulo x θ X Z ≤ rk N * (Q.reductionRankModulo x θ (c.down X) Z + η) := by
  have g : P (c.along ι).graph := h.along
  filter_upwards [Q.eventually_unit, ((Q.tendsto_loss (Y := Lin.Sub.ker .fst) g (by in_class) t).add (Q.tendsto_loss (X := (c.down X).comap .fst ⊓ _) (Y := Lin.Sub.ker .snd)
    (P.inf (P.comap (h.down P.bot m)) g) (by in_class) t)).eventually_le_const ((add_zero 0).trans_lt e)] with x u loss Z z
  have range : (c.along ι).range = (N ⊓ c.Q).pow _ := by simpa using c.range_along (κ := ι)
  have image (X : L.Sub ι) : (c.along ι).image (c.down X) = (X ⊓ N.pow ι ⊓ c.Q.pow ι).left _ := by
    rw [Cancel.down, Lin.Map.image_preimage, range, Lin.Sub.pow_bot, sup_bot_eq, inf_assoc, ← Lin.Sub.pow_inf, left_inf, pow_left, inf_comm]
  have := reductionRankModulo_image Q u t (c.along ι) (c.down X) (c.down Z)
  grw [image, image, c.down_off z, loss, reductionRankModulo_left, inf_of_le_left l, inf_le_left (a := Z), Q.reductionRankModulo_inf_pow x θ o (by sites) c.on_Q] at this
  have scale := c.scale; rw [rk_bot] at scale; have := rk_nonneg N
  linear_combination rk N * ‹_ ≤ _ + η› - Q.reductionRankModulo x θ X Z * scale

theorem Spectator.reductionRankModulo_down (s : Spectator P S Y' Y ε v) (o : On s.Tᶜ X) (o' : On s.c.newᶜ X) (m : P X) (l : X ≤ Y.pow ι) (t : 0 < θ) (e : 0 < η) :
    ∀ᶠ x in Q.hugeFor P, ∀ Z, On (S ∪ s.T ∪ s.c.new)ᶜ Z →
      Q.reductionRankModulo x θ X (Z ⊔ Y'.pow ι) ≤ exc Y Y' * (Q.reductionRankModulo x θ (s.down X) Z + Nat.card ι * ε + 2 * η) := by
  have n : P s.N := s.constants_le s.neutral
  have mem : P (s.part X) := P.inf (P.sup m (P.pow s.mem)) (P.pow n)
  filter_upwards [Thick.reductionRankModulo_down Q s.c n (s.c_in.mono s.constants_le) mem (s.on_part o') inf_le_right t e,
    (Q.tendsto_loss mem (P.pow s.mem) t).eventually_le_const (mul_pos s.pos e)] with x h loss Z z
  obtain ⟨y', _, k⟩ := s.on; have := s.disjoint
  have near : exc (X ⊔ s.K.pow ι) (s.part X ⊔ (Y' ⊔ s.K).pow ι) ≤ Nat.card ι * (exc Y Y' * (1 - rk s.K) - rk s.N) := by
    grw [part, inf_sup_assoc_of_le _ le_sup_right, excess_inf_le₂, excess_eq_zero₂.2 (sup_le_sup_left (pow_mono le_sup_right) X), l, ← Lin.Sub.pow_sup, ← Lin.Sub.pow_sup,
      excess_pow, excess_of_ge₂ s.sup_le, s.rk_sup, ← s.rk_layer]
    linarith
  have main := reductionRankModulo_le_add_rankModulo Q x θ (X ⊔ s.K.pow ι) (s.part X) Z ((Y' ⊔ s.K).pow ι)
  grw [Q.reductionRankModulo_mono x θ (X := s.part X) le_rfl (le_sup_left (a := Z)), h Z z, near, loss, Lin.Sub.pow_sup, ← sup_assoc, Q.reductionRankModulo_sup_pow x θ o (by sites) k, ← down] at main
  have := Q.reductionRankModulo_nonneg x θ (s.down X) Z
  refine le_of_mul_le_mul_left ?_ s.corank_pos₂
  linear_combination main + (Nat.card ι : ℝ) * s.rank + (Q.reductionRankModulo x θ (s.down X) Z + 2 * η) * s.rk_le

end RankTwoForms.Heights.Thick
