import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField.Hall

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {T R : Set Site} {r ε : ℝ}

theorem Hall.top_le_old_const : ⊤ ≤ old (Data.const : SubField K) := fun _ _ X _ => const_compatibility X

theorem exists_hall_matrix_len (κ : Type) [Finite κ] (cR : R.Countable) (hi : r ≤ Nat.card κ) (e : 0 < ε) (lo : 0 ≤ r := by positivity) :
    ∃ G : K.Sub κ, Data.const G ∧ On Rᶜ G ∧ rk G = r ∧ ∀ {ι : Type} [Finite ι] {X Z : K.Mod ι} {J : K.Mod (ι × κ)}, X ≲ Z → Z.left κ ≤ J →
      Apart X (sub G) → Apart Z (sub G) → Apart J (sub G) → ∃ Y ≤ X, X ≲ Y ∧ (∀ U, Lies U X → Lies U J → Lies U Y) ∧
        r * len X Y + len (Y.left κ) J ≤ len (X.tens (sub G)) J + ε * len X Z := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Nat.card κ)
  obtain ⟨G, Q, cQ, dQ, k, o, rG, h⟩ := (good (K := K) const_isRich top_le_old_const lo hi Set.countable_empty d).exact (const_isRich (K := K)) hi Set.countable_empty .univ (.inr rfl) cR
  refine ⟨G, k, by sites, rG, fun {ι _ X Z J} w l _ _ _ => ?_⟩
  obtain ⟨Y, i, v, y, eq⟩ := exists_hallLen'_eq (S := ball 0) (X := X) (J := J) r (by simpa using w.left.trans_le l) Set.countable_empty (by simp) (by simp)
  refine ⟨Y, i, v, by simpa using y, ?_⟩
  obtain ⟨S, s, oG⟩ : Apart (X.prod (Z.prod J)) (sub G) := by sites
  obtain ⟨U, u, cU, s⟩ := Lies.exists_countable s
  obtain ⟨g, fix, off⟩ := exists_copy (S := Q \ U) (cQ.mono Set.sdiff_subset) cU cQ Set.disjoint_sdiff_left
  have x := Lies.compl (Lies.image (X := X) (by sites) g) off; have z := Lies.compl (Lies.image (X := Z) (by sites) g) off
  have j := Lies.compl (Lies.image (X := J) (by sites) g) off
  obtain ⟨θ, p, kills⟩ := (Within.rfl.inf w).exists_pos
  have := h ⟨ι, PUnit, fun _ => .plain (.id K) ∅, fun _ => ⟨move g X, move g (X ⊓ Z), move g J, θ, 0, hallLen' ∅ (ball 0) r X J⟩⟩ trivial ⟨⟩ neutral_const
    (Set.disjoint_empty _) (by simp [Frame.plain]) ⟨(move g).mono inf_le_left, by simpa using (move g).mono kills,
    by simpa using (move g).mono ((left_mono (inf_le_right (a := X))).trans l), p.le, le_rfl, fun Y i v _ => by
      dsimp only at *
      refine (hallLen'_le (Y := move g⁻¹ Y) _ r J (by simpa using (move g⁻¹).mono i) (by simpa using v.move g⁻¹) (by simp)).trans_eq ?_
      rw [← len_move g X, ← len_move g _ J]; simp, by simpa using x, by simpa using Class.inf _ x z, j⟩
  change _ ≤ len (tens _ (sub G)) _ + _ + _ at this
  dsimp only at this
  rw [← eq, len_move, len_inf, show (move g X).tens (sub G) = move g (X.tens (sub G)) by simp [tens, On.fixed (X := G) (by sites) fix], len_move,
    product_ball, twist_zero] at this
  linarith [mul_le_mul_of_nonneg_right small.le (len_nonneg X Z)]

theorem exists_generalFor {ι μ : α → Type} [∀ a, Finite (ι a)] [∀ a, Finite (μ a)] {S : K.Mod κ} (Ψ : ∀ a, K.Sub (μ a ⊕ ι a × κ)) (cT : T.Countable)
    (cR : R.Countable) (hi : r ≤ rk (span S)) (e : 0 < ε) (s : Lies T S := by sites) (b : S ≲ ball 0 := by within) (lo : 0 ≤ r := by positivity) :
    ∃ (G : K.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ On (T ∪ Q) G ∧ G ≤ span S ∧ rk G = r ∧ ∀ a, GeneralFor T Q S G ε (Ψ a) := by
  obtain ⟨C, T₁, c₁, d₁, -, oC, -, -, rC⟩ := exists_larger (E := K) (κ := κ) (r := Nat.card κ - rk (span S)) rich_top trivial trivial (bot_le (a := ⊤))
    (by simp [rk_bot, rk_le_card]) (by simp) cT (cT.union cR) (Class.bot _) (Class.top _)
  obtain ⟨B, T₂, c₂, -, d₂, oB⟩ := exists_basis_fresh (E := (⊤ : K.Sub κ)) (M := S.prod (lat C)) (by simp [freeRk_eq S, rC]) (cT.union c₁) (cT.union cR) (by sites) (by sites)
  have inj : B.rel ⊓ ker .fst = ⊥ := by
    have := rk_map_fst_add B.rel
    rw [B.iso.slack, core_eq_bot, rk_bot] at this
    exact rk_eq_zero.1 (by linarith [rk_exact .fst B.rel])
  have im : B.rel.map (Mat.fst.comp .snd) = span S := by rw [← Lin.Sub.map_map, B.iso.target]; simp
  have onto : (sub B.rel ⊓ (ball 0).comap .fst).map (Mat.fst.comp .snd) = S := by rw [← Lin.Sub.map_map, inf_comm, ← relImage, B.image]; simp
  obtain ⟨G, Q, cQ, dQ, -, oG, l, rG, h⟩ := exists_general (K := K) const_isRich top_le_old_const le_top _ trivial inj B.source (by sites) (by sites) cT (c₁.union c₂) cR lo
    (im.symm ▸ hi) e Ψ
  exact ⟨G, Q, cQ, dQ, oG, im ▸ l, rG, fun a => (congrArg (GeneralFor T Q · G ε (Ψ a)) onto).mp (h _ a neutral_const)⟩

theorem exists_hall_family' {ι : α → Type} [∀ a, Finite (ι a)] {S : K.Mod κ} {X : ∀ a, K.Mod (ι a)} {J : ∀ a, K.Mod (ι a × κ)} (w : ∀ a, X a ⊡ S ≲ J a)
    (cT : T.Countable) (cR : R.Countable) (hi : r ≤ rk (span S)) (e : 0 < ε) (s : Lies T S := by sites) (x : ∀ a, Lies Tᶜ (X a) := by sites)
    (b : S ≲ ball 0 := by within) (lo : 0 ≤ r := by positivity) : ∃ (G : K.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ On (T ∪ Q) G ∧
      G ≤ span S ∧ rk G = r ∧ ∀ a, Lies Qᶜ (X a) ∧ Lies Qᶜ (J a) ∧ hallLen' T S r (X a) (J a) ≤ len (X a ⊡ (S ⊓ sub G)) (J a) + ε := by
  obtain ⟨U, cU, xU⟩ := exists_lies_family X; obtain ⟨V, cV, jV⟩ := exists_lies_family J
  choose θ pos kills using fun a => (w a).exists_pos; choose Ψ j using fun a => exists_image (J a)
  obtain ⟨Θ, big⟩ := Finite.exists_le θ; obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e Θ
  obtain ⟨G, Q, cQ, dQ, oG, l, rfl, h⟩ := exists_generalFor Ψ cT (cR.union (cU.union cV)) hi d
  refine ⟨G, Q, cQ, by sites, oG, l, rfl, fun a => ⟨by sites, by sites,
    (h a _ _ _ _ ⊤ (by sites) (by sites) (j a) (pos a).le (kills a) (by sites) (by sites) (by simp) (by simp)).trans ?_⟩⟩
  simp; linarith [mul_le_mul_of_nonneg_left (big a) d.le]

variable {S : K.Mod Unit}

theorem exists_hall_family {ι : α → Type} [∀ a, Finite (ι a)] {X J : ∀ a, K.Mod (ι a)} (w : ∀ a, S • X a ≲ J a) (cT : T.Countable) (cR : R.Countable)
    (hi : r ≤ rk (span S)) (e : 0 < ε) (s : Lies T S := by sites) (x : ∀ a, Lies Tᶜ (X a) := by sites) (b : S ≲ ball 0 := by within)
    (lo : 0 ≤ r := by positivity) : ∃ G Q, IsSection T Q S G r ∧ Disjoint R Q ∧
      ∀ a, Lies Qᶜ (X a) ∧ Lies Qᶜ (J a) ∧ hallLen T S r (X a) (J a) ≤ len (G • X a) (J a) + ε := by
  obtain ⟨V, cV, j⟩ := exists_lies_family J
  obtain ⟨G, Q, c, d, o, l, k, h⟩ := exists_hall_family' (fun a => within_unit (w a)) cT (cR.union cV) hi e s x b lo
  refine ⟨S ⊓ sub G, Q, ⟨c, by sites, by sites, inf_le_left, by simp [l], by simp [l, k]⟩, by sites, fun a => ?_⟩
  obtain ⟨p, -, h⟩ := h a
  exact ⟨p, by sites, by rwa [len_product_unit ((smul_le_left inf_le_left).trans_within (w a))] at h⟩

theorem IsPencil.exists_hall {X J : K.Mod ι} (p : IsPencil T S X J) (cR : R.Countable) (hi : r ≤ rk (span S)) (e : 0 < ε) (b : S ≲ ball 0 := by within)
    (lo : 0 ≤ r := by positivity) : ∃ G Q Y, IsSection T Q S G r ∧ Disjoint R Q ∧ Lies Qᶜ X ∧ Lies Qᶜ J ∧ IsHallMin T S r X J Y ∧
      r * len X Y + len (S • Y) J ≤ len (G • X) J + ε ∧ len (S • Y) (G • Y ⊔ J) ≤ ε := by
  obtain ⟨G, Q, g, d, h⟩ := exists_hall_family (α := Unit) (fun _ => p.within) p.countable cR hi e p.on_sites fun _ => p.off
  obtain ⟨x, j, h⟩ := h (); obtain ⟨Y, y⟩ := p.exists_isHallMin r
  exact ⟨G, Q, Y, g, d, x, j, y, y.eq.trans_le h, y.len_le_of_general g.le g.rk_eq.le h g.on_sites⟩

end RankTwoForms.ValuedField
