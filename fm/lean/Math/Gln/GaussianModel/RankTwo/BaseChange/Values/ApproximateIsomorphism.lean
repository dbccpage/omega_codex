import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField
import Gln.GaussianModel.RankTwo.BaseChange.Values.Tables

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Values

variable {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] {ι α : Type} [Finite ι] {R : Set Site} {ε Λ : ℝ} {m : ℕ} {f : SitedFieldEmbedding E k}

theorem Fun.Flat.exists_close [IsRich E] [Finite α] {y : α → ℕ → k.Sub ι} {a : ℕ → E.Sub Unit} (flat : Flat ε (ulim _ a)) (e : 0 < ε) (c : R.Countable)
    (o : ∀ b n, On R (y b n)) (r : ∀ n, On Rᶜ (a n) ∧ rk (ulim (hyperfilter ℕ) a) ≤ rk (a n)) (p : ∀ b, ∃ C, Presents ε (Fun.map f (ulim _ a)) C (ulim _ (y b)))
    (l : 9 < ε ^ 2 * (1 - rk (ulim (hyperfilter ℕ) a)) * m) :
    ∃ s ∈ tuples m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables f (4 * (4 * Nat.card ι + 3) * ε) (y · ∘ z) (y · ∘ z') := by
  have : NeZero m := ⟨fun e => by norm_num [e] at l⟩
  choose C p using p
  refine ⟨_, (flat.eventually (fun n => (r n).2) e l).and (Filter.eventually_all.2 fun b => eventually_forall ((p b).eventually flat.pos (lt_add_of_pos_right ε e))),
    fun z h z' h' => ?_⟩
  convert closeTables (v := (y · ∘ z)) (v' := (y · ∘ z')) h.1 h'.1 (by simp) (by positivity) c (fun _ => ⟨(r _).1, (r _).1⟩) (fun _ _ => ⟨o .., o ..⟩) h.2 h'.2 using 1
  ring

theorem Surf.eventually_close (S : Surf E) [Finite α] {y : α → ℕ → k.Sub ι} (h : ∀ b, S.fieldOver f (ulim _ (y b))) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∃ s ∈ Fun.tuples m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables f ε (y · ∘ z) (y · ∘ z') := by
  have := S.isRich_of_surface
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 4 * (4 * Nat.card ι + 3) * δ = ε := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨R, a, c, o, r, flat, p⟩ := S.exists_flat_terms h d
  exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (pow_pos d 2) (sub_pos.2 flat.pos))).eventually_gt_atTop 9).mono fun _ => flat.exists_close d c o r p

theorem Values.rawHull_le_pow {F : SubField k} {N A : k.Sub Unit} {Y : k.Sub ι} (h : F.Rich) (l : 0 ≤ Λ) (n : F N) (oN : On Rᶜ N) (oA : On Rᶜ A) (oY : On R Y)
    (r : rk Y + 1 = Nat.card ι) : rawHull F Λ N A ≤ rawHull F Λ (N.pow ι) (A.pow ι ⊔ Y) := le_rawHull fun Z z => by
  have p : (0 : ℝ) < Nat.card ι := by linarith [rk_nonneg Y]
  have : Nonempty ι := (Nat.card_pos_iff.1 (mod_cast p)).1
  obtain ⟨U, u, ⟨uN, uA⟩, uY, uZ⟩ := Site.exists_large (((eventually_on N).and (eventually_on A)).and ((eventually_on Y).and (eventually_on Z)))
  obtain ⟨Φ, φ, m, o⟩ := h.ample.exists_packing ι u
  have := (le_unnormalisedHull_inf_sup (S := Rᶜ ∩ U) (B := pack Φ Y) h l n F.top (On.inter oN uN) (On.inter oA uA) (by simp) (Class.pack _ (by sites) (by sites))).trans
    (rawHull_le l (F.toClass.pack m z))
  have a := φ.excess_pack_eq_div_card (X := N.pow ι) (X' := Z) (by sites) (by sites)
  have b := φ.excess_pack_eq_div_card (X := Z) (X' := A.pow ι ⊔ Y) (by sites) (by sites)
  rw [φ.packs.pack_sup (Indep.base (by sites)) (Indep.base (by sites))] at b
  rw [φ.packs.pack_pow (by sites), pow_unit] at a b
  rw [inf_top_eq, a, b, excess_of_ge₂ le_top, φ.rk_pack (by sites), eq_sub_of_add_eq r] at this
  simp only [rk_top, Nat.card_unique, Nat.cast_one] at this
  field_simp at this
  linarith

variable (ι) in
theorem Fun.exists_close : ∃ C : ℝ, ∀ {k : Lin} [Tensor k] [Complete k] [IsRich k] {α : Type} [Finite α] {y : α → ℕ → k.Sub ι} {N : k.Sub Unit} {A} {R : Set Site} {μ η : ℝ},
    letI M := Fun.const k N; letI c := (Fun.const k).range
    0 < η → 1 ≤ μ → 0 < exc M A → On Rᶜ N → On Rᶜ A → (∀ b, On R (ulim (hyperfilter ℕ) (y b))) → (∀ b, rk (ulim (hyperfilter ℕ) (y b)) + 1 = Nat.card ι) →
    (1 - η) * μ * exc M A ≤ rawHull c μ M A → (∀ b, rawHull c (2 * μ) (M.pow ι) (A.pow ι ⊔ ulim _ (y b)) ≤ (1 + η) * μ * exc M A) →
    ∀ m : ℕ, (μ / η) ^ 2 ≤ m → ∃ s ∈ Fun.tuples m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables (.id k) (C * η) (y · ∘ z) (y · ∘ z') := by
  refine ⟨4 * (4 * Nat.card ι + 3) * (42 * (Nat.card ι + 1)), fun {k _ _ _ α _ y N A R μ η} e one pos oN oA oY r lo hi m l => ?_⟩
  have c0 := (Nat.card ι).cast_nonneg (α := ℝ)
  have : NeZero m := ⟨Nat.cast_ne_zero.1 (l.trans_lt' (by positivity)).ne'⟩
  by_cases! t : α → 1 / 6 < η
  · refine ⟨_, univ_mem, fun z _ z' _ R c => ?_⟩
    obtain ⟨Q, q, -, o⟩ := (rich_top (Ω := k)).1.exists_uniform (Fin m) c
    obtain ⟨Φ, φ, -, o'⟩ := (rich_top (Ω := k)).ample.exists_packing Unit c
    refine ⟨Q, Φ, by simpa using q, o, φ, o', fun b => ?_⟩
    grw [dist_eq_rk, ← t b, ← rk_nonneg (_ ⊓ _), rk_le_card]; nlinarith only [c0]
  obtain ⟨b, small⟩ := t
  have oM := (const k).on oN
  obtain ⟨U, u, oy⟩ := HasLim.exists_on fun p : α × ℕ => y p.1 p.2
  have oU (b) := On.inter (oY b) (on_ultralimit (.of_forall fun n => oy (b, n)))
  have c := u.mono (Set.inter_subset_right (s := R))
  obtain ⟨B, -, oB, flat, ν, p⟩ := exists_flat c e small (by positivity) (SitedFieldEmbedding.range_self _ N) pos (by sites) (by sites) lo
    ((rawHull_le_pow (const k).rich_range (by positivity) (SitedFieldEmbedding.range_self _ N) oM oA (oY b) (r b)).trans (hi b))
  obtain ⟨g, T, f, -, -, d, o⟩ := exists_perm_fresh c u B
  obtain ⟨a, eq, h⟩ := exists_terms u (On.mono (On.inter o (off_perm oB f)) (by sites))
  have le : 8 * η ≤ 42 * (Nat.card ι + 1) * η := by gcongr; linarith
  rw [mul_assoc _ (42 * _ : ℝ)]
  refine Flat.exists_close (a := a) (eq ▸ (flat.perm g).mono le) (by positivity) u (fun b n => oy (b, n)) (eq ▸ h) (fun b => ?_) ?_
  · obtain ⟨C, p⟩ := p (oU b) (by rw [← r b, add_sub_cancel_left]; exact hi b)
    exact ⟨perm g C, by rw [eq]; simpa [On.fixed (oU b) f] using p.perm g⟩
  · have := sub_pos.2 flat.pos
    grw [eq, Emb.rk_eq, ← le, ← l]
    field_simp
    nlinarith only [ν, one]

end RankTwoForms
