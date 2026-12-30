import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FunctionFieldExtension
import Gln.GaussianModel.RankTwo.BaseChange.Values.ApproximateIsomorphism

namespace RankTwoForms.Hybrid.MultiSurfaceFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter RankTwoForms.Values

variable {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] {I ι α : Type} [Countable I] {𝒰 : Ultrafilter I} [Finite ι] {R : Set Site} {ε Λ : ℝ} {m : ℕ} {f : SitedFieldEmbedding E k}

theorem Flat.exists_close [IsRich E] [Finite α] {y : α → I → k.Sub ι} {a : I → E.Sub Unit} (flat : Flat ε (ulim 𝒰 a)) (e : 0 < ε) (c : R.Countable)
    (o : ∀ b n, On R (y b n)) (r : ∀ n, On Rᶜ (a n) ∧ rk (ulim 𝒰 a) ≤ rk (a n)) (p : ∀ b, ∃ C, Presents ε (f.upow 𝒰 (ulim 𝒰 a)) C (ulim 𝒰 (y b)))
    (l : 9 < ε ^ 2 * (1 - rk (ulim 𝒰 a)) * m) :
    ∃ s ∈ tuples 𝒰 m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables f (4 * (4 * Nat.card ι + 3) * ε) (y · ∘ z) (y · ∘ z') := by
  have : NeZero m := ⟨fun e => by norm_num [e] at l⟩
  choose C p using p
  refine ⟨_, (flat.eventually (fun n => (r n).2) e l).and (Filter.eventually_all.2 fun b => eventually_forall ((p b).eventually flat.pos (lt_add_of_pos_right ε e))),
    fun z h z' h' => ?_⟩
  convert closeTables (v := (y · ∘ z)) (v' := (y · ∘ z')) h.1 h'.1 (by simp) (by positivity) c (fun _ => ⟨(r _).1, (r _).1⟩) (fun _ _ => ⟨o .., o ..⟩) h.2 h'.2 using 1
  ring

theorem IsFunctions.eventually_close [IsRich E] {F : SubField (FieldUltrapower 𝒰 E)} (S : IsFunctions F) [Finite α] {y : α → I → k.Sub ι} (h : ∀ b, fieldOver F f (ulim 𝒰 (y b))) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∃ s ∈ tuples 𝒰 m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables f ε (y · ∘ z) (y · ∘ z') := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 4 * (4 * Nat.card ι + 3) * δ = ε := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨R, a, c, o, r, flat, p⟩ := S.exists_flat_terms h d
  exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (pow_pos d 2) (sub_pos.2 flat.pos))).eventually_gt_atTop 9).mono fun _ => flat.exists_close d c o r p

variable (ι) in
theorem exists_close : ∃ C : ℝ, ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {k : Lin} [Tensor k] [Complete k] [IsRich k]
    {α : Type} [Finite α] {y : α → I → k.Sub ι} {N : k.Sub Unit} {A} {R : Set Site} {μ η : ℝ},
    letI M := udiag 𝒰 k N; letI c := (udiag 𝒰 k).range
    0 < η → 1 ≤ μ → 0 < exc M A → On Rᶜ N → On Rᶜ A → (∀ b, On R (ulim 𝒰 (y b))) → (∀ b, rk (ulim 𝒰 (y b)) + 1 = Nat.card ι) →
    (1 - η) * μ * exc M A ≤ rawHull c μ M A → (∀ b, rawHull c (2 * μ) (M.pow ι) (A.pow ι ⊔ ulim 𝒰 (y b)) ≤ (1 + η) * μ * exc M A) →
    ∀ m : ℕ, (μ / η) ^ 2 ≤ m → ∃ s ∈ tuples 𝒰 m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables (.id k) (C * η) (y · ∘ z) (y · ∘ z') := by
  refine ⟨4 * (4 * Nat.card ι + 3) * (42 * (Nat.card ι + 1)), fun {I _ 𝒰 k _ _ _ α _ y N A R μ η} e one pos oN oA oY r lo hi m l => ?_⟩
  have c0 := (Nat.card ι).cast_nonneg (α := ℝ)
  have : NeZero m := ⟨Nat.cast_ne_zero.1 (l.trans_lt' (by positivity)).ne'⟩
  by_cases! t : α → 1 / 6 < η
  · refine ⟨_, univ_mem, fun z _ z' _ R c => ?_⟩
    obtain ⟨Q, q, -, o⟩ := (rich_top (Ω := k)).1.exists_uniform (Fin m) c
    obtain ⟨Φ, φ, -, o'⟩ := (rich_top (Ω := k)).ample.exists_packing Unit c
    refine ⟨Q, Φ, by simpa using q, o, φ, o', fun b => ?_⟩
    grw [dist_eq_rk, ← t b, ← rk_nonneg (_ ⊓ _), rk_le_card]; nlinarith only [c0]
  obtain ⟨b, small⟩ := t
  have oM := (udiag 𝒰 k).on oN
  obtain ⟨U, u, oy⟩ := HasLim.exists_on fun p : α × I => y p.1 p.2
  have oU (b) := On.inter (oY b) (on_ultralimit (.of_forall fun n => oy (b, n)))
  have c := u.mono (Set.inter_subset_right (s := R))
  obtain ⟨B, -, oB, flat, ν, p⟩ := exists_flat c e small (by positivity) (SitedFieldEmbedding.range_self _ N) pos (by sites) (by sites) lo
    ((rawHull_le_pow (udiag 𝒰 k).rich_range (by positivity) (SitedFieldEmbedding.range_self _ N) oM oA (oY b) (r b)).trans (hi b))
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

end RankTwoForms.Hybrid.MultiSurfaceFunctions
