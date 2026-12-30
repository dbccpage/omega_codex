import Gln.GaussianModel.RankTwo.Planes.Shadows.HeightAndReductions
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Lin.Sub Finset Filter Topology
variable {L K : Lin} [World L] [Ranked K] {κ B : Type} [Finite κ] {S R : Set Site} {I : L.Sub κ} {φ : Spec L K} {z : ℝ} {Z : K.Sub Unit}

def score (z : ℝ) (I : K.Sub κ) (X : K.Sub Unit) : ℝ := rk (I ⊓ X.pow κ) / z

theorem supermodular_penalizedRank (p : 0 < z) (I : K.Sub κ) : Supermodular (score z I) 0 (Nat.card κ / z) where
  bot := by simp [score]
  add_le X Y := by
    simp only [score, ← add_div]; rw [← rk_sup_add_inf, ← inf_inf_distrib_left, ← pow_inf]; gcongr
    exact sup_le (by gcongr; simp) (by gcongr; simp)
  ge l := by rw [zero_mul, sub_nonneg]; unfold score; gcongr
  le {X Y} l := by
    simp only [score, ← sub_div, div_mul_eq_mul_div]; gcongr ?_ / _
    simpa [inf_comm, mul_sub] using rectangle (show X.pow κ ≤ Y.pow κ by gcongr) (le_top (a := I))

theorem functional_le_add_error (p : 0 < z) (I I' : K.Sub κ) (X) : score z I X ≤ score z I' X + exc I I' / z := by
  simp only [score, ← add_div]; gcongr; grw [← excess_inf_right_le I I' (X.pow κ)]; exact rk_le_rk_add_excess ..

def Gen (φ : Spec L K) (S : Set Site) (Z : K.Sub Unit) : Prop :=
  ∀ P : K.Sub Unit → Prop, IsLat P → IsClosed {Z | P Z} → (∀ X, On S X → P (φ X)) → P Z

theorem isLat_gen : IsLat (Gen φ S) :=
  ⟨fun _ p _ _ => p.bot, fun _ p _ _ => p.top, fun x y _ p c h => p.inf (x _ p c h) (y _ p c h), fun x y _ p c h => p.sup (x _ p c h) (y _ p c h)⟩

theorem closed_gen : IsClosed {Z | Gen φ S Z} := isClosed_of_closure_subset fun _ m _ p c h => c.closure_subset_iff.2 (fun Z (z : Gen φ S Z) => z _ p c h) m

theorem gen_of_on {X} (o : On S X) : Gen φ S (φ X) := fun _ _ _ h => h X o

theorem Gen.span (h : Gen φ S Z) : Span φ S Z := h _ (isLat_class _) (closed_span _) fun _ => span_of_on

theorem IsLiouvilleReduction.rk_inf_pack (h : IsLiouvilleReduction φ) {Φ : L.Sub (κ ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) (c : R.Countable) (o : On Rᶜ Φ) (i : On R I)
    (l : S ⊆ R) (g : Gen φ S Z) : (Nat.card κ : ℝ)⁻¹ * rk (φ I ⊓ Z.pow κ) ≤ rk (φ (pack Φ I) ⊓ Z) := by
  have p' : IsPacking (φ Φ) := ⟨⟨_, by rw [← h.map_eq _ n, p.packs.map_fst, Lax.map_pow]⟩, by rw [← h.map_eq _ n, p.target, Lax.map_top],
    by simpa [p.functional] using (h.inf_comap .fst n Neutral.bot).symm, by simpa [p.injective] using (h.inf_comap .snd n Neutral.bot).symm⟩
  have q := p'.packs
  have u (Y) : unpack (φ Φ) (φ Y) ≤ φ (unpack Φ Y) := by
    rw [unpack, ← Reduction.Keeps.inf_comap (by simp [Reduction.Keeps, ← h.map_eq _ n]) (by simp [p.target])]; exact φ.map_le ..
  have v (X) : unpack (φ Φ) (φ (pack Φ X)) ≤ φ X := (u _).trans (φ.mono (p.packs.gc.l_u_le X))
  have w : unpack (φ Φ) Z ≤ Z.pow κ := g (fun Z => unpack (φ Φ) Z ≤ Z.pow κ)
    ⟨by simp [q.unpack_bot], by simp, fun x y => by rw [q.unpack_inf, pow_inf]; exact inf_le_inf x y,
      fun x y => by rw [q.unpack_sup, pow_sup]; exact sup_le_sup x y⟩ (isClosed_le (by fun_prop) (by fun_prop))
    fun X x => by simpa [p.packs.pack_pow (On.indep_compl (On.mono x l) o).symm] using v (X.pow κ)
  have t (Y) : unpack (φ Φ) Y ≤ (φ (packBase Φ)).pow κ := (unpack_mono le_top).trans (by simpa [p.packs.unpack_top] using u ⊤)
  have k := (rk_mono (le_inf ((q.unpack_sup ..).trans_le (sup_le_sup (v I) w)) (t _))).trans
    (h.rk_inf_pow_le c (Class.sup _ (span_of_on i) (Class.pow _ (span_mono g.span l))) (Neutral.packBase n) (Class.packBase _ o))
  have := p.nonempty
  rw [q.rk_unpack, p.rk_base, eq_sub_of_add_eq (rk_sup_add_inf _ Z), eq_sub_of_add_eq (rk_sup_add_inf (φ I) _), Spec.rk_eq, Spec.rk_eq,
    p.rk_pack (On.indep_compl i o), rk_pow, mul_sub, mul_add, inv_mul_cancel_left₀ (by simp [Nat.card_pos.ne']), div_eq_inv_mul] at k
  linarith

abbrev shade (S : Set Site) (z : ℝ) (I : L.Sub κ) : GaussianFoundations.Flag (L.Sub Unit) := shadowOf (On S ·) (score z I)

theorem isShadow_shade (p : 0 < z) (S) (I : L.Sub κ) : IsShadow (On S ·) (score z I) (shade S z I) :=
  (supermodular_penalizedRank p I).isShadowOf (isLat_class _) (On.closed S _)

theorem exists_pack (p : 0 < z) (c : S.Countable) (b : Bdl I) : ∃ X : L.Sub Unit, ∃ a > 0, Bdl X ∧ a * ht X = ht I / z ∧
    shade S z I = a • shadow S (ind X) ∧ ∀ {K : Lin} [Ranked K] {φ : Spec L K} {Z}, IsLiouvilleReduction φ → Gen φ S Z → score z (φ I) Z ≤ a * rk (φ X ⊓ Z) := by
  have e {X : L.Sub Unit} {a} (p : 0 ≤ a) (h : ∀ Y, On S Y → a * rk (X ⊓ Y) = score z I Y) : shade S z I = a • shadow S (ind X) :=
    (isShadow_congr ((isShadow_shadow (Shadow.lawSupportedIn_ind X) S).smul (isLat_class _) (by simp) p) (On S).top (by simpa using h)).shadowOf_eq
  cases isEmpty_or_nonempty κ
  · obtain rfl : I = ⊥ := bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..)
    exact ⟨⊥, 1, one_pos, Bdl.bot, by simp, e zero_le_one (by simp [score]), by simp [score]⟩
  obtain ⟨J, j, -, i⟩ := exists_on_union S I
  obtain ⟨Φ, q, n, n', o⟩ := exists_fresh_packing L κ (c.union j)
  have := Nat.card_pos (α := κ)
  refine ⟨pack Φ I, Nat.card κ / z, by positivity, Bdl.pack n b, ?_, e (by positivity) fun Y y => ?_, fun h g => ?_⟩
  · rw [q.ht_pack ⟨n, n'⟩ b (On.indep_compl i o)]; field_simp
  · have y := On.inl (T := J) y
    rw [← q.packs.pack_pow (On.indep_compl y o).symm |>.trans (show Y.pow Unit = Y by simp) |> congrArg (pack Φ I ⊓ ·), ← q.packs.pack_inf,
      q.rk_pack (On.indep_compl (by in_class) o), score]; field_simp
  · grw [← h.rk_inf_pack q ⟨n, n'⟩ (c.union j) o i Set.subset_union_left g, score]; field_simp; rfl

theorem ht_stack_shade {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) (c : S.Countable) (c' : R.Countable)
    (d : Disjoint S R) (p : 0 < z) (b : Bdl I) : Bdl (u.integral (shade S z I)) ∧ ht (u.integral (shade S z I)) ≤ ht I / z := by
  obtain ⟨X, a, p, b, h, e, -⟩ := exists_pack p c b
  exact e ▸ h ▸ ht_stack_shadow w n o c c' d b p

theorem exists_slack {Λ : B → Lin} [∀ j, Ranked (Λ j)] {F : Finset B} {Δ : B → ℝ} {φ : ∀ j, Spec L (Λ j)} (h : Liouville F Δ φ)
    (p : 0 < z) (c : S.Countable) (b : Bdl I) : ∃ e : B → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ F, Δ j * e j ≤ ht I / z ∧
      ∀ j Z, Gen (φ j) S Z → score z (φ j I) Z - (hat (φ j) (shade S z I)).meanOn Z ≤ e j := by
  let f (j) (Z : {Z // Gen (φ j) S Z}) := score z (φ j I) Z - (hat (φ j) (shade S z I)).meanOn Z
  have bd (j) : BddAbove (Set.range (f j)) := ⟨rk (φ j I) / z, Set.forall_mem_range.2 fun Z => by
    have := (supermodular_meanOn (((isShadow_shade p S I).lawSupportedIn_of_supermodular (isLat_class _) (supermodular_penalizedRank p I)).map (.ofSpec (φ j)))).ge (bot_le (a := Z.1))
    exact (sub_le_self _ (by simpa using this)).trans (by unfold score; gcongr; simp)⟩
  refine ⟨fun j => iSup (f j), fun j => le_ciSup_of_le (bd j) ⟨⊥, isLat_gen.bot⟩ (by simp [f, score]), ?_, fun j Z g => le_ciSup (bd j) ⟨Z, g⟩⟩
  choose u _ lim Z hZ using fun j => exists_seq_tendsto_sSup (S := .range (f j)) ⟨_, ⟨⊥, isLat_gen.bot⟩, rfl⟩ (bd j)
  refine le_of_tendsto' (tendsto_finsetSum F fun j _ => (lim j).const_mul (Δ j)) fun k => ?_
  obtain ⟨X, a, p, b, q, e, l⟩ := exists_pack p c b
  grw [← q, ← sum_shadow_le h c b fun j => (Z j k).2.span]
  simp only [mul_sum, mul_left_comm a, ← hZ, f]
  refine sum_le_of_obeysLiouville h fun j _ r => ?_
  rw [e, ← pair_ind, hat, Flag.map_smul, pair_smul_left _ _ p.le, pair_ind]; linarith [l r (Z j k).2]

end RankTwoForms.Planes.Shadow
