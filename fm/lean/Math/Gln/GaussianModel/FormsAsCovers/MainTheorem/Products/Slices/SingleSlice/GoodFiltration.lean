import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.AlmostOptimalPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.SliceShrinking
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.ApproximateSummand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.HalfSlice

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {R q k : ℕ} {f : ℚ≥0} {δ ρ η τ e : ℝ} {𝓢 : Profiles} {b : Bridge 𝒟 R (Dir.fast.by (R * f))} {A B Y : W.Part}

def IsGood (S : Stairs 𝒟 g f R) (Δ : Deform F) (l : ℝ) (q : ℕ) (m e τ : ℝ) : Prop :=
  ∀ z : W.Scalar (Dir.fast.by f), z.IsFixed → S.IsRegular z q m e τ ∧ S.IsTight Δ l z q e

theorem regular_mono {S : Stairs 𝒟 g f R} {z m} (h : S.IsRegular z q m e τ) (l : τ ≤ η) : S.IsRegular z q m e η := { h with into := fun n x a y b z => (h.into n x a y b z).trans l }

theorem held_of_le (h : Slices.Held b g B A η τ) (l : η ≤ e) : Slices.Held b g B A e e := have r := h.respects; have k := h.small.trans l
  ⟨h.sits, le_rfl, ⟨r.isDef, fun c => (r.port c).trans l, r.move.trans l, fun c => (r.fills c).trans l, fun c => (r.graph c).trans l, fun c _ x => (r.later c x).trans l⟩,
    ⟨fun z x y => (h.steady.onto z x y).trans k, fun z x y => (h.steady.into z x y).trans k⟩, fun t x => (h.moved t x).trans k⟩

theorem onGrid_coarse {p} (h : OnGrid (k * q) p) (z : 0 < k) : OnGrid q p := fun a x b y => grid_coarse z q a b ▸ h _ (Nat.mul_le_mul_left k x) _ (Nat.mul_le_mul_left k y)

theorem halves_coarse (h : b.Halves g (k * q) A B Y e) (z : 0 < k) : b.Halves g q A B Y e :=
  ⟨h.left.coarse z, h.right.coarse z, h.le, h.isDef, h.lower, h.upper, onGrid_coarse h.held z, onGrid_coarse h.loss z⟩

theorem isShut_of_le {M} (h : 𝒟.HasSmallQuotientKernels g q A (η / M) η) (one : 1 ≤ M) (z : 0 ≤ η) (l : η ≤ e) : 𝒟.HasSmallQuotientKernels g q A e e := h.mono ((div_le_self z one).trans l) l

theorem slice_most {p} (z : 0 < δ) : 𝓢.Slice (min δ 1 / 2) p → 𝓢.Slice (1 / 2) fun ψ => p ψ ∧ 𝓢.Most ψ δ p := fun ⟨e, h, nonneg, ⟨ψ, l⟩, good⟩ => by
  have pos : 0 < min δ 1 := by positivity
  refine ⟨_, h.mul (inv_pos.2 pos).le, fun ψ => mul_nonneg (inv_pos.2 pos).le (nonneg ψ), ⟨ψ, (inv_mul_le_iff₀ pos).2 (by linarith)⟩, fun χ u => ?_⟩
  have := le_min_iff.1 ((inv_mul_le_one₀ pos).1 u)
  exact ⟨good χ this.2, (h.most nonneg one_pos (by linarith)).mono fun χ u => good χ (by linarith)⟩

variable (F) in
theorem exists_good (C : ℝ) (δp : 0 < δ) (ρp : 0 < ρ) : ∃ s, ∃ γ ∈ Set.Ioo 0 s, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g q M l κ A B T Y m η τ} {R : ℕ} {f : ℚ≥0},
    letI t := Dir.fast.by (R * f); ∀ {b : Bridge 𝒟 R t} (r : Δ.Ready 𝒟 g q M l κ A B m (γ * m)), Δ.Ranges 𝒟 q C l κ → 0 < m → 0 ≤ η → M * η ≤ γ * m →
    (∀ I ∈ [𝒟.bot, A, B, T], ∀ i ≤ q, ∀ j ≤ 2 * q, letI o := grid q i j 0; Slices.Held b (g + o) (𝒟.span o T) (𝒟.span o I) η τ) → Inside b g A B Y →
    Best Δ b ((θ r.one_le l).both (κ + s)) g q A B Y (γ * m) τ → b.Halves g q A B Y (ρ * m) ∧ ∀ {μ τ'} {S : Stairs 𝒟 (g + t) f R}, 0 < f → 2 ≤ R →
      μ ∈ Set.Ioc 0 (3 * (d + 1) : ℝ)⁻¹ → (M + R + μ⁻¹) * τ ≤ s * m → 3 * τ ≤ τ' → (∀ a ≤ q, 𝒟.Lasts .two μ (g + grid q a 0 0) (𝒟.span (grid q a 0 0) B) ⊤ (μ * (s * m))) →
      𝒟.Def g T → B ≤ T → (∀ i ∈ [Dir.one, .two], ∀ o, o .slow = 0 → 𝒟.Lasts i (3 * (d + 1))⁻¹ (g + o) (𝒟.span o T) ⊤ 0) → Sits (g + t) (b.moved A) (𝒟.span t A) →
      Same (g + t) S.A (𝒟.span t A) → Same (g + t) S.Z (b.moved Y ⊔ 𝒟.span t A) → IsGood S Δ l q (2 * m) (δ * (2 * m)) τ' := by
  obtain ⟨s, sp, stairs⟩ := pick (eventually_stairs F C δp)
  obtain ⟨x, xp, x₁, x₂⟩ := pick ((tiny 1 ρp).and (tiny 10 δp))
  obtain ⟨γ, γp, loss, γ₁, γ₂⟩ := pick ((eventually_loss F C xp sp).and ((tiny 2 sp).and (tiny 1 xp)))
  refine ⟨s, γ, ⟨γp, by linarith⟩, fun {W 𝒟 Δ fits g q M l κ A B T Y m η τ R f b} r ranges mp ηp small held h best => ?_⟩
  have two i (a : i ≤ q) j (c : j ≤ 2 * q) : ∃ T, ∀ I ∈ [A, B], Slices.Held b (g + grid q i j 0) T (𝒟.span (grid q i j 0) I) η τ :=
    ⟨_, fun I k => held I (.tail _ (List.mem_append_left [T] k)) i a j c⟩
  replace loss := loss r ranges mp small two h.isDef h.lower h.upper best.le
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ : η ≤ γ * m ∧ γ * m ≤ x * m ∧ x * m ≤ ρ * m ∧ 10 * x * m ≤ δ * m ∧ γ * m ≤ s * m :=
    ⟨(le_mul_of_one_le_left ηp r.one_le).trans small, by simp only [mul_le_mul_iff_left₀ mp]; and_intros <;> linarith⟩
  refine ⟨⟨isShut_of_le r.left r.one_le (by positivity) (l₂.trans l₃), isShut_of_le r.right r.one_le (by positivity) (l₂.trans l₃), h.le, h.isDef, h.lower, h.upper,
    fun i a j c => ⟨_, fun I k => held_of_le (held I (List.mem_append_left [T] k) i a j (by omega)) (by linarith)⟩, fun i a j c u => (loss i a j c u).trans l₃⟩,
    fun {μ τ' S} fp big μp τ₁ τ₂ lasts t le top moved base same z unit => ?_⟩
  replace same := same.trans (same_sup (.refl _) base.symm)
  have climbs := b.climbs (S := S) (ρ := δ * m - 9 * η) Δ (by omega) h.left h.right h.isDef h.le two h.lower h.upper (fun i a j c u => (loss i a j c u).trans (by linarith))
    (gap_eq_zero.2 ⟨base.le, base.ge⟩) (gap_eq_zero.2 ⟨same.le, same.ge⟩)
  rw [sub_add_cancel] at climbs
  refine (stairs (ready_mono r l₅) ranges mp fp big μp τ₁ lasts ⟨t, .of_le le, top, fun I k i a j c => (held I k i a j c).steady⟩ climbs (fun n a j c => ?_) z unit).imp_left (regular_mono · τ₂)
  have k : Dir.fast.by (n * f) + grid q 0 j 0 ∈ rows R f q := mem_image₂_of_mem (mem_Iic.2 a) (mem_Iic.2 c)
  refine (best.low _ k).congr (def_row Δ b h.left k) (def_row Δ b h.isDef k) (S.right.span fits.fine (plain_rows k).1) ((moved.trans base.ge).spans 𝒟 _)
    (((same.ge.mono le_sup_left le_rfl).spans 𝒟 _).mono le_rfl le_sup_left) ((same.le.spans 𝒟 _).mono le_rfl ?_)
  simp only [Family.span, span_sup]; exact (sup_sup_distrib_right ..).le

def AllReady (Δ : Deform F) [∀ E, Δ.Fits (K.both K' E)] (g : Point) (q : ℕ) (M l κ : ℝ) (A B : Part (K.on (K'.on E))) (m e : ℝ) : Prop :=
  Δ.Ready (K.both K' E) g q M l κ A B m e ∧ ∀ ⦃E'⦄ (c : Lat.Copy E E'), c.IsPrepared → Δ.Ready (K.both K' E') g q M l κ ((c.both K K').map g A) ((c.both K K').map g B) m e

def AllGood (S : Stairs (K.both K' E) g f R) (Δ : Deform F) (l : ℝ) (q : ℕ) (m e τ : ℝ) : Prop := ∀ ⦃E'⦄ (c : Lat.Copy E E'), c.IsPrepared →
  ∀ S' : Stairs (K.both K' E') g f R, Same g ((c.both K K').map g S.A) S'.A → Same g ((c.both K K').map g S.Z) S'.Z → IsGood S' Δ l q m e τ

theorem exists_rate (h : 𝒟.HasSmallQuotientKernels g q B τ η) (fine : 𝒟.IsFine) (l : η < e) : ∃ μ ∈ Set.Ioc 0 (3 * (d + 1) : ℝ)⁻¹, ∀ {W' : Stage F} {c : Lat.Copy W W'} {π 𝒟'} (m : c.Maps π 𝒟 𝒟'),
    (∀ x ∈ [F.first, F.second], 𝒟'.Slopes x) → (∀ a ≤ q, 𝒟'.Lasts .two μ (g + grid q a 0 0) (𝒟'.span (grid q a 0 0) (m.transfer.map g B)) ⊤ (μ * e)) ∧
      ∀ i ∈ [Dir.one, .two], ∀ o, o .slow = 0 → 𝒟'.Lasts i (3 * (d + 1))⁻¹ (g + o) (𝒟'.span o (m.transfer.map g ⊤)) ⊤ 0 := by
  obtain ⟨μ, μp, le, lasts⟩ := pick ((tiny 1 (show 0 < (3 * (d + 1) : ℝ)⁻¹ by positivity)).and ((eventually_all_finset (Iic q)).2 fun a x =>
    (h.isDef.span fine (plain_grid q a 0).1).exists_lasts (x := F.second) fine (.inr rfl) ((h.second a (mem_Iic.1 x)).trans_lt l)))
  refine ⟨μ, ⟨μp, by linarith⟩, fun m slopes => ?_⟩
  have third : (3 * (d + 1) : ℝ)⁻¹ ≤ (d + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith [d.cast_nonneg (α := ℝ)])
  rw [transfer_map]
  exact ⟨fun a x => (lasts a (mem_Iic.2 x) m (slopes _ (.tail _ (.head _)))).congr μp.le (m.def_copy (h.isDef.span fine (plain_grid q a 0).1)) (m.gap_copy h.isDef q a 0),
    List.forall_mem_cons.2 ⟨fun o z => m.lasts_top (x := F.first) (slopes _ (.head _)) h.isDef.has z third,
      List.forall_mem_singleton.2 fun o z => m.lasts_top (x := F.second) (slopes _ (.tail _ (.head _))) h.isDef.has z third⟩⟩

set_option maxHeartbeats 600000 in
theorem exists_stairs (U : Setup F) [∀ E, U.Fits (K.both K' E)] (full : F.IsFull) (roofs : HasRoofs X F.n₀) (slopes : ∀ E, ∀ x ∈ [F.first, F.second], (K.both K' E).Slopes x)
    (Δ : 𝓢.Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.both K' E)] (concave : ∀ E ⦃g I⦄, (K.both K' E).Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ (K.both K' E) g I) (C : ℝ) (δp : 0 < δ) (ρp : 0 < ρ) :
    ∃ γ > 0, ∀ {E g q M l κ A B m Q}, (∀ ψ E, (Δ ψ).Ranges (K.both K' E) q C l κ) → 0 < m → IsUniformlyDefinable (K.both K' E) g A → IsUniformlyDefinable (K.both K' E) g B → 𝓢.Slice (1 / 2) Q →
      (∀ ψ, Q ψ → AllReady (Δ ψ) g q M l κ A B m (γ * m)) → ∃ R : ℕ, ∀ τ > 0, ∃ f : ℚ≥0, 0 < f ∧ letI t := Dir.fast.by (R * f)
      ∃ (D : Stage F) (c : Lat.Copy E D) (b : Bridge (K.both K' D) R t) (Y : _) (S : Stairs (K.both K' D) (g + t) f R), c.IsPrepared ∧
        b.Halves g q ((c.both K K').map g A) ((c.both K K').map g B) Y (ρ * m) ∧ S.A = (K.both K' D).span t ((c.both K K').map g A) ∧ S.Z = b.moved Y ⊔ S.A ∧
        letI p χ := AllGood S (Δ χ) l q (2 * m) (δ * (2 * m)) τ; 𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ p ψ ∧ 𝓢.Most ψ δ p := by
  obtain ⟨s, γ, ⟨γp, lt⟩, good⟩ := exists_good F C δp ρp
  refine ⟨γ, γp, fun {E g q M l κ A B m Q} ranges mp a b slice ready => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := slice.most (by norm_num)
  have r := (ready ψ hψ).1; have le : A ≤ B := r.sum.le; have one := r.one_le; have sp := γp.trans lt
  obtain ⟨-, lp, κp⟩ := (ranges ψ E).nonneg
  obtain ⟨μ, μp, lasts⟩ := exists_rate r.right (K.isFine_both ..) (mul_lt_mul_of_pos_right lt mp)
  obtain ⟨η, ηp, small⟩ := pick (tiny M (mul_pos γp mp))
  obtain ⟨R, big, carries⟩ := exists_carries (g := g) (A := A) (B := B) U full roofs q (List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩) ηp
  refine ⟨R, fun τ' pos => ?_⟩
  obtain ⟨τ, τp, τ₀, τ₁, τ₂⟩ := pick ((tiny 1 ηp).and ((tiny (M + R + μ⁻¹) (mul_pos sp mp)).and (tiny 3 pos)))
  obtain ⟨f, fp, D₀, c₀, b₀, prep, carries⟩ := carries τ ⟨τp, by linarith⟩
  obtain ⟨D, c, x, best⟩ := Choice.exists_best (w := (θ one l).both (κ + s)) (β := min δ 1 / 2) U Δ ⟨b₀, _, a.1, b.1, le, prep, carries, Transfer.isDef _ a.1, Transfer.isDef _ b.1,
    definable_roof₂ carries, Transfer.mono _ g le, Transfer.isDef _ a.1, le_rfl, le_sup_right⟩ slice concave (show 0 ≤ M * l + (κ + s) by positivity) (mul_pos γp mp) τp (by positivity)
  replace best := slice_most δp best
  obtain ⟨χ, ⟨⟨hχ, first, -⟩, -⟩, -⟩ := best.most (by norm_num)
  have base := x.inside.left.span (e := Dir.fast.by (R * f)) (K.isFine_both ..) rfl
  let S : Stairs (K.both K' D) _ f R := ⟨_, _, base, (Slices.moved_def x.b x.inside.isDef).sup base, le_sup_right⟩
  refine ⟨f, fp, D, c, x.b, x.Y, S, x.prep, (good ((ready χ hχ).2 c x.prep) (ranges ..) mp ηp.le small x.carries.held x.inside first).1, rfl, rfl, ?_⟩
  have key {p p' : 𝓢.Ψ → Prop} (s : 𝓢.Slice (1 / 2) fun ψ => (Q ψ ∧ p ψ) ∧ 𝓢.Most ψ δ fun ψ => Q ψ ∧ p ψ) (h : ∀ χ, Q χ ∧ p χ → p' χ) : 𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ p' ψ ∧ 𝓢.Most ψ δ p' :=
    s.mono fun ψ u => ⟨u.1.1, h ψ u.1, u.2.mono h⟩
  refine key best fun χ ⟨hχ, _, later⟩ D' c' prep S' low high => ?_
  obtain ⟨y, twin, best⟩ := later c' prep
  have same := (Twin.step c c' a.1).span (K.isFine_both ..) (K.isFine_both ..) (plain_fast (R * f))
  have k := lasts ((c.trans c').maps_both K K') (slopes _)
  exact (good ((ready χ hχ).2 _ y.prep) (ranges ..) mp ηp.le small y.carries.held y.inside best).2 fp (by omega) μp τ₁ τ₂ k.1 (Transfer.isDef _ (.top a.1.has)) (Transfer.mono _ g le_top) k.2
    y.carries.moved (same.same.trans low).symm ((twin.sup same).same.trans high).symm

end FormsAsCovers.Summit.Products.Lat.SingleSlice
