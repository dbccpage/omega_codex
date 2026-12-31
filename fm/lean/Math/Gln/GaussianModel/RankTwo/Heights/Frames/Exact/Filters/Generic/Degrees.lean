import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SmallBases

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Bases Change

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Y Z : Sys Ω} {B D N : ℕ → Sys Ω} {a b y y' : Fin 2 → ℝ} {ε ε' Λ : ℝ}

theorem hull_eq_family (z : Z.Over V.const V.field) (b : V.family.Box B y) (p : ∀ i, 0 < y i) (l : 0 ≤ Λ) :
    V.hull Z y Λ = V.family.hull (B * fun _ => Z) Λ := by rw [← (V.modest z).hullAt_eq b p l, V.hullAt_family]

theorem hull_mono_degree (z : Z.Over V.const V.field) (h : ∀ i, 0 < y i ∧ y i ≤ y' i) (l : 0 ≤ Λ) : V.hull Z y Λ ≤ V.hull Z y' Λ := by
  obtain ⟨B, b⟩ := V.family.exists_box fun i => (h i).1.le
  obtain ⟨C, c⟩ := V.family.exists_box (a := y' - y) fun i => sub_nonneg.2 (h i).2
  have o := b.even.over.mul (over_family z)
  rw [hull_eq_family z b (fun i => (h i).1) l, hull_eq_family z (add_sub_cancel y y' ▸ b.mul c) (fun i => (h i).1.trans_le (h i).2) l, mul_right_comm]
  exact (covers_mul o c.even.over).hull_le (o.mul c.even.over) o l

theorem hull_le_of_covers (h : ∀ᶠ n in V.family.𝒰, Sys.Covers V.const ε (B n) (D n)) (b : V.family.Over B) (d : V.family.Over D) (o : V.family.Over N)
    (l : 0 ≤ Λ) : V.family.hull (D * N) Λ ≤ V.family.hull (B * N) Λ + ε * Λ := by
  refine le_of_tendsto_of_tendsto' (Change.tendsto_hullIn_hull (d.mul o) l) ((Change.tendsto_hullIn_hull (b.mul o) l).add_const _) fun T => ?_
  have t {Z} (z : V.family.Over Z) := tendsto_hullIn (T.over.mul (z.mul o)) T.κ_pos l
  refine le_of_tendsto_of_tendsto (t d) ((t b).add_const _) ?_
  filter_upwards [h, T.over.mul o] with n h o
  have p := T.κ_pos n
  simp only [Pi.mul_apply, mul_left_comm (T.sys n)]
  exact (div_le_div_of_nonneg_right (h _ o.top _ (mul_nonneg l p.le)) p.le).trans_eq (by simp [add_div, ← mul_assoc ε, p.ne']; rfl)

theorem hull_le_cover (h : Sys.Covers V.const ε X Y) (x : X.Over V.const V.field) (o : Y.Over V.const V.field) (p : ∀ i, 0 < y i) (l : 0 ≤ Λ) :
    V.hull Y y Λ ≤ V.hull X y Λ + ε * Λ := by
  obtain ⟨B, b⟩ := V.family.exists_box fun i => (p i).le
  rw [hull_eq_family x b p l, hull_eq_family o b p l, mul_comm B, mul_comm B]
  exact hull_le_of_covers (.of_forall fun _ => h) (over_family x) (over_family o) b.even.over l

theorem eventually_hull_le (z : Z.Over V.const V.field) (p : ∀ i, 0 < y i) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, V.hull Z (y · + η) Λ ≤ V.hull Z y Λ + ε := by
  obtain ⟨B, b⟩ := V.family.exists_box fun i => (p i).le
  obtain ⟨δ, d, h⟩ := hull_mul_le (b.even.over.mul (over_family z)) l e
  filter_upwards [Ioc_mem_nhdsGT d] with η ⟨q, k⟩
  obtain ⟨C, c⟩ := V.family.exists_box fun _ => q.le
  rw [hull_eq_family z b p l, hull_eq_family (y := (y · + η)) z (b.mul c) (fun i => add_pos (p i) q) l, mul_right_comm]
  exact h C c.even.rational fun _ => by rwa [c.even.deg_eq]

theorem hull_small_le (V : Variety Ω (Fin 2)) (e : 0 < ε) : ∃ δ > 0, ∀ {η B D N Λ}, 0 < η → V.family.Box B (fun _ => η) → V.family.Rational D →
    (∀ i, V.family.deg D i ≤ δ * η) → V.family.Over N → 0 ≤ Λ → V.family.hull (D * N) Λ ≤ V.family.hull (N * B) Λ + ε * Λ := by
  obtain ⟨δ, d0, h⟩ := Stable.exists_corankDominated V.family (half_pos e)
  obtain ⟨c, c0, k⟩ := V.family.hullAt_le_hull_mul (half_pos e)
  refine ⟨δ * c, by positivity, fun {η B D N Λ} p b r d o l => ?_⟩
  obtain ⟨T, κ, t, H⟩ := exists_isPad (fun _ : Unit => o) fun _ => mul_pos c0 p
  obtain ⟨S, u, s, H'⟩ := exists_isPad (fun _ : Unit => t.box.even.over.mul r.over) fun _ => mul_pos d0 (mul_pos c0 p)
  have := (h .univ t s r (mul_assoc S .. ▸ (H' ()).1) (fun i _ => ⟨le_rfl, mul_assoc δ .. ▸ d i⟩) (by simp)).hullIn_le o l
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one, mul_assoc, (H ()).2 Λ l] at this
  linarith [s.hull_le (r.over.mul o) l, k o b (fun _ => ⟨mul_pos c0 p, le_rfl⟩) l]

variable (V) in
structure Raises (a : Fin 2 → ℝ) (ε : ℝ) (X : Sys Ω) : Prop where
  «over» : X.Over V.const V.field
  hull {Z y y' Λ : _} : Z.Over V.const V.field → (∀ i, 0 < y i ∧ y i + a i ≤ y' i) → 0 ≤ Λ → V.hull (X * Z) y Λ ≤ V.hull Z y' Λ + ε * Λ

omit [Complete Ω] in
theorem Raises.mono (h : Raises V a ε X) (l : ∀ i, a i ≤ b i) (e : ε ≤ ε' := by rfl) : Raises V b ε' X :=
  ⟨h.over, fun z k p => (h.hull z (fun i => ⟨(k i).1, (add_le_add le_rfl (l i)).trans (k i).2⟩) p).trans (by gcongr)⟩

omit [Complete Ω] in
theorem Raises.mul (h : Raises V a ε X) (k : Raises V b ε' Y) (p : ∀ i, 0 ≤ a i) : Raises V (a + b) (ε + ε') (X * Y) :=
  ⟨h.over.mul k.over, fun {Z y y' Λ} z d l => by
    have := k.hull (y := y + a) (y' := y') z (fun i => ⟨add_pos_of_pos_of_nonneg (d i).1 (p i), (add_assoc ..).trans_le (d i).2⟩) l
    rw [mul_assoc]; linarith [h.hull (y' := y + a) (k.over.mul z) (fun i => ⟨(d i).1, le_rfl⟩) l]⟩

theorem raises_of_covers (V : Variety Ω (Fin 2)) (e : 0 < ε) : ∃ δ > 0, ∀ {η B a X}, 0 < η → V.family.Box B a → Sys.Over X V.const V.field →
    (∀ᶠ n in V.family.𝒰, ∃ D, (Rat V.height D ∧ ∀ i, Bases.deg V.height D i ≤ δ * η) ∧ Sys.Covers V.const (ε / 2) (D * B n) X) → Raises V (a · + η) ε X := by
  obtain ⟨δ, d0, small⟩ := hull_small_le V (half_pos e)
  refine ⟨δ, d0, fun {η B a X} p b x h => ⟨x, fun {Z y y' Λ} z k l => ?_⟩⟩
  obtain ⟨D, h⟩ := h.choice
  obtain ⟨⟨C, c⟩, T, t⟩ := And.intro (V.family.exists_box fun _ => p.le) (V.family.exists_box fun i => (k i).1.le)
  have d : V.family.Over D := h.mono fun _ h => h.1.1.over
  have r := d.rational (a := fun _ => δ * η) fun i Λ => d.tilt_le Λ.cast_nonneg
    (h.mono fun n h => (h.1.1.tilt_le i (V.family.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans (by simpa using h.1.2 i))
  have o := t.even.over.mul (over_family z)
  have q (i) : 0 < (a + y + fun _ => η : Fin 2 → ℝ) i := add_pos (add_pos_of_nonneg_of_pos (b.even.nonneg i) (k i).1) p
  grw [← hull_mono_degree z (fun i => ⟨q i, (k i).2.trans_eq' (by simp; ring)⟩) l, hull_eq_family z ((b.mul t).mul c) q l,
    hull_eq_family (x.mul z) t (fun i => (k i).1) l, show (T * fun _ => X * Z) = (fun _ => X) * (T * fun _ => Z) from mul_left_comm T _ fun _ => Z,
    hull_le_of_covers (B := D * B) (h.mono fun _ h => h.2) (d.mul b.even.over) (over_family x) o l, mul_assoc D, small p c r.1 r.2 (b.even.over.mul o) l]
  rw [add_assoc, ← add_mul, add_halves, mul_right_comm _ C, mul_assoc B T]

theorem Absorbs.mono_degree {K : Lin} [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Points.Sample S f}
    {𝓢 : Component.Surface K Q.P} {ξ t T κ} (h : Absorbs 𝓢 y ξ t T κ) (k : ∀ i, 0 < y i ∧ y i ≤ y' i) : Absorbs 𝓢 y' ξ t T κ :=
  ⟨h.isAlg, h.pos, fun m z e l => (h.hull m z e l).trans <| by
    have := h.pos; have := h.isAlg.pos; have := z.pos
    gcongr; exact hull_mono_degree (V := S.variety) z k l⟩

end RankTwoForms.Heights.ExactFrameFilter
