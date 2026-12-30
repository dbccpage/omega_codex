import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.FarTestsCommute
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space
open MvPolynomial (X)

theorem Atlas.Net.test_local {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {A : Atlas Y k Λ ι L} (N : A.Net) {f g : L → ℝ} {S B D c}
    (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S) (t : g ∈ A.smooth) (d : D ∈ Y.Div)
    (e : ∀ i p, 0 < D p → 0 < (A.patch i).e p → f (A.point i p) ≠ 0 → g (A.point i p) = 1) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → T.LiesOn D M → N.test T f B χ M = N.test T (g * f) B χ M := by
  have far {g} (t : g ∈ A.smooth) := N.isFar b (mul_mem t s) ((Function.support_mul_subset_right ..).trans z)
  have t' := sub_mem (one_mem _) t
  filter_upwards [N.isFar b s z, far t, far t', eventually_countable_forall.2 fun l => ((A.patch (N.chart l)).unique b.div).and <|
    ((A.patch (N.chart l)).linear b.div (A.weight (N.chart l) (N.part l * (g * f))) (A.weight (N.chart l) (N.part l * ((1 - g) * f))) 1 1).and <|
    (A.patch (N.chart l)).vanishes (w := A.weight (N.chart l) (N.part l * ((1 - g) * f))) b.div d le_rfl fun p q x n => (n <| by
      rw [weight_eq (N.part_smooth l (mul_mem t' s)) x]
      by_cases z : f (A.point (N.chart l) p) = 0
      exacts [by simp [z], by simp [e _ p q x z]]).elim] with T f₀ f₁ f₂ each a χ test M on m
  refine tsum_congr fun l => ?_
  have test' := test.mono fun _ (m : T.LiesOn (B ⊓ (A.patch (N.chart l)).e) _) => m.mono fun _ _ => inf_le_left
  simpa [(each l).2.2 a χ _ test' (f₂ l a χ test) M on m] using
    (each l).1 _ _ _ _ (f₀ l a χ test) (((each l).2.1 a χ _ _ test' (f₁ l a χ test) (f₂ l a χ test)).congr fun p q => by
      simp [weight_eq (N.part_smooth l s) q, weight_eq (N.part_smooth l (mul_mem t s)) q, weight_eq (N.part_smooth l (mul_mem t' s)) q]; ring) M on

namespace Global.Charts
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField
open scoped Matrix.Norms.Operator
variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]
  (K : Charts S c τ N) (o : frames n)

abbrev basis (p : S) : Frame n := move o ((K.patch o).label p)

abbrev sees (p : S) : Chain n := look (view (c p) 1) (K.basis o p)

theorem continuous_columns : Continuous fun y : Flat.Label n => (Matrix.of y).transpose := Continuous.matrix_transpose continuous_id

variable [NeZero n]

theorem exists_centre (x : Flat.Label n) : ∃ A : GL (Fin n) ℝ, ∀ V ∈ 𝓝 (1 : GL (Fin n) ℝ),
    ∀ᶠ y in 𝓝 x, ∀ p, 0 < (K.patch o).e p → (K.patch o).label p = y → A⁻¹ * Flat.frame y ∈ V := by
  obtain far | l := lt_or_ge 20⁻¹ ‖(Matrix.of x).transpose - 1‖
  · refine ⟨1, fun _ _ => ((continuous_columns.sub continuous_const).norm.continuousAt.eventually_const_lt far).mono ?_⟩
    rintro _ l p q rfl
    exact (((K.isChart o).frame q ▸ ((K.isChart o).near q).trans K.small).not_gt l).elim
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of x).transpose := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of x).transpose) (by rw [norm_sub_rev]; linarith)
  refine ⟨A, fun V v => ?_⟩
  obtain ⟨W, w, s⟩ := (Units.isOpenEmbedding_val.nhds_eq_comap A).ge ((continuous_const_mul A⁻¹).tendsto' A 1 (inv_mul_cancel A) v)
  rw [hA] at w
  refine (continuous_columns.continuousAt.eventually w).mono ?_
  rintro _ m p q rfl
  exact s (by rwa [Set.mem_preimage, (K.isChart o).frame q])

theorem eventually_close (x : Flat.Label n) {V} (v : V ∈ 𝓝 (1 : GL (Fin n) ℝ)) : ∀ᶠ U in (𝓝 x).smallSets, ∀ p q,
    0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U → 0 < (K.patch o).e q ∧ (K.patch o).label q ∈ U →
      (Flat.frame ((K.patch o).label p))⁻¹ * Flat.frame ((K.patch o).label q) ∈ V := by
  obtain ⟨A, h⟩ := K.exists_centre o x
  obtain ⟨W, w, s⟩ := exists_nhds_one_split v
  refine (h _ (inter_mem w (inv_mem_nhds_one _ w))).smallSets.mono fun U h p q a b => ?_
  simpa [mul_assoc] using s _ (h _ a.2 p a.1 rfl).2 _ (h _ b.2 q b.1 rfl).1

theorem eventually_flat {C : Chain n → Prop} {u : Chain n → ℝ} (x : Flat.Label n)
    (h : ∀ c : P → Chain n, Flat.IsUnits c → ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Flat.Near c ε Z g → (∀ p ∈ Z, C (Flat.seen (c p) (g p))) →
      Flat.FlatAt Z fun p => u (Flat.seen (c p) (g p))) :
    ∀ᶠ U in (𝓝 x).smallSets, ∃ v ∈ (space S).Div, ∀ D : S → ℝ, (∀ p, 0 < D p → 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U ∧ C (K.sees o p)) →
      X v ∈ (space S).null D ∧ ∀ p, 0 < D p → v p = u (K.sees o p) := by
  obtain ⟨A, near⟩ := K.exists_centre o x
  obtain ⟨ε, k, pos⟩ := ((h (fun p => look (view (c p) 1) (o.1 * (A, 1))) ((K.units.smul _).smul _)).and self_mem_nhdsWithin).exists
  have : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, dist (columns g.1) Flat.std ≤ ε :=
    (Continuous.dist (f := fun g : GL (Fin n) ℝ => columns g.1) Units.continuous_val.matrix_transpose continuous_const).continuousAt.eventually_le_const
      (by simpa [columns_one])
  refine (near _ this).smallSets.mono fun U near => ?_
  obtain ⟨g, e⟩ : ∃ g : P → Flat.Label n, ∀ p : S, g p = columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1 :=
    ⟨_, Subtype.val_injective.extend_apply (fun p => columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1) 0⟩
  have s (p : S) : Flat.seen (look (view (c p) 1) (o.1 * (A, 1))) (g p) = K.sees o p := by
    rw [e, seen_eq, frame_columns, look_look]; simp [sees, basis, move, mul_assoc]
  obtain ⟨⟨v, a, x⟩, w, b, y⟩ := k (Subtype.val '' {p | 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U ∧ C (K.sees o p)}) g
    ⟨by rintro _ ⟨p, m, rfl⟩; exact e p ▸ near _ m.2.1 p m.1 rfl, by rintro _ ⟨p, m, rfl⟩; exact s p ▸ (K.isChart o).stays m.1⟩
    (by rintro _ ⟨p, m, rfl⟩; exact s p ▸ m.2.2)
  have d : v ∘ Subtype.val ∈ (space S).Div := mem_div ⟨v, a, rfl⟩
  exact ⟨_, d, fun D m => ⟨cls_eq_zero.1 (cls_flat ⟨⟨_, ⟨v, a, rfl⟩, fun _ _ => rfl⟩, _, ⟨w, b, rfl⟩,
    fun p q => (congrArg Neg.neg (x ⟨p, m p q, rfl⟩)).symm.trans (y ⟨p, m p q, rfl⟩)⟩ d), fun p q => s p ▸ (x ⟨p, m p q, rfl⟩).symm⟩⟩

theorem link_null {D E : S → ℝ} (d : E ∈ (space S).Div) (e : ∀ p, 0 < D p → E p = duration (K.sees o p)) (i j) :
    X (E + (K.patch o).a i + (K.patch o).b j) ∈ (space S).null (D ⊓ (K.patch o).piece i j) := by
  refine (K.patch o).isLabel.null .const (fun p _ => inf_le_right.trans ((K.patch o).piece_le i j p)) fun x => ?_
  obtain ⟨U, u, v, dv, h⟩ := (K.eventually_flat o (C := fun c => left c i + right c j ≤ 2 * duration c) (u := fun c => duration c + left c i + right c j) x
    fun _ U => (U.flat_link (t := (coords n).vec (Pi.single i 1)) (l := (coords n).covec (Pi.single j 1)) (by simp) (by simp)).mono
      fun _ h Z g n => h Z g n 2).exists_mem_of_smallSets
  refine ⟨U, u, ?_⟩
  have on {p} (q : 0 < ((K.patch o).label ⁻¹' U).indicator (D ⊓ (K.patch o).piece i j) p) :
      (0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U ∧ left (K.sees o p) i + right (K.sees o p) j ≤ 2 * duration (K.sees o p)) ∧
        E p + (K.patch o).a i p + (K.patch o).b j p = duration (K.sees o p) + left (K.sees o p) i + right (K.sees o p) j := by
    obtain ⟨m, q⟩ := indicator_pos.1 q
    obtain ⟨a, b⟩ := (K.patch o).piece_pos.1 (lt_min_iff.1 q).2
    have pos := ((K.patch o).left.nonneg i p).trans_lt a
    have min {a b c : ℝ} (e : a = min b c) (l : a < b) : a = c := by clear * - e l; grind
    rw [← min ((K.isChart o).a pos i) a, ← min ((K.isChart o).b pos j) b, e p (lt_min_iff.1 q).1]
    exact ⟨⟨pos, m, by linarith [(K.isChart o).le pos, (view (c p) 1).fibreWeight_nonneg N]⟩, rfl⟩
  obtain ⟨z, x⟩ := h _ fun _ q => (on q).1
  refine cls_eq_zero.1 ((cls_congr (fun p q => ?_) (add_mem (add_mem d ((K.patch o).left.div i)) ((K.patch o).right.div j)) dv).trans (cls_eq_zero.2 z))
  exact (on q).2.trans (x p q).symm

variable [NeZero N] {g : Lattices n N → ℝ} {G : Set (Lattices n N)} {Z : S → ℝ} {r : ℝ}

variable (g) in
def _root_.FormsAsCovers.Tests.Global.IsLipschitz : Prop := ∀ x ∈ frames n, ∃ C, ∀ a b : GL (Fin n) ℝ, (a, 1) ∈ frames n → (b, 1) ∈ frames n →
  ‖a.1 - 1‖ ≤ 2⁻¹ → ‖b.1 - 1‖ ≤ 2⁻¹ → g (span N (x * (a, 1))) ≤ g (span N (x * (b, 1))) + C * ‖a.1 - b.1‖

theorem eventually_meets (b : K.atlas.Admits G Z r) (lip : IsLipschitz g) (z : g.support ⊆ G) {y} (m : y ∈ frames n) (x : Flat.Label n) :
    ∀ᶠ U in (𝓝 x).smallSets, (∃ p, 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U) → ∃ v : Weight _,
      (∀ p, 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U → v ((K.patch o).label p) = g (span N (K.basis o p * y))) ∧
      ∀ (D α β : S → ℝ) (C : ℕ), D ∈ (space S).Div → α ∈ (space S).Div → β ∈ (space S).Div → D ≤ Z ⊓ (α - β) →
        (∀ p, 0 < D p → (0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U) ∧ Stays (look (K.sees o p) y) ∧ Accurate (look (K.sees o p) y) N ∧
          (c p).zp N = 0 ∧ duration (look (K.sees o p) y) = α p - β p ∧ α p - β p ≤ C * (K.patch o).e p ∧
          ∀ z ∈ G, |spot z - spot (span N (K.basis o p * y))| < Real.log 2) →
        (∀ i, ∃ a ∈ (space S).Div, X a ∈ (space S).null D ∧ ∀ p, 0 < D p → left (look (K.sees o p) y) i = a p - α p) →
        ∃ (π₀ : Patch _ _ (Flat.Label n)) (w₀ : _), (K.patch o).Meets π₀ (K.net.test · g Z) w₀ v Z D α β := by
  have : ∀ᶠ u : GL (Fin n) ℝ in 𝓝 1, ‖(y.1⁻¹ * u * y.1).1 - 1‖ ≤ min (K.δ / 2) 2⁻¹ :=
    ((Units.continuous_val.comp (by fun_prop : Continuous (y.1⁻¹ * · * y.1))).sub continuous_const).norm.continuousAt.eventually_le_const (by simpa using K.pos)
  refine (K.eventually_close o x this).mono fun U close ⟨p₀, m₀⟩ => ?_
  set A := Flat.frame ((K.patch o).label p₀)
  let h : frames n := ⟨K.basis o p₀ * y, mul_mem (mul_mem o.2 ((K.isChart o).linear m₀.1)) m⟩
  have eq (p) : h.1 * (y.1⁻¹ * (A⁻¹ * Flat.frame ((K.patch o).label p)) * y.1, 1) = K.basis o p * y := by
    ext1 <;> simp [h, basis, move, A, mul_assoc]
  have e (x : Frame n) (g) : span N (x * (g, 1)) = ((((mark N x).1 * g, (mark N x).2) : Marked n N) : Lattices n N) := by
    obtain ⟨_, _⟩ := x; simp [span, mark]
  have pos := half_pos K.pos
  let φ := bump (K.δ / 2) (mark N h.1)
  have sφ : φ ∈ K.atlas.smooth := K.smooth fun x _ => (bump_lipschitz pos (mark N h.1) (mark N x)).imp fun C k g g' _ _ a _ => by simpa only [e] using k g g' a
  have one (p) (q : 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U) : φ (span N (K.basis o p * y)) = 1 := by rw [← eq, e]; exact bump_eq pos rfl (by simpa only [inv_mul_cancel_left] using (close p₀ p m₀ q).trans inf_le_left)
  obtain ⟨C, le⟩ := lip h h.2
  have lin {p} (q : 0 < (K.patch o).e p) : (y.1⁻¹ * (A⁻¹ * Flat.frame ((K.patch o).label p)) * y.1, 1) ∈ frames n :=
    (mul_mem_cancel_left h.2).1 (eq p ▸ mul_mem (mul_mem o.2 ((K.isChart o).linear q)) m)
  obtain ⟨v, l, ev⟩ := (LipschitzOnWith.of_le_add_mul' (f := fun l => g (span N (move o l * y)))
      (s := (K.patch o).label '' {p | 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U}) (|C| * (‖(y.1⁻¹ * A⁻¹).1‖ * n * ‖y.1.1‖)) <| by
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    have := le _ _ (lin a.1) (lin b.1) ((close p₀ p m₀ a).trans inf_le_right) ((close p₀ q m₀ b).trans inf_le_right)
    rw [eq, eq] at this
    refine this.trans (add_le_add le_rfl ((mul_le_mul (le_abs_self C) ?_ (norm_nonneg _) (abs_nonneg C)).trans (mul_assoc ..).ge))
    have : ‖(Flat.frame ((K.patch o).label p)).1 - (Flat.frame ((K.patch o).label q)).1‖ ≤ n * dist ((K.patch o).label p) ((K.patch o).label q) := by
      rw [(K.isChart o).frame a.1, (K.isChart o).frame b.1]
      exact norm_le dist_nonneg fun r s => (dist_le_pi_dist _ _ r).trans (dist_le_pi_dist ((K.patch o).label p) ((K.patch o).label q) s)
    refine le_trans (le_of_eq ?_) ((norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖(y.1⁻¹ * A⁻¹).1‖) this) (le_refl ‖y.1.1‖)).trans_eq (by ring))
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc]).extend_real
  refine ⟨.mk v l.locallyLipschitz, fun p q => (ev ⟨p, q, rfl⟩).symm, fun D α β C d dα dβ below on flat => ?_⟩
  have s := K.smooth lip
  have core (p) (q : 0 < D p) : K.basis h p = K.basis o p * y ∧ (K.patch h).e p = α p - β p := by
    obtain ⟨m, s, a, z, e, -⟩ := on p q
    rw [sees, look_look, ← eq] at s a e
    have := (K.isChart h).core (p := p) ((close p₀ p m₀ m).trans (inf_le_left.trans (half_le_self K.pos.le))) s a (by simpa [z] using s.duration_pos)
    exact ⟨by rw [← eq, basis, move, this.1], by rw [this.2, e, view_zParameter, z, sub_zero]⟩
  have full (p) (q : 0 < D p) : D p ≤ (K.patch h).e p := (core p q).2 ▸ (below p).trans inf_le_right
  have see (p) (q : 0 < D p) : K.sees h p = look (K.sees o p) y := by rw [sees, (core p q).1, look_look]
  have left (i) : X ((K.patch h).a i) + X α ∈ (space S).null (D ⊓ ((K.patch h).e - (K.patch h).a i)) := by
    obtain ⟨a, da, n, e⟩ := flat i
    rw [Space.mem_null, map_add, mk_X, mk_X, ← cls_add ((K.patch h).left.div i) dα, ← cls_eq_zero.2 (null_inf n)]
    refine cls_congr (fun p q => ?_) (add_mem ((K.patch h).left.div i) dα) da
    obtain ⟨q, l⟩ := lt_min_iff.1 q
    have := (K.isChart h).a (q.trans_le (full p q)) i
    rw [← basis, ← sees, see p q, e p q] at this
    simp only [Pi.add_apply, Pi.sub_apply] at l ⊢
    clear * - this l; grind
  refine ⟨K.patch h, K.atlas.weight h (φ * g), ?_, fun p q => ?_, full, ⟨C, C.cast_nonneg, fun p q => (core p q).2 ▸ (on p q).2.2.2.2.2.1⟩, left, fun i j => ?_⟩
  · filter_upwards [K.net.test_local b s z sφ d fun i p q x n => by
        obtain ⟨m, s, a, zero, -, -, l⟩ := on p q
        rw [sees, look_look] at s a
        exact (congrArg φ (span_unique ((K.isChart i).stays x) s ((K.isChart i).accurate x) a
          (by simpa [← view_toGL] using x.trans_le ((K.isChart i).le x)) (l _ (z n)))).trans (one p m),
      K.net.cycle (i := h) b (mul_mem sφ s) ((Function.support_mul_subset_right ..).trans z) <| Atlas.alone_of_core fun _ n =>
        (bump_ne pos (left_ne_zero_of_mul n)).imp fun g k => ⟨(e ..).trans k.1, by linarith [k.2]⟩] with T loc cycle i j a χ t M m k
    have z : T.LiesOn Z M := m.mono fun p _ => (below p).trans inf_le_left
    exact (loc a χ t M z m).trans (cycle i j a χ t M z k)
  · refine (Atlas.weight_eq (A := K.atlas) (mul_mem sφ s) (q.trans_le (full p q))).trans (Eq.trans ?_ (ev ⟨p, (on p q).1, rfl⟩))
    change φ (span N (K.basis h p)) * g (span N (K.basis h p)) = _
    rw [(core p q).1, one p (on p q).1, one_mul]
  · have a := Space.mem_null.1 (null_mono (D' := D ⊓ (K.patch h).piece i j) (left i) fun p _ => min_le_min le_rfl (sub_le_sub_left le_sup_left _))
    have b := cls_eq_zero.2 (K.link_null h (D := D) (sub_mem dα dβ) (fun p q => see p q ▸ (on p q).2.2.2.2.1.symm) i j)
    rw [cls_add (add_mem (sub_mem dα dβ) ((K.patch h).left.div i)) ((K.patch h).right.div j), cls_add (sub_mem dα dβ) ((K.patch h).left.div i), cls_sub dα dβ] at b
    simp only [Space.mem_null, map_add, map_sub, mk_X] at a ⊢
    linear_combination b - a

end Global.Charts
end FormsAsCovers.Tests
