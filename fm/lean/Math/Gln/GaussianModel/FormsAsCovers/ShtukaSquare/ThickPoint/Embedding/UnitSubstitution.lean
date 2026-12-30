import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Compositum
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers Powers.Vol FormsAsCovers.Blur.True
open Grand.Volume (Exact vol Apt Rep single Monos)
open Grand.Variety (late ev od evenEmbedding_apart_oddEmbedding mono_move)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k} {J E : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
  [AddCommGroup E] [Module ℚ E] {d : ℕ} {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} {𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)} {e : 𝓢.D = d} {f : E →+ ∀ j, (𝓕 j).E}
  (H : Polar Unit d ((𝓚.numbers 𝓢 e).comap f)) {δ : ℝ}

local notation "𝓜" => Vol.comap (𝓚.monos 𝓢) f

set_option maxHeartbeats 400000 in
theorem exists_degree (p : 0 < δ) : ∃ t > (0 : ℚ), ∀ m Z, 1 ≤ Z → (𝓜).Below Z (points (H.body m fun _ => t)) → ∀ᶠ i in late, 𝓚.smallness.TinySet δ (Z i : Finset (Op Ω)) := by
  have S := 𝓚.sized 𝓢 (𝓚.isRow R)
  have body (m) (t : ℚ) : H.body m (fun _ => t) = (t : ℝ) • H.P m () := by simp [Polar.body]
  have fill {P} (p : IsPolytope P) (z : 0 ≤ P) : ∃ V, 1 ≤ V ∧ (𝓜).Fills V (points P) ∧ 𝓢.counter.HasMult V (vol ((𝓚.numbers 𝓢 e).comap f) P) := by
    obtain ⟨X, h⟩ := S.exists_fills (p.comp f) fun _ => z _
    obtain ⟨V, -, o, w⟩ := h 1 one_pos
    rw [one_smul] at w
    exact ⟨V, o, (fills_comap p).2 w, vol_comap _ f p ▸ 𝓚.hasMult 𝓢 e (p.comp f) w⟩
  obtain ⟨θ, θ0, move⟩ := 𝓢.exists_precision (half_pos p)
  have lim : Tendsto (fun m => vol ((𝓚.numbers 𝓢 e).comap f) (H.P m ())) atTop (𝓝 H.v) := by simpa [body, FormsAsCovers.Blur.True.monomial] using H.tendsto (t := fun _ => 1) fun _ => one_pos
  obtain ⟨o, pos, near⟩ := ((lim.eventually_const_lt H.v_pos).and ((lim.const_mul (1 + θ)).eventually_const_lt (lt_mul_of_one_lt_left H.v_pos (by linarith)))).exists
  obtain ⟨s, small, (s0 : 0 < s)⟩ := ((S.eventually_mem ((H.polytope o ()).comp f) (𝓢.eventually_tiny S.ruler (δ := δ / 2 / 3 / 2) (by positivity))).and eventually_mem_nhdsWithin).exists
  have poly (m) {t : ℚ} (p : 0 < t) := H.isPolytope (t := fun _ => t) (fun _ => p.le) m
  have nonneg (m) {t : ℚ} (p : 0 < t) := H.body_nonneg (t := fun _ => t) (fun _ => p.le) m
  obtain ⟨V, oV, fV, mult⟩ := fill (poly o s0) (nonneg o s0)
  replace small := small V oV <| by
    have := ((fills_comap (poly o s0)).1 fV).1
    rw [body] at this; exact Volume.points_smul s0 (fun G => H.P o () (G.comp f)) ▸ this
  rw [body, vol_smul _ (H.polytope ..)] at mult
  obtain ⟨t, t0, room⟩ : ∃ t > (0 : ℚ), ((t + s : ℚ) : ℝ) ^ d * H.v < (1 + θ) * ((s : ℝ) ^ d * vol ((𝓚.numbers 𝓢 e).comap f) (H.P o ())) :=
    ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by rw [zero_add, mul_left_comm]; gcongr)).exists_gt
  replace pos : 0 < (s : ℝ) ^ d * vol ((𝓚.numbers 𝓢 e).comap f) (H.P o ()) := by positivity
  generalize (s : ℝ) ^ d * vol ((𝓚.numbers 𝓢 e).comap f) (H.P o ()) = v at pos room mult
  refine ⟨t, t0, fun m Z one below => ?_⟩
  obtain ⟨l, l₁, l₂, room⟩ := ((eventually_ge_atTop m).and ((eventually_ge_atTop o).and ((lim.const_mul _).eventually_lt_const room))).exists
  obtain ⟨W, -, fW, large⟩ := fill (poly l (add_pos t0 s0)) (nonneg l (add_pos t0 s0))
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul Z V
  have sub := (((below.copy g).mul fV.1 a).mono (by
    rw [← Toric.points_add (poly m t0) (poly o s0)]
    exact Toric.points_mono ((add_le_add (H.body_mono (fun _ => t0.le) l₁) (H.body_mono (fun _ => s0.le) l₂)).trans (H.body_add ..).ge))).sub fW.2
  have one' := Volume.one_le_copy one g
  choose X x using Volume.exists_sys k
  obtain ⟨P, neg, c⟩ := move mult mult pos one' oV oV (by simpa using a) (fun i => (x (Z i)).copy (g i)) (fun i => x (V i)) <| by
    rw [sup_eq_left.2 (a.commute.eq ▸ Volume.le_mul_of_one one' V)]
    grw [sub.le.tail_le (add_pos pos pos), large _ (add_pos pos pos), min_le_left]
    rw [body, vol_smul _ (H.polytope ..)]; linarith
  filter_upwards [small, neg (δ / 2 / 3) (by positivity), c] with i ⟨Y, A, r, m, sub, tiny⟩ neg c
  have mZ := Finset.one_subset.1 (one i); have mV := (x _).over (Finset.one_subset.1 (oV i))
  exact ⟨_, _, x (Z i), mZ, subset_rfl, 𝓚.smallness.covers (𝓚.smallness.mul (𝓚.smallness.covers tiny mV <|
    (covers_of_mem (y := 0) mV (r.over m) (.of_rep (x _) (oV i)) (.of_rep r (Finset.one_subset.2 m)) isUnit_one fun s k =>
      Submodule.mem_sup_left (Submodule.subset_span (by simpa using sub k))).mono (by rw [norm_zero]; positivity)) neg) ((x _).over mZ) c⟩

set_option maxHeartbeats 400000 in
theorem exists_eventually_tinySet_mul (p : 0 < δ) : ∃ t > (0 : ℚ), ∃ η > 0, ∀ (m) (S : Type) [Fintype S] (χ ψ : S → E) (b : S → Op Ω) (a : S → ℕ → Op Ω), (∀ s, χ s ∈ points (H.body m fun _ => t)) →
    (∀ᶠ i in late, 𝓚.smallness.TinySet η (.range fun s => ev (𝓚.units f (ψ s) i) * od (b s))) → (∀ s, (𝓜).Mono (χ s + ψ s) (a s)) → (∀ s i, a s i ⫫ b s) →
      ∀ᶠ i in late, 𝓚.smallness.TinySet δ (.range fun s => a s i * b s) := by
  classical
  obtain ⟨η, q, h⟩ := 𝓢.exists_tiny (eventually_sub (𝓢.eventually_tiny (𝓚.isRow R) p))
  obtain ⟨t, t0, narrow⟩ := exists_degree H (div_pos q three_pos)
  refine ⟨t, t0, _, div_pos q three_pos, fun m S _ χ ψ b a mem tiny mono apart => ?_⟩
  let row (u : S → ℕ → Op Ω) : ℕ → Finset (Op Ω) := 1 ⊔ Finset.univ.sup fun s => single (u s)
  have coe (u i) : (row u i : Set (Op Ω)) = insert 1 (.range (u · i)) := by ext; simp [row, Finset.sup_apply, eq_comm]
  have unit (ψ) : (𝓜).Mono ψ (𝓚.units f ψ) := 𝓚.mono_units 𝓢 f ψ
  replace narrow := narrow m (row fun s => 𝓚.units f (χ s)) le_sup_left (.sup (.of_mono (𝓜).one fun G => by simpa using H.body_nonneg (t := fun _ => t) (fun _ => t0.le) m G)
    (.finsetSup fun s _ => .of_mono (unit _) (mem s)))
  obtain ⟨g, copy⟩ : ∃ g : Laurent.Sym, ∀ s, od (od (b s)) = g • b s := by
    obtain ⟨g, x⟩ := Variety.exists_move_on GaussianFoundations.TestsBoundedBy.odd (Set.countable_range b)
    obtain ⟨g', y⟩ := Variety.exists_move_on GaussianFoundations.TestsBoundedBy.odd (Set.countable_range fun s => od (b s))
    exact ⟨g' * g, fun s => (y _ ⟨s, rfl⟩).trans (by rw [mul_smul, ← x _ ⟨s, rfl⟩]; rfl)⟩
  let u (s) (i) := ev (𝓚.units f (χ s) i) * od (ev (𝓚.units f (ψ s) i))
  refine Eventually.mono (h (row fun s i => g⁻¹ • u s i * b s) le_sup_left ?_ (row fun s i => a s i * b s) le_sup_left (.sup (.of_le le_sup_left) (.finsetSup fun s _ => ?_)))
    fun i k => k.subset (by simp [coe])
  · filter_upwards [narrow, tiny] with i x ⟨X, A, r, o, l, y⟩
    refine ((x.tens ⟨X, A, r, o, subset_rfl, y⟩).copy g⁻¹).subset ?_
    rw [coe, coe]
    exact Set.insert_subset ⟨_, Variety.mul_mem_tens (.inl rfl) o, by simp⟩ (Set.range_subset_iff.2 fun s =>
      ⟨_, Variety.mul_mem_tens (.inr ⟨s, rfl⟩) (l ⟨s, rfl⟩), by simp only [u, map_mul, copy, smul_mul', inv_smul_smul, mul_assoc]⟩)
  have apt {a : ℕ → Op Ω} (h : ∀ i, a i ⫫ b s) : Apt (single a) (single fun _ => b s) := ⟨fun i => sep_single.2 (h i)⟩
  have := ((𝓜).sub (mono s) ((𝓜).copy ((𝓜).mul (mono_move (unit (χ s)) GaussianFoundations.TestsBoundedBy.even) (mono_move (mono_move (unit (ψ s)) GaussianFoundations.TestsBoundedBy.even) GaussianFoundations.TestsBoundedBy.odd)) fun _ => g⁻¹)).mul_right
    (apt (apart s)) (apt (a := fun i => g⁻¹ • u s i) fun i => by
      rw [← smul_apart_smul (g := g), smul_inv_smul, ← copy]
      obtain ⟨g, x⟩ := Variety.exists_move_on GaussianFoundations.TestsBoundedBy.odd (Set.toFinite {ev (𝓚.units f (ψ s) i), od (b s)}).countable
      exact (evenEmbedding_apart_oddEmbedding ..).mul ((congrArg₂ (· ⫫ ·) (x _ (.inl rfl)) (x _ (.inr rfl))).mpr ((evenEmbedding_apart_oddEmbedding ..).smul g)))
  rw [← map_mul, ← map_mul] at this
  exact this.trans (.of_le (le_sup_of_le_right (Finset.le_sup (f := fun s => single fun i => g⁻¹ • u s i * b s) (Finset.mem_univ s))))

end FormsAsCovers.Blur.Thick.Embed
