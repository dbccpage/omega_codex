import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoxCovers
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.AlgebraicLattices
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Basic

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {W Z : Sys Ω} {a b y y' : Fin 2 → ℝ} {t t' : Finset (Sys Ω)} {ξ ε ε' κ c Λ : ℝ} {α : Type*} {l : Filter α}
  {v : Weight Q.P}

variable (S) in
theorem exists_raises_of_small_degree (e : 0 < ε) : ∃ δ > 0, ∀ η > 0, ∀ W, IsSmallDegreeAlgebraic S (δ * η) W → Raises S.variety (fun _ => η) ε W :=
  (raises_of_covers S.variety e).imp fun _ => .imp_right fun h _ p W w => by
    simpa using h p .one w.alg.over (.of_forall fun _ => ⟨W, ⟨w.alg.rat, w.deg⟩, by simpa using (Sys.Covers.refl _ W).mono (half_pos e).le⟩)

variable (S) in
theorem eventually_raises (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ W, IsSmallDegreeAlgebraic S δ W → Raises S.variety (fun _ => ε) ε W :=
  have ⟨_, d, h⟩ := exists_raises_of_small_degree S e
  (eventually_le_nhds (mul_pos d e)).mono fun _ l W w => h ε e W (w.mono l)

theorem exists_raises (z : Z.Over S.const ⊤) (e : 0 < ε) : ∃ C > 0, Raises S.variety (fun _ => C) ε Z := by
  obtain ⟨δ, d, h⟩ := raises_of_covers S.variety e
  obtain ⟨W, w, k⟩ := S.spanning.exists_alg z (half_pos e)
  obtain ⟨C, p, c⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (tendsto_id.const_mul_atTop d).eventually_ge_atTop (Bases.deg S.height W i))).exists
  exact ⟨C, p, by simpa using h p .one z (.of_forall fun _ => ⟨W, ⟨w.rat, c⟩, fun M m Λ l => by
    simpa [mul_comm M] using sub_le_iff_le_add'.1 (le_of_abs_le (k M m Λ l))⟩)⟩

theorem Absorbs.mul_raises (h : Absorbs 𝓢 y ξ t' T κ) (F : 𝓢.Fits Q) (r : Raises S.variety a ε W) (w : Q.IsLattice 𝓢.w (sysOver S f W) X) (x : IsAlg 𝓢 X)
    (s : ∀ Z ∈ t, W * Z ∈ t') (d : ∀ i, 0 < y i ∧ y i + a i ≤ y' i) : Absorbs 𝓢 y' (ξ + ε) t (X * T) κ :=
  ⟨x.mul h.isAlg, h.pos, fun {Z Y Λ} m z e l => by
    have := h.pos; have := h.isAlg.pos; have := z.pos; have := r.over.pos
    grw [mul_comm X, mul_assoc, h.hull (s Z m) (r.over.mul z) (sysOver_mul S f .. ▸ w.mul e) l, h.isAlg.mean_mul, w.mean_rank F.generic, rank_sysOver,
      Sys.rank_mul, show S.hull (W * Z) y Λ ≤ S.hull Z y' Λ + ε * Λ from r.hull z d l]
    exact le_of_eq (by ring)⟩

variable (𝓢) in
structure AddsAll (a : Fin 2 → ℝ) (ε : ℝ) (X : Samp K Q.P) : Prop where
  isAlg : IsAlg 𝓢 X
  adds {y y' : _} : (∀ i, 0 < y i ∧ y i + a i ≤ y' i) → Adds 𝓢 y y' ε X

theorem AddsAll.mono (h : AddsAll 𝓢 a ε X) (l : ∀ i, a i ≤ b i) (e : ε ≤ ε' := by rfl) : AddsAll 𝓢 b ε' X :=
  ⟨h.isAlg, fun k => (h.adds fun i => ⟨(k i).1, (add_le_add le_rfl (l i)).trans (k i).2⟩).mono e⟩

theorem AddsAll.mul (h : AddsAll 𝓢 a ε X) (k : AddsAll 𝓢 b ε' Y) (p : ∀ i, 0 ≤ a i) : AddsAll 𝓢 (a + b) (ε + ε') (X * Y) :=
  ⟨h.isAlg.mul k.isAlg, fun {y _} d => mul_comm Y X ▸ (k.adds (y := y + a) fun i => ⟨add_pos_of_pos_of_nonneg (d i).1 (p i), (add_assoc ..).trans_le (d i).2⟩).mul
    (h.adds fun i => ⟨(d i).1, le_rfl⟩)⟩

open Classical in
theorem Raises.addsAll (r : Raises S.variety a ε W) (F : 𝓢.Fits Q) (w : Q.IsLattice 𝓢.w (sysOver S f W) X) (x : IsAlg 𝓢 X) : AddsAll 𝓢 a ε X :=
  ⟨x, fun d t => ⟨t.image (W * ·), fun _ _ _ h => h.mul_raises F r w x (fun _ => Finset.mem_image_of_mem _) d⟩⟩

theorem Raises.plain {s} (r : Raises S.variety a ε (S.prod s)) (F : 𝓢.Fits Q) : AddsAll 𝓢 a ε (Q.plain s) := r.addsAll F (Q.isLattice_plain _ s) (isAlg_plain 𝓢 s)

theorem Raises.member_pow {m} {k : ℕ} (r : Raises S.variety a ε (S.sys m ^ k)) (F : 𝓢.Fits Q) : AddsAll 𝓢 a ε (Q.member m ^ k) := by
  simpa using Raises.plain (s := .replicate k m) (by simpa using r) F

theorem tendsto_of_addsAll {X : α → Samp K Q.P} (h : ∀ ε > 0, ∀ᶠ n in l, AddsAll 𝓢 (a · + ε) ε (X n)) : Tendsto X l (under 𝓢 a) := by
  refine tendsto_under.2 ⟨(h 1 one_pos).mono fun _ h => h.isAlg, fun y y' ε e d => ?_⟩
  obtain ⟨η, ⟨p, e⟩, k⟩ := ((Cuts.small e).and (eventually_all.2 fun i => Cuts.small (sub_pos.2 (d i).2))).exists
  exact (h η p).mono fun _ h => (h.adds fun i => ⟨(d i).1, by linarith [(k i).2]⟩).mono e

variable (F : 𝓢.Fits Q)
include F

theorem tendsto_under_pow {m : α → Member} {k : α → ℕ} {i : Fin 2} (p : 0 ≤ c) (z : Tendsto (fun n => (m n).scale i) l (𝓝 0))
    (s : Tendsto (fun n => (m n).scale i.rev / (m n).scale i) l (𝓝 0)) (d : Tendsto (fun n => k n * (m n).scale i) l (𝓝 c)) :
    Tendsto (fun n => Q.member (m n) ^ k n) l (under 𝓢 (Pi.single i c)) := tendsto_of_addsAll fun ε e => by
  obtain ⟨δ, h, q⟩ := ((raises_pow S i (c := c + ε / 2) (by positivity) (half_pos e)).and self_mem_nhdsWithin).exists
  filter_upwards [z.eventually_le_const q, s.eventually_le_const q, d.eventually_le_const (lt_add_of_pos_right c (half_pos e))] with n z s d
  exact ((h _ _ z ((div_le_iff₀ ((m n).pos i)).1 s) d).member_pow F).mono (fun j => by simp only [Pi.single_apply]; split_ifs <;> linarith) (by linarith)

theorem tendsto_under_plain {s : α → Multiset Member} (d : ∀ i, Tendsto (fun n => Member.degree (s n) i) l (𝓝 0)) :
    Tendsto (fun n => Q.plain (s n)) l (under 𝓢 0) := tendsto_of_addsAll fun ε e => by
  obtain ⟨δ, p, h⟩ := (eventually_raises S e).exists_gt
  filter_upwards [eventually_all.2 fun i => (d i).eventually_le_const p] with n k
  simpa using (h _ (.prod k)).plain F

theorem IsAlg.hull_mul_eq (h : IsAlg 𝓢 T) {Z} (x : Q.IsLattice v Z X) (y : Q.IsLattice 𝓢.w Z Y) (m : v ∈ ({𝓢.w, 𝓢.g} : Set _)) (l : 0 ≤ Λ) :
    (T * X).hull v Λ = (T * Y).hull 𝓢.w Λ := by
  obtain ⟨A, -, -, e⟩ := h.exists_evaluates F
  have ⟨g, i⟩ : Q.IsGeneric v ∧ v.ae ≤ (𝓢.w + 𝓢.g).ae := by obtain rfl | rfl := m; exacts [⟨F.generic, ae_left⟩, ⟨F.gauss, ae_right⟩]
  rw [((e.isLattice.of_le i).mul x).hull_eq_rawHull g, ((e.isLattice.of_le ae_left).mul y).hull_eq_rawHull F.generic]

theorem eventually_hull_mul (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e : 0 < ε) (z : Z.Over S.const ⊤) (m : v ∈ ({𝓢.w, 𝓢.g} : Set _)) : ∀ᶠ X in pads 𝓢 a,
    ∀ Y, Q.IsLattice v (sysOver S f Z) Y → (X.1 * Y).hull v (Λ * X.2) ≤ (S.hull Z a Λ + ε) * (X.2 * (𝓢.w X.1.rank * Z.rank)) := by
  obtain ⟨η, (q : 0 < η), (k : S.hull Z _ Λ ≤ S.hull Z a Λ + _), s⟩ := (eventually_mem_nhdsWithin.and ((eventually_hull_le (V := S.variety) z p l (half_pos e)).and
    (small (· * Λ) (ε / 2)))).exists
  obtain ⟨M, w, -⟩ := F.generic.exists_isLattice (over_sysOver S f z)
  filter_upwards [eventually_absorbs (y := (a · + η)) {Z} q fun _ => lt_add_of_pos_right _ q] with X h Y y
  have := h.pos; have := h.isAlg.pos; have := z.pos
  grw [h.isAlg.hull_mul_eq F y w m (by positivity), h.hull (by simp) z w l, k, s, add_assoc, add_halves]

theorem eventually_hull_add (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e : 0 < ε) (z : Z.Over S.const ⊤) : ∀ᶠ X in pads 𝓢 a, ∀ Y, Q.IsLattice 𝓢.w (sysOver S f Z) Y →
    IsAlg 𝓢 Y → (X.1 * Y).hull (𝓢.w + 𝓢.g) (Λ * X.2) ≤ (S.hull Z a (2 * Λ) + ε) * (X.2 * (𝓢.w X.1.rank * Z.rank)) := by
  filter_upwards [eventually_hull_mul F (Λ := 2 * Λ) p (by positivity) e z (.inl rfl), eventually_pos] with X h ⟨x, _⟩ Y w y
  rw [(x.mul y).hull_add F, ← mul_assoc]; exact h Y w

theorem eventually_hull_pad (z : Z.Over S.const ⊤) (w : Q.IsLattice 𝓢.w (sysOver S f Z) Y) (y : IsAlg 𝓢 Y) : ∀ ξ > 0, ∃ C, ∀ a ≥ C, ∀ b ≥ C,
    ∀ᶠ X in pads 𝓢 ![b, a], (Y * X.1).hull (𝓢.w + 𝓢.g) (a * b / ξ * X.2) ≤ (1 + ξ) * (a * b) * (X.2 * 𝓢.w (Y * X.1).rank) := fun ξ p => by
  obtain ⟨η, (q : 0 < η), s⟩ := (eventually_mem_nhdsWithin.and (small (fun η => (1 + η) ^ 2 + η * (2 / ξ) + η) (1 + ξ))).exists
  obtain ⟨C, c, r⟩ := exists_raises z q
  refine ⟨C / η, fun a ha b hb => ?_⟩
  have a0 := (div_pos c q).trans_le ha; have b0 := (div_pos c q).trans_le hb
  rw [ge_iff_le, div_le_iff₀ q] at ha hb
  have k : S.hull _ _ _ ≤ S.hull _ _ _ + _ := r.hull (y := ![b, a]) (y' := ![b + b * η, a + a * η]) (Λ := 2 * (a * b / ξ)) .one (by simp [*]) (by positivity)
  grw [mul_one, S.hull_one (by simp; constructor <;> positivity) (by positivity), min_le_left] at k
  filter_upwards [eventually_hull_add F (a := ![b, a]) (Λ := a * b / ξ) (ε := η * (a * b)) (by simp [*]) (by positivity) (by positivity) z, eventually_pos] with X h ⟨x, _⟩
  have := x.pos; have := z.pos
  grw [mul_comm Y, h Y w y, k, x.mean_mul, w.mean_rank F.generic, rank_sysOver, ← s]
  exact le_of_eq (by simp only [Fin.prod_univ_two, Matrix.cons_val]; ring)

end RankTwoForms.Heights.ExactFrameFilter
