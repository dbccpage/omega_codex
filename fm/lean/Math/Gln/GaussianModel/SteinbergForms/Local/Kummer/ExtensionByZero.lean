import Gln.GaussianModel.SteinbergForms.Local.Kummer.PolydiscCover
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.HadamardInequality

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka norm_add_le' norm_sub_le' norm_eq_of_lt)

variable [SteinbergRankThree.Datum] {σ : Scale} {n a : ℕ} {S α β : Type} {κ μ : σ → Type} {𝕜 𝕜' : Coef} {θ : ℝ}

def ring (𝕜 : Coef) (s : Set (S → Cl)) : Subring (S → Cl) := (Algebra.adjoin 𝕜.int s).toSubring

theorem ring_le {s : Set (S → Cl)} {R} : ring 𝕜 s ≤ R ↔ (∀ c ∈ 𝕜.int, (fun _ => c) ∈ R) ∧ s ⊆ R := by
  rw [ring, Algebra.adjoin_eq_ring_closure, Subring.closure_le, Set.union_subset_iff, Set.range_subset_iff, Subtype.forall]; rfl

theorem const_ring {s : Set (S → Cl)} {c} (m : c ∈ 𝕜.int) : (fun _ => c) ∈ ring 𝕜 s := (ring_le.1 le_rfl).1 c m

theorem PolyOn.of_polyMat [Finite α] {U : Set S} {G} {m : PolyMat σ α μ κ} (h : m.IsInt) {g : α → S → Cl} (k : ∀ v, g v ∈ G) :
    PolyOn U G fun z => m.eval (g · z) :=
  let ⟨𝕜, h⟩ := h
  ⟨(Set.finite_range g).toFinset, 𝕜, by simpa [Set.range_subset_iff], fun i u v => ⟨(m i u v).eval₂ (Pi.constRingHom S Cl) g,
    MvPolynomial.eval₂_mem (fun d _ => const_ring (h i u v d)) fun _ => Algebra.subset_adjoin (by simp),
    fun z _ => by simp [PolyMat.eval, MvPolynomial.eval_eq, MvPolynomial.eval₂_eq]⟩⟩

theorem PolyOn.onFactor {U : Set S} {G} {κ : β → σ → Type} {b} {m : S → ∀ i, Matrix (μ i) (κ b i) Cl} (h : PolyOn U G m) :
    PolyOn U G fun z => onFactor κ b (m z) :=
  let ⟨s, 𝕜, g, h⟩ := h
  ⟨s, 𝕜, g, fun i u v => by simp only [Local.onFactor, of_apply]; split_ifs; exacts [h .., ⟨0, zero_mem _, fun _ _ => rfl⟩]⟩

variable {U : Set (Shtuka Cl n)} {G : Set (Shtuka Cl n → Cl)} {ω : Shtuka Cl n → ℝ} {z : Shtuka Cl n}

def regular (z : Shtuka Cl n) : Subring (Shtuka Cl n → Cl) where
  carrier := {f | ‖f z‖ ≤ 1 ∧ Tendsto f (near z) (𝓝 (f z))}
  zero_mem' := ⟨by simp, tendsto_const_nhds⟩
  one_mem' := ⟨by simp, tendsto_const_nhds⟩
  neg_mem' h := ⟨by simpa using h.1, h.2.neg⟩
  add_mem' h k := ⟨norm_add_le' h.1 k.1, h.2.add k.2⟩
  mul_mem' h k := ⟨(norm_mul_le_of_le h.1 k.1).trans_eq (one_mul _), h.2.mul k.2⟩

theorem eventually_cut {f : S → Cl} {l x} {c : Cl} (t : Tendsto f l (𝓝 x)) (z : c ≠ 0) : ∀ᶠ y in l, ‖c‖ ≤ ‖f y‖ ∨ ‖c‖ ≤ ‖x‖ → ‖f y‖ = ‖x‖ :=
  ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_lt_const (norm_pos_iff.2 z)).mono fun y d h =>
    h.elim (fun h => (norm_eq_of_lt (norm_sub_rev _ x ▸ d.trans_le h)).symm) fun h => norm_eq_of_lt (d.trans_le h)

theorem regular_congr {f g} (h : g ∈ regular z) (e : U.EqOn f g) (m : U ∈ near z) : f ∈ regular z :=
  ⟨e (pure_le_near z m) ▸ h.1, e (pure_le_near z m) ▸ h.2.congr' (mem_of_superset m e.symm)⟩

theorem IsChart.regular (h : IsChart a U G ω) (m : z ∈ U) : z ∈ box n a ∧ U ∈ near z ∧ 0 ≤ ω z ∧ G ⊆ regular z := by
  induction h with
  | base => exact ⟨m, box_mem_near m, le_rfl, fun f h => ⟨h.2 z m, tendsto_poly h.1.choose_spec⟩⟩
  | @cut U G ω f c _ g x y ih =>
    obtain ⟨b, u, w, r⟩ := ih m.1
    obtain ⟨g, k, e⟩ := g
    have k := regular_congr (Subring.closure_le.2 r k) e u
    have p := (norm_pos_iff.2 x).trans_le m.2
    exact ⟨b, inter_mem u ((eventually_cut k.2 x).mono fun _ h => m.2.trans (h (.inr m.2)).ge),
      add_nonneg w (Real.logb_nonneg_of_base_lt_one (norm_pos_iff.2 x) y p k.1),
      Set.insert_subset ⟨by simpa [div_le_one p] using m.2, tendsto_const_nhds.div k.2 (norm_pos_iff.1 p)⟩ r⟩

theorem IsChart.tendsto (h : IsChart a U G ω) {f} (g : f ∈ G) (m : z ∈ U) : Tendsto f (near z) (𝓝 (f z)) := ((h.regular m).2.2.2 g).2

theorem IsChart.norm_le (h : IsChart a U G ω) {f} (g : f ∈ G) (m : z ∈ U) : ‖f z‖ ≤ 1 := ((h.regular m).2.2.2 g).1

theorem IsChart.ring_le (h : IsChart a U G ω) {s} (g : s ⊆ G) (m : z ∈ U) : ring 𝕜 s ≤ Kummer.regular z :=
  Kummer.ring_le.2 ⟨fun _ h => ⟨h.2, tendsto_const_nhds⟩, g.trans (h.regular m).2.2.2⟩

theorem ring_int {s : Set (S → Cl)} {f z} (m : f ∈ ring 𝕜 s) (l : 𝕜 ≤ 𝕜') (h : ∀ g ∈ s, g z ∈ 𝕜'.int) : f z ∈ 𝕜'.int :=
  (ring_le (R := 𝕜'.int.comap (Pi.evalRingHom _ z))).2 ⟨fun _ h => int_mono l h, h⟩ m

theorem PolyOn.isInt {m : Shtuka Cl n → ∀ i, Matrix (μ i) (κ i) Cl} (p : PolyOn U G m) (h : IsChart a U G ω) (u : z ∈ U) : IsInt (m z) := by
  obtain ⟨s, 𝕜, g, p⟩ := p
  refine ((eventually_ge_atTop 𝕜).and (s.eventually_all.2 fun f _ => Coef.eventually_mem (f z))).exists.imp fun 𝕜' k i x y => ?_
  obtain ⟨f, r, e⟩ := p i x y
  exact Set.mem_of_eq_of_mem (e u) (ring_int r k.1 fun f m => ⟨k.2 f m, h.norm_le (g m) u⟩)

theorem exists_cut {R : Subring (S → Cl)} {U : Set S} {f g F : S → Cl} {c : Cl} (b : ∀ f ∈ R, ∀ z ∈ U, ‖f z‖ ≤ 1) (m : g ∈ R) (e : U.EqOn f g)
    (k : (fun _ => c) ∈ R) (x : c ≠ 0) (h : F ∈ (Polynomial.eval₂RingHom R.subtype (c / f ·)).range) (M : ℕ) :
    ∃ F' ∈ R, ∀ z ∈ U, ‖F' z - (if ‖c‖ ≤ ‖f z‖ then f z ^ M else 0) * F z‖ ≤ ‖c‖ ^ M := by
  obtain ⟨p, rfl⟩ := h
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    obtain ⟨⟨F, m, h⟩, F', m', k⟩ := And.intro h k
    exact ⟨_, add_mem m m', fun z u => by simpa only [map_add, Pi.add_apply, mul_add, add_sub_add_comm] using norm_add_le' (h z u) (k z u)⟩
  | monomial d A =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Pi.mul_apply, Pi.pow_apply, Subring.coe_subtype, div_pow]
    have n {z} (l : ‖c‖ ≤ ‖f z‖) : f z ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 x).trans_le l)
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := (le_total d M).imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
    · refine ⟨_, mul_mem A.2 (mul_mem (pow_mem k d) (pow_mem m j)), fun z u => ?_⟩
      simp only [Pi.mul_apply, Pi.pow_apply, ← e u]
      split_ifs with l
      · rw [sub_eq_zero.2 (by have := n l; field_simp; ring), norm_zero]; positivity
      · simp only [zero_mul, sub_zero, norm_mul, norm_pow]; grw [b A A.2 z u, (not_le.1 l).le, one_mul, pow_add]
    · refine ⟨0, zero_mem _, fun z u => ?_⟩
      split_ifs with l
      · have := norm_pos_iff.2 (n l)
        simp only [Pi.zero_apply, zero_sub, norm_neg, norm_mul, norm_div, norm_pow, pow_add]
        grw [b A A.2 z u, pow_le_pow_left₀ (norm_nonneg _) l j]; field_simp; rfl
      · simp

variable (a U G ω θ) in
structure Cutoff (g : Shtuka Cl n → σ → Cl) : Prop where
  le (z i) : ‖g z i‖ ≤ 1
  zero : ∀ z ∉ U, g z = 0
  large : ∀ z ∈ U, ∃ C, ∀ i, small (θ * ω z) i ≤ C * ‖g z i‖
  const : ∀ z ∈ box n a, ∀ᶠ y in near z, ∀ i, ‖g y i‖ = ‖g z i‖
  poly (s : Finset (Shtuka Cl n → Cl)) (𝕜) : ↑s ⊆ G → ∃ (s' : Finset (Shtuka Cl n → Cl)) (𝕜' : Coef), ↑s' ⊆ generators n a ∧
    ∀ i, ∀ f ∈ ring 𝕜 s, ∃ f' ∈ ring 𝕜' s', ∀ z ∈ box n a, ‖f' z - g z i * f z‖ ≤ small θ i

theorem exists_finset {G : Set (S → Cl)} {g} (h : g ∈ Subring.closure G) : ∃ s : Finset (S → Cl), ↑s ⊆ G ∧ g ∈ Subring.closure (s : Set (S → Cl)) := by
  classical
  induction h using Subring.closure_induction with
  | mem x m => exact ⟨{x}, by simpa, Subring.subset_closure (by simp)⟩
  | zero | one => exact ⟨∅, by simp⟩
  | neg _ _ h => simpa
  | add _ _ _ _ h k | mul _ _ _ _ h k =>
    obtain ⟨⟨s, a, b⟩, t, c, d⟩ := And.intro h k
    refine ⟨s ∪ t, by simp [a, c], ?_⟩
    have b := Subring.closure_mono (Finset.coe_subset.2 (s.subset_union_left (s₂ := t))) b
    have d := Subring.closure_mono (Finset.coe_subset.2 (s.subset_union_right (s₂ := t))) d
    first | exact add_mem b d | exact mul_mem b d

theorem IsChart.exists_cut (h : IsChart a U G ω) {f g} {c : Cl} (k : g ∈ Subring.closure G) (e : U.EqOn f g) (x : c ≠ 0) (y : ‖c‖ ≤ 1)
    {s : Finset (Shtuka Cl n → Cl)} (l : ↑s ⊆ insert (c / f ·) G) : ∃ (t : Finset (Shtuka Cl n → Cl)) (𝕜' : Coef), ↑t ⊆ G ∧
      ∀ F ∈ ring 𝕜 s, ∀ M : ℕ, ∃ F' ∈ ring 𝕜' t, ∀ z ∈ U, ‖F' z - (if ‖c‖ ≤ ‖f z‖ then f z ^ M else 0) * F z‖ ≤ ‖c‖ ^ M := by
  classical
  obtain ⟨t, u, k⟩ := exists_finset k
  obtain ⟨𝕜', k₁, k₂⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_mem c)).exists
  have v : ↑(t ∪ s.erase (c / f ·)) ⊆ G := by simpa [u] using l
  refine ⟨_, 𝕜', v, fun F m => Kummer.exists_cut (fun f m z u => (h.ring_le v u m).1)
    (Subring.closure_le.2 (fun _ m => Algebra.subset_adjoin (Finset.mem_union_left _ m)) k) e (const_ring ⟨k₂, y⟩) x ?_⟩
  have o {R : Subring (Shtuka Cl n → Cl)} {g} (m : g ∈ R) : g ∈ (Polynomial.eval₂RingHom R.subtype (c / f ·)).range := ⟨.C ⟨g, m⟩, Polynomial.eval₂_C ..⟩
  refine Kummer.ring_le.2 ⟨fun c m => o (const_ring (int_mono k₁ m)), fun g m => ?_⟩ m
  obtain rfl | e := eq_or_ne g (c / f ·)
  exacts [⟨.X, Polynomial.eval₂_X ..⟩, o (Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨e, m⟩)))]

variable (σ) in
theorem IsChart.exists_cutoff (h : IsChart a U G ω) (p : 0 ≤ θ) : ∃ g : _ → σ → Cl, Cutoff a θ U G ω g := by
  classical
  induction h with
  | base =>
    exact ⟨fun z _ => if z ∈ box n a then 1 else 0, by intros; split_ifs <;> simp, by simp +contextual [Pi.zero_def], fun z m => ⟨1, by simp [m, small]⟩,
      fun z m => Eventually.mono (box_mem_near m) fun y (k : y ∈ box n a) => by simp [m, k],
      fun s 𝕜 l => ⟨s, 𝕜, l, fun i f m => ⟨f, m, by simp +contextual [(small_gt ..).le]⟩⟩⟩
  | @cut U G ω f c h k x y ih =>
    obtain ⟨⟨g, ih⟩, f₀, k, e⟩ := And.intro ih k
    have c0 := norm_pos_iff.2 x
    obtain ⟨γ, w⟩ := Bop.exists_rpow c0
    have γ0 : 0 < γ := neg_lt_zero.1 ((Real.rpow_lt_rpow_left_iff ell_gt).1 (by rwa [w, Real.rpow_zero]))
    have sm (t) (i : σ) : small t i = ‖c‖ ^ (t / γ * σ.N i) := by rw [← w, ← Real.rpow_mul Lengths.ell_pos.le, small]; field_simp
    have r {z} (m : z ∈ U) := regular_congr (Subring.closure_le.2 (h.regular m).2.2.2 k) e (h.regular m).2.1
    refine ⟨fun z i => g z i * if ‖c‖ ≤ ‖f z‖ then f z ^ many (θ / γ) i else 0, fun z i => ?_, fun z m => ?_, fun z m => ?_, fun z b => ?_, fun s 𝕜 l => ?_⟩
    · by_cases m : z ∈ U
      · grw [norm_mul, ih.le]; split_ifs <;> simp [pow_le_one₀, (r m).1]
      · simp [ih.zero z m]
    · ext; by_cases u : z ∈ U
      exacts [by simp [show ¬‖c‖ ≤ ‖f z‖ from (m ⟨u, ·⟩)], by simp [ih.zero z u]]
    · obtain ⟨C, l⟩ := ih.large z m.1
      have q := c0.trans_le m.2
      refine ⟨C / ‖f z‖, fun i => ?_⟩
      have : small (θ * Real.logb ‖c‖ ‖f z‖) i ≤ ‖f z‖ ^ ⌊θ / γ * σ.N i⌋₊ := by
        rw [sm, mul_comm θ, mul_div_assoc, mul_assoc, Real.rpow_mul c0.le, Real.rpow_logb c0 y.ne q, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge q (r m.1).1 (Nat.floor_le (by positivity))
      rw [mul_add, ← Lengths.small_mul]
      refine (mul_le_mul (l i) this (small_gt ..).le ((small_gt ..).le.trans (l i))).trans_eq ?_
      simp [m.2, many, pow_succ]; field_simp
    · by_cases m : z ∈ U
      · filter_upwards [ih.const z b, eventually_cut (r m).2 x] with y h k i
        simp only [norm_mul, h, apply_ite norm, norm_pow]; grind
      · filter_upwards [ih.const z b] with y h i; simp only [norm_mul, h]; simp [ih.zero z m]
    obtain ⟨t, 𝕜₁, v, key⟩ := h.exists_cut (𝕜 := 𝕜) k e x y.le l
    obtain ⟨s', 𝕜', o, d⟩ := ih.poly t 𝕜₁ v
    refine ⟨s', 𝕜', o, fun i F m => ?_⟩
    obtain ⟨F₁, m, d₁⟩ := key F m (many (θ / γ) i)
    refine (d i F₁ m).imp fun F' d => ⟨d.1, fun z b => ?_⟩
    by_cases m : z ∈ U
    · have : ‖c‖ ^ many (θ / γ) i ≤ small θ i := by
        rw [sm, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge c0 y.le (Nat.lt_succ_floor _).le
      convert norm_add_le' (d.2 z b) ((norm_mul_le_of_le (ih.le z i) ((d₁ z m).trans this)).trans_eq (one_mul _)) using 2; ring
    · simpa [ih.zero z m] using d.2 z b

end SteinbergForms.Local.Kummer
