import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Basic
import Mathlib.Analysis.Convex.Continuous

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {U : Set P} {u : ℝ → P → ℝ}

open Classical in
def pointAt (x : Var P → Cl) : P := have := Leaf.nonempty (P := P); Function.invFun coord x

@[simp] theorem pointAt_coord (z : P) : pointAt (coord z) = z := have := Leaf.nonempty (P := P); Function.leftInverse_invFun coord_injective z

theorem coord_pointAt {x : Var P → Cl} (h : ∃ z : P, coord z = x) : coord (pointAt x) = x := by obtain ⟨z, rfl⟩ := h; simp

theorem exists_norm_eq_rpow {M : ℕ} (p : 0 < M) : ∃ π : Cl, ‖π‖ = (ℓ : ℝ) ^ (-(M : ℝ)⁻¹) := by
  obtain ⟨π, e⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) p
  exact ⟨π, by rw [Real.rpow_neg_eq_inv_rpow, ← norm_ell, ← e, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) p.ne']⟩

theorem IsSuper.circles {z : P} {ρ ρ' : Var P → ℝ} {θ θ' a b t : ℝ} (h : IsSuper (polydisc z ρ) u) (w : walls (P := P) = ∅) (l : ρ' ≤ ρ) (p : 0 ≤ θ)
    (p' : 0 ≤ θ') (ha : ∀ y ∈ polydisc z ρ, a ≤ u θ y) (hb : ∀ y ∈ polydisc z ρ', b ≤ u θ' y) (m : t ∈ Icc 0 1) :
    ∀ y ∈ polydisc z fun v => (1 - t) * ρ v + t * ρ' v, (1 - t) * a + t * b ≤ u ((1 - t) * θ + t * θ') y := by
  obtain rfl | t₀ := m.1.eq_or_lt
  · simpa
  obtain rfl | t₁ := m.2.eq_or_lt
  · simpa
  intro y my
  have sub {ρ'} (l : ρ' ≤ ρ) : polydisc z ρ' ⊆ polydisc z ρ := fun y m v => (m v).trans_le (Real.rpow_le_rpow_of_exponent_le one_lt_l.le (l v))
  have fl {x : ℝ} (p : 0 ≤ x) : Tendsto (fun M : ℕ => (⌊x * M⌋₊ / M : ℝ)) atTop (𝓝 x) := (tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop
  have co : ContinuousAt (fun t => u (θ + t * (θ' - θ)) y) t := by
    obtain rfl | n := eq_or_ne θ θ'
    · simpa using continuousAt_const
    have c := (h.concave y (sub (fun v => by nlinarith [l v]) my)).continuousOn_interior
    rw [interior_Ici] at c
    exact (c.continuousAt (Ioi_mem_nhds (by rcases n.lt_or_gt with k | k <;> nlinarith))).comp (f := fun t => θ + t * (θ' - θ)) (by fun_prop)
  suffices a + t * (b - a) ≤ u (θ + t * (θ' - θ)) y by convert this using 1 <;> ring_nf
  refine le_of_tendsto_of_tendsto (((fl m.1).mul_const _).const_add _) (co.tendsto.comp (fl m.1)) ?_
  have ev (s : ℝ) (v) : ∀ᶠ M : ℕ in atTop, ‖coord y v - coord z v‖ * (ℓ : ℝ) ^ ((⌊t * M⌋₊ / M - s) * (⌊(ρ v - ρ' v) * M⌋₊ / M)) < (ℓ : ℝ) ^ (ρ v - s * (ρ v - ρ' v)) := by
    refine ((tendsto_const_nhds.rpow (((fl m.1).sub_const s).mul (fl (sub_nonneg.2 (l v)))) (.inl l_pos.ne')).const_mul _).eventually_lt_const ?_
    exact (mul_lt_mul_of_pos_right (my v) (Real.rpow_pos_of_pos l_pos _)).trans_eq (by rw [← Real.rpow_add l_pos]; ring_nf)
  filter_upwards [eventually_all.2 (ev 0), eventually_all.2 (ev 1), (fl m.1).eventually (Ioo_mem_nhds t₀ t₁), eventually_gt_atTop 0] with M out inn k M₀
  dsimp only [Function.comp_apply]
  generalize ⌊t * M⌋₊ = j at *
  obtain ⟨e, he⟩ : ∃ e : Var P → ℕ, ∀ v, ⌊(ρ v - ρ' v) * M⌋₊ = e v := ⟨_, fun _ => rfl⟩
  simp only [he, zero_mul, one_mul, sub_sub_cancel, sub_zero] at out inn
  obtain ⟨π, n⟩ := exists_norm_eq_rpow (mul_pos M₀ M₀)
  have q : 0 < ‖π‖ := n ▸ Real.rpow_pos_of_pos l_pos _
  have ne := norm_pos_iff.1 q
  have lt : ‖π‖ < 1 := n ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_l (neg_neg_of_pos (by positivity))
  let c (s : Cl) : P := pointAt fun v => coord z v + (coord y v - coord z v) * ((π ^ j)⁻¹ * s) ^ e v
  have ec (s) : coord (c s) = fun v => coord z v + (coord y v - coord z v) * ((π ^ j)⁻¹ * s) ^ e v := coord_pointAt ((exists_coord _).2 (by simp [w]))
  have bd (i : ℕ) (s) (l : ‖s‖ ≤ ‖π‖ ^ i) (v) : ‖coord (c s) v - coord z v‖ ≤ ‖coord y v - coord z v‖ * (ℓ : ℝ) ^ ((j / M - i / M) * (e v / M) : ℝ) := by
    simp only [ec, add_sub_cancel_left, norm_mul, norm_pow, norm_inv]; grw [l]
    simp only [n, ← Real.rpow_mul_natCast l_pos.le, ← Real.rpow_neg l_pos.le, ← Real.rpow_add l_pos]
    apply le_of_eq; push_cast; ring_nf
  have C : IsCurve {s | ‖s‖ ≤ 1} (polydisc z ρ) c := ⟨fun s l v => (bd 0 s l v).trans_lt (by simpa using out v), fun v => by simp only [ec]; fun_prop⟩
  have := Steps.chain (h.steps C ne lt) (a := 0) (b := 1) ne lt (fun s m => h.nonneg _ (C.mem s m)) (M := M) (k := j) (A := a) (B := b) p p'
    (fun s _ l => by simp [l.le]) (gauss_norm.mono fun s u => by simpa [u] using ha _ (C.mem s u.le)) (gauss_norm.mono fun s u =>
      ⟨by simpa [u] using pow_le_one₀ q.le lt.le, hb _ fun v => (bd M _ (by simp [u]) v).trans_lt (by simpa [M₀.ne'] using inn v)⟩)
    (by simpa [M₀] using k.1) (by simpa [div_lt_one, M₀] using k.2) norm_one
  simpa [c, ne] using this.2

theorem IsSuper.schwarz {z : P} {ρ ν : Var P → ℝ} {θ a b κ s C : ℝ} (h : IsSuper (polydisc z ρ) u) (w : walls (P := P) = ∅) (n : ∀ v, 0 < ν v)
    (p : 0 ≤ θ) (q : 0 ≤ s) (ha : ∀ y ∈ polydisc z ρ, a ≤ u θ y) (hb : ∀ᶠ t in atTop, ∀ y ∈ polydisc z fun v => -C - t * ν v, κ * t - b ≤ u t y) :
    ∀ y ∈ polydisc z fun v => ρ v - s * ν v, a + κ * s ≤ u (θ + s) y := fun y m => by
  have lim (x y : ℝ) : Tendsto (fun t => x + s / t * y) atTop (𝓝 x) := by simpa using ((tendsto_id.const_div_atTop s).mul_const y).const_add x
  have top := tendsto_atTop_add_const_left atTop θ tendsto_id
  refine le_of_tendsto (lim _ (κ * θ - b - a)) ?_
  filter_upwards [top.eventually hb, eventually_gt_atTop s, eventually_all.2 fun v => (top.atTop_mul_const (n v)).eventually_ge_atTop (-C - ρ v),
    eventually_all.2 fun v => (tendsto_const_nhds.rpow (lim _ (-C - θ * ν v - ρ v)) (.inl l_pos.ne')).eventually_const_lt (m v)] with t hb l le m
  have t₀ := q.trans_lt l
  dsimp only [id] at hb le
  convert h.circles (t := s / t) w (fun v => by linarith [le v]) p (by positivity) ha hb ⟨by positivity, (div_le_one t₀).2 l.le⟩ y
    (fun v => (m v).trans_eq (by congr 1; field_simp; ring)) using 1
  · field_simp; ring
  · congr 1; field_simp; ring

theorem norm_nat_le (k : ℕ) : ‖(k : Cl)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ k

theorem norm_digit_sub {i j : ℕ} (h : i < ℓ) (k : j < ℓ) (n : i ≠ j) : ‖(i : Cl) - j‖ = 1 := by
  rw [show (i : Cl) - j = algebraMap ℚ_[ℓ] Cl (i - j : ℤ) by simp, norm_algebraMap']
  refine (Padic.norm_int_le_one _).eq_of_not_lt fun l => n ?_
  have := Int.eq_zero_of_abs_lt_dvd (Padic.norm_intCast_lt_one_iff.1 l) (abs_lt.2 (by omega)); omega

theorem IsSuper.remez_line {θ a : ℝ} (h : IsSuper U u) (p : 0 ≤ θ) (J : ℕ) {c : Cl → P} {L : ℝ} (C : IsCurve {t | ‖t‖ ≤ ℓ} U c)
    (hL : ∀ t : Cl, ‖t‖ ≤ ℓ → L ≤ u θ (c t)) (ha : ∀ (k : ℕ) (t : Cl), ‖t‖ ≤ 1 → a ≤ u θ (c (k + ℓ ^ J * t))) {x : Cl} (m : ‖x‖ ≤ 1) : (L + a) / 2 ≤ u θ (c x) := by
  have one := one_lt_l
  induction J generalizing c L x with
  | zero => have := ha 0 x m; simp only [Nat.cast_zero, pow_zero, one_mul, zero_add] at this; linarith [hL x (m.trans one.le)]
  | succ J i =>
    obtain l | l := le_total a L
    · linarith [hL x (m.trans one.le)]
    let A := ⨅ x : {x : Cl // ‖x‖ ≤ 1}, u θ (c x)
    have le (x) (m : ‖x‖ ≤ 1) : A ≤ u θ (c x) := ciInf_le_of_le ⟨L, forall_mem_range.2 fun x => hL _ (x.2.trans one.le)⟩ ⟨x, m⟩ le_rfl
    have sub (k : ℕ) (t : Cl) (l : ‖t‖ ≤ ℓ) : ‖k + ℓ * t‖ ≤ 1 := ultrametric_norm_add_le₇ (norm_nat_le k) (by simpa using inv_mul_le_one_of_le₀ l l_pos.le)
    have child (k : ℕ) (x) := @i (fun t => c (k + ℓ * t)) A ⟨fun t m => C.mem _ ((sub k t m).trans one.le), fun v =>
      ((C.affine k ℓ).rat v).mono fun t m => (sub k t m).trans one.le⟩ (fun t m => le _ (sub k t m))
      (fun j t m => by convert ha (k + ℓ * j) t m using 3; push_cast; ring) x
    have : Nonempty {x : Cl // ‖x‖ ≤ 1} := ⟨x, m⟩
    have key : (L + ℓ * ((A + a) / 2)) / (ℓ + 1) ≤ A := le_ciInf fun x => by
      refine (h.le_of_eventually (a := 0) (b := 1) C x.2 (fun t l => by simpa using (ultrametric_norm_add_le₇ l.le x.2).trans one.le) p ?_).trans (by simp)
      filter_upwards [gauss_norm, (Finset.range ℓ).eventually_all.2 fun k _ => gauss_sub (norm_nat_le k)] with x n k
      refine ⟨by simpa [n] using one.le, (div_le_iff₀' (by positivity)).2 ?_⟩
      simpa using h.steps C l_ne norm_l_lt (Finset.range ℓ) (↑) 0 1 x θ θ L (fun _ => θ) (fun _ => (A + a) / 2) n.le (fun j m => ⟨k j m, p⟩)
        (fun _ m _ m' => norm_digit_sub (Finset.mem_range.1 m) (Finset.mem_range.1 m')) p (by simp; ring) (fun t l _ => by simpa using l.le)
        (gauss_norm.mono fun t n => ⟨by simp [n], hL _ (by simp [n])⟩) fun k _ => gauss_norm.mono fun t n => by
          simpa using And.intro ((sub k t (n ▸ one.le)).trans one.le) (child k t n.le)
    rw [div_le_iff₀ (by positivity)] at key
    have : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
    grw [← le x m]; nlinarith

theorem IsSuper.remez {ι : Type} [Fintype ι] {θ a L : ℝ} (h : IsSuper U u) (p : 0 ≤ θ) (J : ℕ) (φ : (ι → Cl) → P)
    (C : ∀ T (x : Cl → ι → Cl), (∀ t ∈ T, ∀ v, ‖x t v‖ ≤ ℓ) → (∀ v, RatOn T (x · v)) → IsCurve T U fun t => φ (x t))
    (hL : ∀ x : ι → Cl, (∀ v, ‖x v‖ ≤ ℓ) → L ≤ u θ (φ x)) (ha : ∀ (k : ι → ℕ) (x : ι → Cl), (∀ v, ‖x v‖ ≤ 1) → a ≤ u θ (φ fun v => k v + ℓ ^ J * x v))
    {x : ι → Cl} (m : ∀ v, ‖x v‖ ≤ 1) : L + (a - L) / 2 ^ Fintype.card ι ≤ u θ (φ x) := by
  classical
  suffices ∀ (s : Finset ι) (x : ι → Cl), (∀ v, ‖x v‖ ≤ 1) → (∀ v ∉ s, ∃ (k : ℕ) (t : Cl), ‖t‖ ≤ 1 ∧ x v = k + ℓ ^ J * t) → L + (a - L) / 2 ^ s.card ≤ u θ (φ x) from
    this .univ x m (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro x _ e; choose k t l e using fun v => e v (by simp); simpa [← e] using ha k t l
  | insert v s n i =>
    intro x m e
    have bd {r : ℝ} (o : 1 ≤ r) (t : Cl) (l : ‖t‖ ≤ r) (w) : ‖Function.update x v t w‖ ≤ r := by
      rw [Function.update_apply]; split; exacts [l, (m w).trans o]
    have := h.remez_line p J (C {t | ‖t‖ ≤ ℓ} (Function.update x v) (bd one_lt_l.le) fun w => by
      by_cases e : w = v <;> simp only [Function.update_apply, e, ite_true, ite_false] <;> fun_prop) (fun t l => hL _ (bd one_lt_l.le t l))
      (fun k t l => i _ (bd le_rfl _ (ultrametric_norm_add_le₇ (norm_nat_le k) (by grw [norm_mul, norm_pow, l, norm_nat_le]; simp))) fun w m => by
        obtain rfl | d := eq_or_ne w v
        exacts [⟨k, t, l, by simp⟩, by simpa [d] using e w (by simp [d, m])]) (m v)
    rw [Function.update_eq_self] at this
    rw [Finset.card_insert_of_notMem n]; exact le_trans (le_of_eq (by ring)) this

end SteinbergForms.Length
