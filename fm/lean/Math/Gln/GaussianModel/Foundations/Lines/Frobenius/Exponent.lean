import Gln.GaussianModel.Foundations.Lines.Frobenius.Shear

namespace GaussianFoundations.Lines.Frobenius
open Set
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {Y : L} {c e η μ : ℝ}
  {χ ψ : A.Point → A.Point} {s : Set A.Point}

structure Fits (χ : A.Point → A.Point) (s : Set A.Point) (μ c e η : ℝ) (Y : L) : Prop where
  lies : Lies {(r, 0), (r, 1)} Y
  ne : Y ≠ ⊥
  terms : ∀ p ∈ (pl A).terms Y, p.1 ≤ c + η ∧ |μ * p.1 + p.2 - e| ≤ η
  order : ∀ a ∈ s, Y ≤ total ((χ a).step 0) (a.step 1) (c - η)

theorem Fits.deg (h : Fits χ s μ c e η Y) : Y ≤ (A.tripod 0).deg (c + η) :=
  (Graded.terms_deg _ _ mk_zero_ne_mk_one).2 fun p m => (h.terms p m).1

theorem exists_const (b : A.Point) (hc : 0 ≤ c) (hη : 0 < η) : ∃ Y ≤ b.step 0 c, Fits (fun _ => b) univ 0 c 0 η Y := by
  have ne (k) {c} (hc : 0 ≤ c) : (A.tripod k).deg (c + η) ⊓ b.step k c ≠ ⊥ := fun e => by
    have : rank {(r, k)} ((A.tripod k).deg (c + η) ⊓ b.step k c) = _ := (b.graded k).rank_piece (c + η) hc
    exact (mul_pos A.unit_pos hη).not_ge (by simpa [e] using this)
  refine ⟨(A.tripod 0).deg (c + η) ⊓ b.step 0 c ⊓ (A.tripod 1).deg η, inf_le_left.trans inf_le_right, by legs, ?_, fun p m => ⟨?_, ?_⟩, fun a _ => ?_⟩
  · rw [Ne, Exact.inf_eq_bot {(r, 0)}]
    exact not_or.2 ⟨ne 0 hc, fun e => ne 1 le_rfl (by simp [e])⟩
  · exact (Graded.terms_deg _ _ mk_zero_ne_mk_one).1 (inf_le_left.trans inf_le_left) p m
  · simpa [abs_of_nonneg (Graded.terms_nonneg _ _ _ m).2] using (Graded.terms_deg' _ _ mk_zero_ne_mk_one).1 inf_le_right p m
  · exact le_total_of_total (le_trans (inf_le_inf inf_le_right (by simp [(a.flag 1).top])) (le_total_of_eq _ _ (add_zero c)))

def HasExponent (χ : A.Point → A.Point) (μ c : ℝ) : Prop := ∀ η > 0, ∃ e Y, Fits χ {0}ᶜ μ c e η Y

theorem HasExponent.one_le (h : HasExponent χ μ 1) (n : χ 1 ≠ 0) (pos : 0 < μ) : 1 ≤ μ := by
  by_contra! l
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 / μ + μ + 3)
  obtain ⟨e, Y, f⟩ := h η hη
  have d := ((A.about 0 (χ 1) n.symm).tripod 0).disjoint_sup (A.tripod 1) mk_zero_ne_mk_one (δ := 2 / μ * η) (s := e - η - μ * (1 + η))
    (c := μ * (1 + η) + 2 * η) (V := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 + η ∧ |μ * p.1 + p.2 - e| ≤ η})
    (fun a a' b ⟨_, _, u⟩ ⟨_, _, v⟩ => by rw [abs_le] at u v; rw [div_mul_eq_mul_div, le_div_iff₀ pos]; linarith [u.2, v.1])
    (fun p ⟨_, _, u⟩ => by rw [abs_le] at u; constructor <;> nlinarith)
  exact f.ne (le_bot_iff.1 (d ((pl A).le_of_terms fun p m => ⟨(Graded.terms_nonneg _ _ _ m).1, f.terms p m⟩)
    (le_sup_of_total (f.order 1 one_ne_zero) _ _)))

theorem HasExponent.const (h : HasExponent χ 0 1) {a} (ha : a ≠ 0) : χ a = χ 1 := by
  obtain ⟨e, Y, f⟩ := h (1 / 10) (by norm_num)
  have thin : Y ≤ (A.tripod 1).deg (e + 1 / 10) ⊓ (0 : A.Point).step 1 (e - 1 / 10) :=
    le_inf ((Graded.terms_deg' _ _ mk_zero_ne_mk_one).2 fun p m => by linarith [(abs_le.1 (f.terms p m).2).2])
      (((A.tripod 0).terms_x' (A.tripod 1).1 mk_zero_ne_mk_one).2 fun p m => by linarith [(abs_le.1 (f.terms p m).2).1])
  have deep {a} (ha : a ≠ 0) : Y ≤ (χ a).step 0 (7 / 10) := le_of_disjoint {(r, 1)} (X := a.step 1 (1 / 5)) (disjoint_steps ha.symm)
    (le_sup_of_le_left thin) ((le_sup_of_total (f.order a ha) _ _).trans (sup_comm ..).le)
  by_contra n
  exact f.ne (le_bot_iff.1 (disjoint_steps n (by norm_num) (le_inf f.deg (deep ha)) (deep one_ne_zero)))

variable [Infinite A.Point]

theorem Fits.shear (h : Fits χ s μ c e (η / 3) Y) (hη : 0 < η) :
    Fits (fun a => χ a * a) s (μ + 1) c (e + c) η (shear A (c + η / 3) (η / 3) Y) where
  lies := lies_shear A h.lies
  ne := by
    obtain ⟨p, m⟩ := (pl A).terms_nonempty.2 h.ne
    obtain ⟨u, m, -⟩ := terms_shear A (δ := η / 3) (by positivity) h.deg h.lies m
    exact (pl A).terms_nonempty.1 ⟨_, m⟩
  terms p m := by
    obtain ⟨u, m, a⟩ := of_terms_shear A m
    obtain ⟨b, c⟩ := h.terms _ m
    simp only [abs_le] at a b c ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  order a m := le_total_of_total (order_shear A (by positivity) (h.order a m))

theorem exists_monomial (b : A.Point) (n : ℕ) (hc : 0 ≤ c) (hη : 0 < η) : ∃ Y, Fits (fun a => b * a ^ n) univ n c (n * c) η Y := by
  induction n generalizing η with
  | zero => simpa using (exists_const b hc hη).imp fun _ => And.right
  | succ n ih =>
    obtain ⟨Y, f⟩ := ih (η := η / 3) (by positivity)
    exact ⟨_, by simpa [pow_succ, mul_assoc, add_mul] using f.shear hη⟩

namespace HasExponent

omit [Infinite A.Point] in
theorem congr {ν} (h : HasExponent χ μ c) (e : ∀ a ≠ 0, χ a = ψ a) (e' : μ = ν) : HasExponent ψ ν c := e' ▸ fun η hη =>
  let ⟨_, _, f⟩ := h η hη; ⟨_, _, f.lies, f.ne, f.terms, fun a m => e a m ▸ f.order a m⟩

theorem mul (h : HasExponent χ μ c) : HasExponent (fun a => χ a * a) (μ + 1) c := fun η hη =>
  let ⟨_, _, f⟩ := h (η / 3) (by positivity); ⟨_, _, f.shear hη⟩

theorem inv (h : HasExponent χ μ c) : HasExponent (fun a => χ a⁻¹) (-μ) c := fun η hη => by
  obtain ⟨e, Y, f⟩ := h η hη
  obtain ⟨w, hw⟩ : ∃ w, Y ≤ (A.tripod 1).deg w := ⟨e + η + |μ| * (c + η), (Graded.terms_deg' _ _ mk_zero_ne_mk_one).2 fun p m => by
    nlinarith [(f.terms p m).1, (abs_le.1 (f.terms p m).2).2, (Graded.terms_nonneg _ _ _ m).1, neg_abs_le μ, abs_nonneg μ]⟩
  obtain ⟨Z, lies, ne, terms, order⟩ := exists_reverse hw
  refine ⟨w - e, Z, lies, ne.not.2 f.ne, fun p m => (f.terms _ (terms p m)).imp id fun l => ?_, fun a m => ?_⟩
  · rw [← abs_neg]; convert l using 2; ring
  · simpa using order _ _ _ (inv_ne_zero m) (f.order a⁻¹ (inv_ne_zero m))

theorem zpow (h : HasExponent χ μ c) (n : ℤ) : HasExponent (fun a => χ a * a ^ n) (μ + n) c := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih.mul.congr (fun a m => by rw [zpow_add_one₀ m, mul_assoc]) (by push_cast; ring)
  | pred n ih => exact ih.inv.mul.inv.congr (fun a m => by rw [zpow_sub_one₀ m, inv_inv, mul_assoc]) (by push_cast; ring)

theorem eq_zpow (h : HasExponent χ μ 1) (n : χ 1 ≠ 0) : ∃ n : ℤ, μ = n ∧ ∀ a ≠ 0, χ a = χ 1 * a ^ n := by
  have k := h.zpow (-⌊μ⌋)
  have e : μ + (-⌊μ⌋ : ℤ) = 0 := le_antisymm (not_lt.1 fun l => by
    have := k.one_le (by simpa) l; push_cast at this; linarith [Int.lt_floor_add_one μ]) (by simp [Int.floor_le])
  refine ⟨⌊μ⌋, by push_cast at e; linarith, fun a m => ?_⟩
  rw [e] at k
  simpa [mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ m)] using k.const m

end HasExponent

theorem hasExponent_iff (n : χ 1 ≠ 0) : (∀ c > 0, HasExponent χ μ c) ↔ ∃ n : ℤ, μ = n ∧ ∀ a ≠ 0, χ a = χ 1 * a ^ n := by
  refine ⟨fun h => (h 1 one_pos).eq_zpow n, fun ⟨n, e, h⟩ c hc => ?_⟩
  have : HasExponent (fun _ => χ 1) 0 c := fun η hη =>
    let ⟨_, _, f⟩ := exists_const (χ 1) hc.le hη; ⟨_, _, f.lies, f.ne, f.terms, fun a _ => f.order a trivial⟩
  exact (this.zpow n).congr (fun a m => (h a m).symm) (by simp [e])

end GaussianFoundations.Lines.Frobenius
