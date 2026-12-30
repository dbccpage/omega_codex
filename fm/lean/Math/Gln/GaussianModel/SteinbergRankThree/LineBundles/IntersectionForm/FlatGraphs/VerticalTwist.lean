import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap

noncomputable section

namespace SteinbergRankThree.Bundles.Flat

open Half Half.Hs Set Filter Function IsUltrametricDist
open scoped NNReal MatrixGroups

variable [Datum] {P : Type} [Leaf P] {α : Type*} {ρ τ : P → ℝ≥0} {y z : Hs}

def Toric (ρ : P → ℝ≥0) : Prop :=
  ∀ R, ∃ s : Set (P → Cl), s.Finite ∧ (∀ u ∈ s, IsUnitFn u ∧ ∀ z, ‖u z‖₊ ≤ ρ z) ∧ ∀ z ∈ region P R, ∃ u ∈ s, ρ z ≤ ‖u z‖₊

theorem Toric.pos (h : Toric ρ) (z) : 0 < ρ z := by
  obtain ⟨R, m⟩ := exists_region z
  obtain ⟨s, -, a, b⟩ := h R
  obtain ⟨u, m, -⟩ := b z m
  exact (nnnorm_pos.2 ((a u m).1.3 z)).trans_le ((a u m).2 z)

theorem Toric.nef (h : Toric ρ) : Nef ⊥ ρ := fun R => by
  obtain ⟨s, f, a, b⟩ := h R
  lift s to Finset (P → Cl) using f
  exact ⟨s, fun u m => (a u m).1.1, fun z m => (Finset.sup_le fun u m => (a u m).2 z).antisymm
    ((b z m).elim fun u k => Finset.le_sup_of_le k.1 k.2)⟩

theorem Toric.isTrop (h : Toric ρ) : IsTrop fun z => Real.logb ℓ (ρ z) :=
  .of_greatest (f := fun (u : P → Cl) z => lg (u z)) fun R => (h R).imp fun _ ⟨f, a, b⟩ => ⟨f, fun u m => .lg (a u m).1, fun z m =>
    ⟨fun u m => (logb_le_iff (nnnorm_pos.2 ((a u m).1.3 z)) (h.pos z)).2 ((a u m).2 z),
      (b z m).imp fun u k => ⟨k.1, (logb_le_iff (h.pos z) (nnnorm_pos.2 ((a u k.1).1.3 z))).2 k.2⟩⟩⟩

theorem toric_of_isLUB [Nonempty α] {u : α → P → Cl} (h : ∀ a, IsUnitFn (u a)) (l : ∀ z B, ρ z ≤ B ↔ ∀ a, ‖u a z‖₊ ≤ B)
    (k : ∀ R, ∃ s : Set α, s.Finite ∧ ∀ a, ∀ z ∈ region P R, ∃ b ∈ s, ‖u a z‖₊ ≤ ‖u b z‖₊) : Toric ρ := fun R => by
  obtain ⟨s, f, k⟩ := k R
  refine ⟨u '' s, f.image _, forall_mem_image.2 fun a _ => ⟨h a, fun z => (l z _).1 le_rfl a⟩, fun z m => ?_⟩
  obtain ⟨b, n, x⟩ := s.exists_max_image (‖u · z‖₊) f ((k (Classical.arbitrary _) z m).imp fun _ => And.left)
  exact ⟨_, ⟨b, n, rfl⟩, (l ..).2 fun a => (k a z m).elim fun c e => e.2.trans (x c e.1)⟩

theorem nef_of_isLUB {ω : α → P → ℝ≥0} (n : Nef ⊥ ρ) (b : τ ≤ ρ) (h : ∀ a, Nef ⊥ (ω a)) (l : ∀ a z, ω a z ≤ τ z)
    (k : ∀ z B, (∀ a, ω a z ≤ B) → τ z ≤ B) : Nef ⊥ τ := n.of_sup b fun R z m B c => k z B fun a => by
  obtain ⟨s, f, e⟩ := h a R
  exact (e m).ge.trans (Finset.sup_le fun u x => c u ⟨f u x, fun y m => (Finset.le_sup (f := fun u : P → Cl => ‖u y‖₊) x).trans ((e m).trans_le (l a y))⟩)

theorem logb_sup {a b : ℝ≥0} (p : 0 < a) (q : 0 < b) : Real.logb ℓ (a ⊔ b : ℝ≥0) = Real.logb ℓ a ⊔ Real.logb ℓ b := by
  obtain l | l := le_total a b
  · rw [max_eq_right l, max_eq_right ((logb_le_iff p q).2 l)]
  · rw [max_eq_left l, max_eq_left ((logb_le_iff q p).2 l)]

theorem logb_inf {a b : ℝ≥0} (p : 0 < a) (q : 0 < b) : Real.logb ℓ (a ⊓ b : ℝ≥0) = Real.logb ℓ a ⊓ Real.logb ℓ b := by
  obtain l | l := le_total a b
  · rw [min_eq_left l, min_eq_left ((logb_le_iff p q).2 l)]
  · rw [min_eq_right l, min_eq_right ((logb_le_iff q p).2 l)]

abbrev Row : Type := {a : Fin 3 → ℚ_[ℓ] // a ≠ 0}

instance : Inhabited Row := ⟨Pi.single 2 1, by simp⟩

def cross (a : Row × Row) (z : Hs × Hs) : Cl := z.1.form a.1 * z.2.form a.2 * (z.2.form a.1 * z.1.form a.2)⁻¹

theorem isUnitFn_cross (a) : IsUnitFn (cross a) :=
  have h (a : Row) : IsUnitFn fun z : Hs => z.form a := have := a.2; ⟨by is_fn, by is_fn, by simpa⟩
  (((h _).comp isFn_fst).mul ((h _).comp isFn_snd)).mul (((h _).comp isFn_snd).mul ((h _).comp isFn_fst)).inv

theorem spread_le_iff_cross {B} : spread y z ≤ B ↔ ∀ a, ‖cross a (y, z)‖₊ ≤ B := by
  have e (a b : Row) : ‖cross (a, b) (y, z)‖₊ ≤ B ↔ ‖y.form a‖₊ * ‖z.form b‖₊ ≤ B * (‖z.form a‖₊ * ‖y.form b‖₊) := by
    simp only [cross, nnnorm_mul, nnnorm_inv]; exact mul_inv_le_iff₀ (by simp [a.2, b.2])
  simp only [spread_le_iff, Prod.forall, e, Subtype.forall]
  refine ⟨fun h a _ b _ => h a b, fun h a b => ?_⟩
  by_cases p : a = 0; · simp [p]
  by_cases q : b = 0; exacts [by simp [q], h a p b q]

theorem toric_spread : Toric fun z : Hs × Hs => spread z.1 z.2 := toric_of_isLUB isUnitFn_cross (fun _ _ => spread_le_iff_cross) fun R => by
  obtain ⟨S, f, h⟩ := exists_finite_rows R
  have f : {a : Row | a.1 ∈ S}.Finite := f.preimage Subtype.val_injective.injOn
  refine ⟨_, f.prod f, fun ⟨a, b⟩ ⟨y, z⟩ m => ?_⟩
  obtain ⟨m, n⟩ := mem_region_prod.1 m
  have k (a : Row) : ∃ b : Row, b.1 ∈ S ∧ ∃ c ≠ (0 : ℝ≥0), ∀ z ∈ region Hs R, ‖z.form b‖₊ = c * ‖z.form a‖₊ := by
    obtain ⟨c, p, e⟩ := exists_norm_smul a.2
    obtain ⟨b, s, e⟩ := h _ e
    exact ⟨⟨b, by rintro rfl; simpa [p, a.2] using e _ m⟩, s, ‖c‖₊, by simpa, fun z m => by rw [← e z m, map_smul, nnnorm_smul]⟩
  obtain ⟨a', s, c, p, e⟩ := k a
  obtain ⟨b', t, d, q, f⟩ := k b
  refine ⟨(a', b'), ⟨s, t⟩, le_of_eq ?_⟩
  simp only [cross, nnnorm_mul, nnnorm_inv, e y m, e z n, f y m, f z n]; field_simp

theorem nnnorm_sub_le_max' (a b : Cl) : ‖a - b‖₊ ≤ ‖a‖₊ ⊔ ‖b‖₊ := by simpa [sub_eq_add_neg] using nnnorm_add_le_max a (-b)

theorem nef_spread_mul_logGap : Nef ⊥ fun z : Hs × Hs => spread z.1 z.2 * logGap z.1 z.2 := by
  refine nef_of_isLUB (ω := fun a z => ‖cross a z - 1‖₊) toric_spread.nef (fun _ => mul_le_of_le_one_right' (logGap_le_one ..))
    (fun a => ((isUnitFn_cross a).1.sub isFn_one).nef) (fun a ⟨y, z⟩ => ?_) fun ⟨y, z⟩ B h => ?_
  · obtain l | e := (logGap_le_one y z).lt_or_eq
    · have k := near_mul l (form_sub_le_logGap l a.1) (c := z.form a.2) (d := y.form a.2)
        (by rw [logGap_comm] at l ⊢; exact form_sub_le_logGap l _)
      have n : z.form a.1 * y.form a.2 ≠ 0 := by simp [a.1.2, a.2.2]
      have e := spread_of_logGap l
      rw [cross, ← div_eq_mul_inv, div_sub_one n, nnnorm_div, div_le_iff₀ (nnnorm_pos.2 n)]
      simpa only [e, one_mul, nnnorm_mul, spread_eq_one.1 e] using k
    · grw [nnnorm_sub_le_max']; simpa [e] using spread_le_iff_cross.1 le_rfl a
  obtain e | l := (one_le_spread y z).eq_or_lt'
  · rw [e, one_mul]
    obtain b | b := le_or_gt 1 B; · exact (logGap_le_one ..).trans b
    refine (logGap_le_iff b).2 fun a => ?_
    by_cases p : a = 0; · simp [p]
    have : ‖y.form a / z.form a - 1‖₊ ≤ B := by simpa [cross, vec_two, div_eq_mul_inv] using h (⟨a, p⟩, ⟨Pi.single 2 1, by simp⟩)
    rwa [div_sub_one (by simpa), nnnorm_div, div_le_iff₀ (by simpa), ← spread_eq_one.1 e] at this
  · have : spread y z ≤ B ⊔ 1 := spread_le_iff_cross.2 fun a => by
      grw [← h a]; simpa only [sub_add_cancel, nnnorm_one] using nnnorm_add_le_max (cross a (y, z) - 1) 1
    exact mul_le_of_le_of_le_one ((le_sup_iff.1 this).resolve_right l.not_ge) (logGap_le_one ..)

def twoPeak (y z : Hs) : ℝ≥0 := ⨆ γ, ‖slash 2 γ peak y * slash 2 γ peak z‖₊

theorem twoPeak_le_iff {B} : twoPeak y z ≤ B ↔ ∀ γ, ‖slash 2 γ peak y * slash 2 γ peak z‖₊ ≤ B :=
  ciSup_le_iff ⟨canon y ^ 2 * canon z ^ 2, forall_mem_range.2 fun _ => by grw [nnnorm_mul, slash_peak_le, slash_peak_le]⟩

theorem toric_twoPeak : Toric fun z : Hs × Hs => twoPeak z.1 z.2 := by
  have u (γ) := (isPeak_slash.choose_spec γ).isUnitFn
  refine toric_of_isLUB (fun γ => ((u γ).comp isFn_fst).mul ((u γ).comp isFn_snd)) (fun _ _ => twoPeak_le_iff) fun R => ?_
  obtain ⟨s, h⟩ := (finitelyManyUpToPow_slash_bump peak_unit R).exists_finset
  refine ⟨s, s.finite_toSet, fun γ z m => (h γ).imp fun δ ⟨x, k, e⟩ => ⟨x, ?_⟩⟩
  rw [← peak_eq] at e; rw [mem_region_prod] at m
  have l : (ℓ : ℝ≥0)⁻¹ ^ k ≤ 1 := pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) k
  grw [nnnorm_mul, nnnorm_mul, e _ m.1, e _ m.2, l, one_mul, one_mul]

def diagonalProximity (y z : Hs) : ℝ≥0 := twoPeak y z / (canon y ^ 2 * canon z ^ 2)

theorem diagonalProximity_pos (y z) : 0 < diagonalProximity y z := div_pos (toric_twoPeak.pos (y, z)) (by simp)

theorem diagonalProximity_le_iff {B} : diagonalProximity y z ≤ B ↔ ∀ γ, ‖slash 2 γ peak y‖₊ / canon y ^ 2 * (‖slash 2 γ peak z‖₊ / canon z ^ 2) ≤ B := by
  have p : 0 < canon y ^ 2 * canon z ^ 2 := by simp
  simp only [diagonalProximity, div_mul_div_comm, div_le_iff₀ p, twoPeak_le_iff, nnnorm_mul]

theorem diagonalProximity_smul (γ : GL (Fin 3) ℚ_[ℓ]) (y z) : diagonalProximity (γ • y) (γ • z) = diagonalProximity y z := eq_of_forall_ge_iff fun B => by
  simp only [diagonalProximity_le_iff, nnnorm_slash_div, smul_smul]
  exact (Equiv.mulRight γ).forall_congr fun _ => .rfl

theorem diagonalProximity_pow_le (y z) : diagonalProximity y z ^ 6 * spread y z ≤ ℓ ^ 4 := by
  have e (x : ℝ≥0) : x ^ 6 * spread y z ≤ ℓ ^ 4 ↔ x ≤ (ℓ ^ 4 / spread y z) ^ (6 : ℝ)⁻¹ := by
    rw [NNReal.le_rpow_inv_iff (by simp), le_div_iff₀ (by simp), NNReal.rpow_ofNat]
  exact (e _).2 (diagonalProximity_le_iff.2 fun γ => (e _).1 (peak_pow_mul_spread γ y z))

theorem diagonalProximity_eq_one (l : gap y z < 1) : diagonalProximity y z = 1 := by
  have b (γ z) : ‖slash 2 γ peak z‖₊ / canon z ^ 2 ≤ 1 := div_le_one_of_le₀ (slash_peak_le γ z) zero_le
  refine (diagonalProximity_le_iff.2 fun γ => mul_le_one' (b ..) (b ..)).antisymm ?_
  obtain ⟨γ, m⟩ := exists_smul_mem_chamber y
  rw [← gap_smul γ.toGL] at l; rw [sl_smul] at m
  grw [← diagonalProximity_le_iff.1 (le_refl (diagonalProximity y z)) γ.toGL, nnnorm_slash_div, nnnorm_slash_div]
  generalize γ.toGL • y = y, γ.toGL • z = z at *
  obtain ⟨δ, e⟩ := exists_bump_eq peak_unit
  rw [← peak_eq] at e
  have := (mul_eq_mul_iff_eq_and_eq_of_pos (logForm_le 1 y) (logForm_le δ y) (logForm_pos ..) (canon_pos y)).1 (by rw [← e, nnnorm_peak m, sq])
  simp [e, this, logForm_eq_of_gap l this.1, logForm_eq_of_gap l this.2, sq]

def twist (y z : Hs) : ℝ≥0 := 1 ⊔ spread y z * diagonalProximity y z ^ 12

theorem one_le_twist (y z) : 1 ≤ twist y z := le_sup_left

theorem twist_pos (y z) : 0 < twist y z := one_pos.trans_le le_sup_left

@[simp] theorem twist_smul (γ : GL (Fin 3) ℚ_[ℓ]) (y z) : twist (γ • y) (γ • z) = twist y z := by simp [twist, diagonalProximity_smul]

theorem twist_eq_one (l : ℓ ^ 8 ≤ spread y z) : twist y z = 1 := max_eq_left <| le_of_mul_le_mul_right (calc
  _ = (diagonalProximity y z ^ 6 * spread y z) ^ 2 := by ring
  _ ≤ _ := by grw [diagonalProximity_pow_le, ← pow_mul, l, one_mul]) (spread_pos y z)

theorem gap_of_far (l : ℓ ^ 8 ≤ spread y z) : gap y z = 1 := (gap_le_one ..).eq_of_not_lt fun h =>
  (l.trans (spread_le_of_gap h)).not_gt (pow_lt_pow_right₀ one_lt_ell (by simp))

theorem logGap_of_far (l : ℓ ^ 8 ≤ spread y z) : logGap y z = 1 := (logGap_le_one ..).antisymm (gap_of_far l ▸ gap_le_logGap y z)

theorem isTrop_twist : IsTrop fun z : Hs × Hs => Real.logb ℓ (twist z.1 z.2) := by
  have c := ample_canon.isTrop
  convert IsTrop.zero.sup (toric_spread.isTrop.add ((toric_twoPeak.isTrop.sub ((c.comp isFn_fst).add (c.comp isFn_snd))).nat_mul 12)) using 2 with z
  have p := diagonalProximity_pos z.1 z.2
  have q := spread_pos z.1 z.2
  rw [twist, logb_sup one_pos (by positivity), NNReal.coe_mul, Real.logb_mul (by positivity) (by positivity), NNReal.coe_pow, Real.logb_pow]
  simp [diagonalProximity, Real.logb_div, Real.logb_mul, (toric_twoPeak.pos z).ne']

theorem twist_mul_logGap (y z) : twist y z * logGap y z = gap y z ⊔ spread y z * logGap y z * diagonalProximity y z ^ 12 := by
  obtain l | e := (gap_le_one y z).lt_or_eq
  · simpa [twist, diagonalProximity_eq_one l] using le_mul_of_one_le_of_le (one_le_spread y z) (gap_le_logGap y z)
  · simp [twist, e, (logGap_le_one y z).antisymm (e ▸ gap_le_logGap y z)]

theorem nef_canons : Nef ⊥ fun z : Hs × Hs => canon z.1 * canon z.2 := ((nef_canon ⊥).comp isFn_fst).mul ((nef_canon ⊥).comp isFn_snd)

theorem nef_twist (γ : GL (Fin 3) ℚ_[ℓ]) :
    Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ 24 * (twist (γ • z.1) z.2 * logGap (γ • z.1) z.2) := by
  have h : Nef ⊥ fun z : Hs × Hs => (canon z.1 * canon z.2) ^ 24 * (twist z.1 z.2 * logGap z.1 z.2) := by
    convert ((nef_canons.pow 23).mul (nef_gap ⊥)).sup (nef_spread_mul_logGap.mul (toric_twoPeak.nef.pow 12)) using 2 with z
    simp only [twist_mul_logGap, mul_max, diagonalProximity, Pi.sup_apply, Pi.mul_apply, Pi.pow_apply]
    have := canon_ne_zero z.1; have := canon_ne_zero z.2
    congr 1 <;> field_simp
  obtain ⟨j, f, -, e⟩ := Ideals.exists_unit γ
  convert (((f ⊥).1.comp isFn_fst).nef.pow 24).mul (h.comp (φ := fun z : Hs × Hs => (γ • z.1, z.2)) (by is_fn)) using 2 with z
  simp only [Pi.mul_apply, Pi.pow_apply, e z.1]; ring

theorem twist_le (y z) : twist y z ≤ ℓ ^ 8 := sup_le (one_le_pow₀ one_lt_ell.le) <| calc
  _ ≤ _ := le_mul_of_one_le_right' (one_le_spread y z)
  _ = (diagonalProximity y z ^ 6 * spread y z) ^ 2 := by ring
  _ ≤ _ := by grw [diagonalProximity_pow_le, ← pow_mul]

end SteinbergRankThree.Bundles.Flat
