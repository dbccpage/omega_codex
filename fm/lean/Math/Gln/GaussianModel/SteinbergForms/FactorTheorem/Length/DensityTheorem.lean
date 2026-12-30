import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.GeneralLine
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set Matrix Function
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {m : ℕ} {θ r ρ : ℝ} {z : Hs m} {g : GL (Fin (m + 1)) ℚ_[ℓ]} {h k : MatrixEntryIndex₃ m}

theorem Bdd.inv {R} (b : Bdd R g) : Bdd R g⁻¹ := fun i j => (b i j).symm

theorem Bdd.up_le (b : Bdd 0 g) (i j) : ‖up g i j‖ ≤ 1 := (norm_algebraMap' ..).trans_le (b i j).1

theorem Bdd.mul_lt (b : Bdd 0 g) (l : ∀ i j, ‖h i j‖ < r) (i j) : ‖(up g * h) i j‖ < r := by
  obtain ⟨x, -, e⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun x => up g i x * h x j
  grw [mul_apply, e, norm_mul, b.up_le, one_mul]; exact l ..

theorem Bdd.inv_mul (b : Bdd 0 g) (l : ∀ i j, ‖h i j - up g i j‖ < r) (i j) : ‖(up g⁻¹ * h - 1) i j‖ < r := by
  simpa only [mul_sub, ← map_mul, inv_mul_cancel, map_one] using b.inv.mul_lt (h := h - up g) l i j

theorem norm_vecMul_le {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} (l : ∀ i j, ‖M i j‖ ≤ r) (a) : ‖a ᵥ* M‖ ≤ ‖a‖ * r :=
  Hs.nnnorm_vecMul_le (K := ⟨r, (norm_nonneg _).trans (l 0 0)⟩) l a

theorem Bdd.up_mul_mem_atop (b : Bdd 0 g) (v : z ∈ region (Hs m) 0) (o : h ∈ overStandardVertex z 1) : up g * h ∈ overStandardVertex z 1 :=
  mem_over v (fun i j => by rw [mul_apply]; exact ultrametric_norm_sum_le₈ fun x _ => by grw [norm_mul, b.up_le, o.1, mul_one]) fun a => by
    rw [rowAt_mul, o.2]; simpa using norm_vecMul_le (fun i j => (b i j).2) (a ᵥ* g.1)

def diag (d : Fin (m + 1) → ℚ_[ℓ]ˣ) : GL (Fin (m + 1)) ℚ_[ℓ] := ⟨diagonal (d ·), diagonal fun i => (d i).1⁻¹, by simp, by simp⟩

theorem bdd_diag {R} {d : Fin (m + 1) → ℚ_[ℓ]ˣ} (l : ∀ i, ‖(d i).1‖ ≤ ℓ ^ R ∧ ‖(d i).1‖⁻¹ ≤ ℓ ^ R) : Bdd R (diag d) := fun i j => by
  by_cases e : i = j <;> simp [-coe_units_inv, Length.diag, e, l]

def ellUnit : ℚ_[ℓ]ˣ := .mk0 ℓ (mod_cast (Fact.out : ℓ.Prime).ne_zero)
@[simp] theorem val_ellUnit : ellUnit.1 = ℓ := rfl

theorem up_scalar_mul (c : ℚ_[ℓ]ˣ) (h : MatrixEntryIndex₃ m) : up (.scalar _ c) * h = algebraMap _ Cl c.1 • h := by
  ext i j; simp [mul_apply, up_apply, diagonal_apply, apply_ite (algebraMap ℚ_[ℓ] Cl)]

theorem eventually_near_one (p : 0 < r) : ∀ᶠ k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ] in 𝓝 1, ∀ g : GL _ _, g.1 = k →
    Bdd 0 g ∧ ∀ i j, ‖(up g - 1) i j‖ < r := by
  have ev {r} (p : 0 < r) : ∀ᶠ k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ] in 𝓝 1, ∀ i j, ‖(k - 1) i j‖ < r := by
    simp only [eventually_all]; exact fun i j => ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const (by simpa)
  have int := (ev one_pos).mono fun k l i j => show ‖k i j‖ ≤ 1 by
    rw [← sub_add_cancel k 1]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (l i j).le (by rw [one_apply]; split <;> simp))
  have inv := (continuousAt_matrix_inv (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) (by simp)).tendsto
  rw [inv_one] at inv
  filter_upwards [ev p, int, inv.eventually int]; rintro _ l a b g rfl
  refine ⟨fun i j => ⟨a i j, by simpa using b i j⟩, fun i j => lt_of_eq_of_lt ?_ (l i j)⟩
  rw [← norm_algebraMap' Cl ((g.1 - 1) i j)]; congr 1; simp [up_apply, one_apply]

variable (m) in
theorem eventually_special : ∀ᶠ k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ] in 𝓝 1, ∃ (c : ℚ_[ℓ]ˣ) (s : SL(m + 1, ℚ_[ℓ])), (.scalar _ c * s.toGL : GL _ _).1 = k := by
  have e := (hasStrictDerivAt_pow (m + 1) (1 : ℚ_[ℓ])).map_nhds_eq (by simp; norm_cast)
  have t := (continuous_id.matrix_det (n := Fin (m + 1)) (R := ℚ_[ℓ])).tendsto' 1 (1 ^ (m + 1)) (by simp)
  filter_upwards [t (e.ge (image_mem_map (eventually_ne_nhds one_ne_zero)))] with k ⟨c, (n : c ≠ 0), (e : c ^ (m + 1) = k.det)⟩
  exact ⟨.mk0 c n, ⟨c⁻¹ • k, by simp [← e, n]⟩, by change Matrix.diagonal (fun _ => c) * (c⁻¹ • k) = k; ext; simp [n]⟩

structure IsSide (z : Hs m) (c θ : ℝ) (f : GL (Fin (m + 1)) ℚ_[ℓ] → ℝ → MatrixEntryIndex₃ m → ℝ) : Prop where
  super (y) : IsSuper (beside z) (f y)
  scalar (c y) : f (.scalar _ c * y) = f y
  unit (y) {a} : Bdd 0 a → ∀ h ∈ overStandardVertex z 1, f (y * a) θ h = f y θ (up a * h)
  rise (y) {a} : Bdd 1 a → ∀ k ∈ overStandardVertex z ℓ, up a * k ∈ beside z → ∃ h ∈ overStandardVertex z 1, f (y * a) θ h ≤ f y θ (up a * k) + c

theorem polydisc_subset (v : z ∈ region (Hs m) 0) (p : ρ ≤ 0) : polydisc (1 : MatrixEntryIndex₃ m) (fun _ => ρ) ⊆ overStandardVertex z 1 := fun _ l =>
  over_of_lt v (one_mem_over v) fun i j => (l (i, j)).trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_lt_l.le p)

variable (m) in
theorem exists_spread : ∃ κ > (0 : ℝ), ∀ z ∈ region (Hs m) 0, ∀ {c θ f ρ} (L a : ℝ), IsSide z c θ f → 0 ≤ θ → ρ ≤ 0 → (∀ y, ∀ h ∈ overStandardVertex z 1, L ≤ f y θ h) →
    (∀ s : SL(m + 1, ℚ_[ℓ]), ∀ h ∈ polydisc 1 fun _ => ρ, a ≤ f s.toGL θ h) →
      ∀ (s : SL(m + 1, ℚ_[ℓ])) (h : MatrixEntryIndex₃ m), (∀ i j, ‖(h - 1) i j‖ ≤ (ℓ : ℝ)⁻¹) → L + κ * (a - L) ≤ f s.toGL θ h := by
  obtain ⟨δ, pδ, sp⟩ := (Metric.eventually_nhds_iff (α := Fin (m + 1) → Fin (m + 1) → ℚ_[ℓ])).1 ((eventually_special m).and (eventually_near_one one_pos))
  obtain ⟨e, le, -⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt).comp (tendsto_add_atTop_nat 2)).eventually_lt_const pδ |>.and
    (eventually_ge_atTop 0)).exists
  refine ⟨(2 * (e + 2) : ℝ)⁻¹ / 2 ^ Fintype.card (Var (MatrixEntryIndex₃ m)), by positivity, fun z v c θ f ρ L a F p q hL ha s h l => ?_⟩
  obtain ⟨J, lJ⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos l_pos ρ) norm_l_lt
  let φ (x : Var (MatrixEntryIndex₃ m) → Cl) : MatrixEntryIndex₃ m := .of fun i j => (1 : MatrixEntryIndex₃ m) i j + ℓ ^ (e + 2) * x (i, j)
  have mem (x) (l : ∀ v, ‖x v‖ ≤ ℓ) : φ x ∈ overStandardVertex z 1 := over_of_lt v (one_mem_over v) fun i j => by
    simp only [φ, of_apply, add_sub_cancel_left, norm_mul, norm_pow]
    grw [l, pow_succ, mul_assoc]; simpa [l_pos.ne'] using pow_lt_one₀ (norm_nonneg _) norm_l_lt e.succ_ne_zero
  have re (x) := (F.super s.toGL).remez (a := a) (x := x) p J φ (fun T x l r => ⟨fun t k => subset_beside (mem _ (l t k)), fun w =>
    .add (.const _) (.mul (.const _) (r w))⟩) (fun x l => hL _ _ (mem x l)) fun k x l => by
      obtain ⟨⟨c, t, eq⟩, b⟩ := @sp (fun i j => (1 : Matrix _ _ ℚ_[ℓ]) i j + ℓ ^ (e + 2) * k (i, j)) (by
        refine (dist_pi_lt_iff pδ).2 fun i => (dist_pi_lt_iff pδ).2 fun j => ?_
        grw [dist_self_add_left, norm_mul, IsUltrametricDist.norm_natCast_le_one _ (k _), norm_pow]; simpa using le)
      have b := (b _ eq).1
      have d : up (.scalar _ c * t.toGL)⁻¹ * (φ fun v => k v + ℓ ^ J * x v) ∈ polydisc 1 fun _ => ρ := fun w => b.inv_mul (fun i j => by
        rw [show (φ fun v => k v + ℓ ^ J * x v) i j - up (.scalar _ c * t.toGL) i j = ℓ ^ J * ((ℓ ^ (e + 2) : ℕ) * x (i, j)) by
          rw [up_apply, eq]; simp [φ, one_apply]; ring]
        grw [norm_mul, norm_mul, l, norm_nat_le]; simpa using lJ) _ _
      refine (ha (s * t) _ d).trans_eq ?_
      rw [← F.scalar c, map_mul _ s, ← mul_assoc, GeneralLinearGroup.scalar_commute c s.toGL, mul_assoc, F.unit _ b _ (polydisc_subset v q d), ← mul_assoc, ← map_mul,
        mul_inv_cancel, map_one, one_mul]
  have := ((F.super s.toGL).mono ((polydisc_subset v le_rfl).trans subset_beside)).circles (ρ' := fun _ => -(e + 2 : ℕ)) (t := (2 * (e + 2))⁻¹)
    (b := L + (a - L) / 2 ^ Fintype.card (Var (MatrixEntryIndex₃ m))) rfl
    (fun _ => neg_nonpos.2 (by positivity)) p p (fun h k => hL _ _ (polydisc_subset v le_rfl k)) (fun h k => ?_)
    ⟨by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩ h fun w => (l w.1 w.2).trans_lt ?_
  · rw [← add_mul _ _ θ, sub_add_cancel, one_mul] at this; linear_combination this
  · convert re (fun w => (h - 1) w.1 w.2 / ℓ ^ (e + 2)) fun w => ?_
    · ext; simp [φ, mul_div_cancel₀ _ (pow_ne_zero _ l_ne)]
    · rw [norm_div]; exact div_le_one_of_le₀ ((k w).le.trans (by rw [Real.rpow_neg l_pos.le, Real.rpow_natCast]; simp)) (norm_nonneg _)
  · rw [← Real.rpow_neg_one, Real.rpow_lt_rpow_left_iff one_lt_l]; push_cast; field_simp; linarith [e.cast_nonneg (α := ℝ)]

variable (m) in
theorem exists_harnack : ∃ K ≥ (0 : ℝ), ∀ z ∈ region (Hs m) 0, ∀ {c θ f ρ} (a : ℝ), IsSide z c θ f → 0 ≤ c → 0 ≤ θ → ρ ≤ 0 →
    (∀ s : SL(m + 1, ℚ_[ℓ]), ∀ h ∈ polydisc 1 fun _ => ρ, a ≤ f s.toGL θ h) → ∀ y, ∀ h ∈ overStandardVertex z 1, a - K * c ≤ f y θ h := by
  obtain ⟨⟨κ, pκ, spr⟩, E, pE, line⟩ := And.intro (exists_spread m) (exists_line m)
  have E₀ : 0 < E := one_pos.trans_le pE
  refine ⟨(m + 1) / (κ / (E + 2) ^ (m + 1)), by positivity, fun z v c θ f ρ a F pc p q ha => ?_⟩
  have : Nonempty (overStandardVertex z 1) := ⟨1, one_mem_over v⟩
  let L := ⨅ x : _ × overStandardVertex z 1, f x.1 θ x.2
  have hL (y) (h) (o : h ∈ overStandardVertex z 1) : L ≤ f y θ h :=
    ciInf_le_of_le ⟨0, forall_mem_range.2 fun x => (F.super _).nonneg _ (subset_beside x.2.2) θ p⟩ (y, ⟨h, o⟩) le_rfl
  refine fun y h o => le_trans ?_ (hL y h o)
  obtain l | l := le_total a L
  · exact (sub_le_self _ (by positivity)).trans l
  have step (y) (b b' : ℝ) (hb : ∀ g : GL _ _, ‖g.1.det‖ = (ℓ : ℝ)⁻¹ → ∀ h ∈ overStandardVertex z 1, b ≤ f (y * g) θ h) :=
    line z v (L - c) (b - c) b' (F.super y) p (fun k o s => by
      have e := up_scalar_mul ellUnit⁻¹ k
      simp only [Units.val_inv_eq_inv_val, val_ellUnit, map_inv₀, map_natCast] at e
      obtain ⟨h, o, l⟩ := F.rise y (a := .scalar _ ellUnit⁻¹) (by
        convert bdd_diag (m := m) (R := 1) (d := fun _ => ellUnit⁻¹) fun _ => by simpa using (inv_le_one_of_one_le₀ one_lt_l.le).trans one_lt_l.le
        exact Units.ext rfl) k (over_subset o) (e ▸ s)
      rw [e] at l; exact sub_le_iff_le_add.2 ((hL _ h o).trans l))
      fun g b d k o s => let ⟨h, o, l⟩ := F.rise y b k o s; sub_le_iff_le_add.2 ((hb g d h o).trans l)
  have key (τ : ℕ) (y : GL (Fin (m + 1)) ℚ_[ℓ]) (x : ℚ_[ℓ]ˣ) (d : ‖y.1.det‖ = ℓ ^ τ * ‖x.1‖ ^ (m + 1)) :
      ∀ h ∈ overStandardVertex z 1, L + κ / (E + 2) ^ (τ + 1) * (a - L) - (τ + 1) * c ≤ f y θ h := by
    induction τ generalizing y with
    | zero =>
      intro h o
      let g := Length.diag (m := m) (Pi.mulSingle 0 (GeneralLinearGroup.det y / x ^ (m + 1)))
      have b : Bdd 0 g := bdd_diag fun i => by by_cases e : i = 0 <;> simp [e, d]
      have dg : GeneralLinearGroup.det g = GeneralLinearGroup.det y / x ^ (m + 1) :=
        Units.ext (det_diagonal.trans (by rw [← Units.coe_prod, Fintype.prod_pi_mulSingle']))
      obtain ⟨s, e⟩ : ∃ s : SL(m + 1, ℚ_[ℓ]), s.toGL = .scalar _ x⁻¹ * y * g⁻¹ :=
        ⟨⟨_, congrArg Units.val (show GeneralLinearGroup.det (.scalar _ x⁻¹ * y * g⁻¹) = 1 by
          simp [dg, GeneralLinearGroup.det_scalar, inv_mul_eq_div])⟩, Units.ext rfl⟩
      have := step s.toGL L _ (fun _ _ => hL _) (spr z v L a F p q hL ha s) _ (b.up_mul_mem_atop v o)
      rw [← F.unit _ b h o, e, inv_mul_cancel_right, F.scalar] at this
      simp only [zero_add, Nat.cast_zero]; field_simp; linarith
    | succ τ ih =>
      intro h o
      have := step y _ L (fun g e => ih _ (by simp only [Units.val_mul, det_mul, norm_mul, d, e]; field_simp [l_pos.ne']; ring))
        (fun k l => hL _ _ (over_of_lt v (one_mem_over v) fun i j => (l i j).trans_lt (inv_lt_one_of_one_lt₀ one_lt_l))) h o
      have pos : 0 ≤ κ / (E + 2) ^ (τ + 1 + 1) * (a - L) := mul_nonneg (by positivity) (sub_nonneg.2 l)
      rw [show κ / (E + 2) ^ (τ + 1) * (a - L) = (E + 2) * (κ / (E + 2) ^ (τ + 1 + 1) * (a - L)) by field_simp; ring] at this
      generalize κ / (E + 2) ^ (τ + 1 + 1) * (a - L) = D at *
      refine le_of_mul_le_mul_left (le_trans ?_ this) (by positivity); push_cast
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 pE) pos) (by positivity : 0 ≤ E + 2), mul_nonneg τ.cast_nonneg pc]
  have : L + κ / (E + 2) ^ (m + 1) * (a - L) - (m + 1) * c ≤ L := le_ciInf fun ⟨y, h⟩ => by
    obtain ⟨j, τ, lt, e⟩ : ∃ (j : ℤ) (τ : ℕ), τ ≤ m ∧ -y.1.det.valuation = τ + j * (m + 1 : ℕ) :=
      ⟨-y.1.det.valuation / (m + 1 : ℕ), (-y.1.det.valuation % (m + 1 : ℕ)).toNat, by have := Int.emod_lt_of_pos (-y.1.det.valuation) (b := (m + 1 : ℕ)); omega,
        by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_ediv_mul]⟩
    refine le_trans ?_ (key τ y (ellUnit⁻¹ ^ j) (by
      rw [Padic.norm_eq_zpow_neg_valuation y.det_ne_zero, e, zpow_add₀ l_pos.ne', _root_.zpow_mul, zpow_natCast, zpow_natCast]; simp) h h.2)
    have := sub_nonneg.2 l
    gcongr; linarith
  rw [sub_le_comm, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; linarith

structure IsTest (z : Fin 2 → Hs m) (C : ℝ) (r : Fin 2 → ℝ) (u : (Fin 2 → GL (Fin (m + 1)) ℚ_[ℓ]) → ℝ → (Fin 2 → MatrixEntryIndex₃ m) → ℝ) : Prop where
  vertex (j) : z j ∈ region (Hs m) 0
  pos (j) : 0 < r j
  super (y) : IsSuper {h | ∀ j, h j ∈ beside (z j)} (u y)
  scalar (j c y) : u (Pi.mulSingle j (.scalar _ c) * y) = u y
  unit (j y) {a} : Bdd 0 a → ∀ θ ≥ 0, ∀ h : Fin 2 → MatrixEntryIndex₃ m, (∀ j, h j ∈ overStandardVertex (z j) 1) → u (y * Pi.mulSingle j a) θ h = u y θ (update h j (up a * h j))
  rise (j y) {a} : Bdd 1 a → ∀ θ ≥ 0, ∀ h : Fin 2 → MatrixEntryIndex₃ m, (∀ j, h j ∈ overStandardVertex (z j) 1) → ∀ k ∈ overStandardVertex (z j) ℓ, up a * k ∈ beside (z j) →
    ∃ k' ∈ overStandardVertex (z j) 1, u (y * Pi.mulSingle j a) θ (update h j k') ≤ u y θ (update h j (up a * k)) + C * r j
  slow (y) : ∀ θ ≥ 0, ∀ η > 0, ∀ h : Fin 2 → MatrixEntryIndex₃ m, (∀ j a b, ‖(h j - 1) a b‖ < (ℓ : ℝ) ^ (-C - θ / (η * r j))) → u y θ 1 ≤ u y θ h + C * η * θ

theorem IsTest.side {z : Fin 2 → Hs m} {C r u} (t : IsTest z C r u) (p : 0 ≤ θ) (j y) {h : Fin 2 → MatrixEntryIndex₃ m} (o : ∀ j, h j ∈ overStandardVertex (z j) 1) :
    IsSide (z j) (C * r j) θ fun g θ k => u (update y j g) θ (update h j k) := by
  have e (g a) : update y j (g * a) = update y j g * Pi.mulSingle j a := by ext1 i; by_cases n : i = j <;> simp [n]
  refine ⟨fun g => (t.super _).update h j fun k s => (forall_update_iff h fun j k => k ∈ beside (z j)).2 ⟨s, fun i _ => subset_beside (o i)⟩, fun c g => ?_,
    fun g a b k s => ?_, fun g a b => e g a ▸ t.rise j _ b θ p h o⟩
  · rw [← t.scalar j c (update y j g)]; congr! 3; ext1 i; by_cases n : i = j <;> simp [n]
  · rw [e, t.unit j _ b θ p _ ((forall_update_iff h fun j k => k ∈ overStandardVertex (z j) 1).2 ⟨s, fun i _ => o i⟩)]; simp

theorem IsTest.shift {z : Fin 2 → Hs m} {C r u} (t : IsTest z C r u) (p : 0 ≤ θ) (y) {v : Fin 2 → _} (b : ∀ j, Bdd 0 (v j)) {h : Fin 2 → MatrixEntryIndex₃ m}
    (o : ∀ j, h j ∈ overStandardVertex (z j) 1) : u (fun j => y j * v j) θ (fun j => up (v j)⁻¹ * h j) = u y θ h := by
  have c (j) : up (v j) * (up (v j)⁻¹ * h j) = h j := by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have o' (j) := (b j).inv.up_mul_mem_atop (t.vertex j) (o j)
  rw [show (fun j => y j * v j) = y * Pi.mulSingle 0 (v 0) * Pi.mulSingle 1 (v 1) by ext1 j; fin_cases j <;> simp, t.unit 1 _ (b 1) _ p _ o', c,
    t.unit 0 _ (b 0) _ p _ (Fin.forall_fin_two.2 (by simpa using And.intro (o' 0) (o 1)))]
  exact congrArg _ (funext (Fin.forall_fin_two.2 (by simp [c])))

def both (ρ : Fin 2 → ℝ) (v : Var (Fin 2 → MatrixEntryIndex₃ m)) : ℝ := ρ v.1

variable (m) in
theorem density {C ε : ℝ} (pC : 0 ≤ C) (pε : 0 < ε) : ∃ V ∈ 𝓝 (1 : Fin 2 → SL(m + 1, ℚ_[ℓ])), ∀ {z : Fin 2 → Hs m} {r u} (κ : ℝ), IsTest z C r u →
    (∀ s : Fin 2 → SL(m + 1, ℚ_[ℓ]), ∃ v ∈ V, ∀ θ ≥ 0, κ * θ ≤ u (fun j => (s j * v j).toGL) θ 1) →
      ∀ (y) (h : Fin 2 → MatrixEntryIndex₃ m), (∀ j, h j ∈ overStandardVertex (z j) 1) → ∀ θ ≥ 0, (κ - ε) * θ ≤ u y θ h := by
  obtain ⟨K, pK, har⟩ := exists_harnack m
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt (half_pos pε) C
  obtain ⟨J, pJ, lJ⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_id.const_div_atTop (K * C / η)).eventually_le_const (show 0 < ε / 4 by positivity))).exists
  refine ⟨{v | ∀ j, Bdd 0 (v j).toGL ∧ ∀ a b, ‖(up (v j).toGL - 1) a b‖ < (ℓ : ℝ) ^ (-J - 1)}, eventually_all.2 fun j => ?_, fun {z r u} κ t dense => ?_⟩
  · exact (((continuous_subtype_val.comp (continuous_apply j)).tendsto (1 : Fin 2 → SL(m + 1, ℚ_[ℓ]))).eventually
      (eventually_near_one (Real.rpow_pos_of_pos l_pos _))).mono fun v h => h _ rfl
  have pr := t.pos
  let D (ρ : Fin 2 → ℝ) := polydisc (1 : Fin 2 → MatrixEntryIndex₃ m) (both ρ)
  have mD {ρ h} : h ∈ D ρ ↔ ∀ j, h j ∈ polydisc 1 fun _ => ρ j := Sigma.forall
  have top {ρ : Fin 2 → ℝ} (l : ρ ≤ 0) {h} (k : h ∈ D ρ) (j) := polydisc_subset (t.vertex j) (l j) (mD.1 k j)
  have sup {ρ : Fin 2 → ℝ} (l : ρ ≤ 0) (y) : IsSuper (D ρ) (u y) := (t.super y).mono fun h k j => subset_beside (top l k j)
  have w : walls (P := Fin 2 → MatrixEntryIndex₃ m) = ∅ := iUnion_eq_empty.2 fun _ => image_empty _
  let Low (θ ρ a) := ∀ s : Fin 2 → SL(m + 1, ℚ_[ℓ]), ∀ h ∈ D ρ, a ≤ u (fun j => (s j).toGL) θ h
  have whole {θ ρ a} (p : 0 ≤ θ) (l : ρ ≤ 0) (low : Low θ ρ a) (j) (s : Fin 2 → SL(m + 1, ℚ_[ℓ])) (g) {h : Fin 2 → MatrixEntryIndex₃ m} (o : ∀ j, h j ∈ overStandardVertex (z j) 1)
      (k : ∀ i ≠ j, h i ∈ polydisc 1 fun _ => ρ i) : a - K * (C * r j) ≤ u (update (fun j => (s j).toGL) j g) θ h := by
    simpa using har _ (t.vertex j) a (t.side p j (fun j => (s j).toGL) o) (mul_nonneg pC (pr j).le) p (l j) (fun x y d => by
      convert low (update s j x) (update h j y) (mD.2 ((forall_update_iff h fun j k => k ∈ polydisc 1 fun _ => ρ j).2 ⟨d, k⟩)) using 2
      exact (comp_update SpecialLinearGroup.toGL ..).symm) g _ (o j)
  have widen {θ ρ a} (p : 0 ≤ θ) (l : ρ ≤ 0) (low : Low θ ρ a) (j) {s} (ps : 0 ≤ s) (e : ρ j = -J - s * (η * r j)⁻¹) : Low θ (update ρ j (-J)) (a - ε / 4 * s) := by
    intro x h k
    have l' : update ρ j 0 ≤ 0 := update_le_iff.2 ⟨le_rfl, fun i _ => l i⟩
    have := pr j
    refine le_trans ?_ ((sup l' _).circles (ρ' := both ρ) (t := J / (J + s * (η * r j)⁻¹)) (a := a - K * (C * r j)) w
      (fun v => le_update_self_iff.2 (l j) v.1) p p (fun h k => by
        simpa using whole p l low j x (x j).toGL (top l' k) fun i n => by simpa [n] using mD.1 k i) (low x)
      ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)⟩ h (fun v => (k v).trans_eq ?_) |>.trans_eq (by congr 1; ring))
    · have : K * C / η / (J + s * (η * r j)⁻¹) ≤ ε / 4 := le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) lJ
      grw [← this]; apply le_of_eq; field_simp; ring
    · congr 1; by_cases n : v.1 = j <;> simp only [both, n, update_self, update_of_ne, ne_eq, not_false_eq_true, e] <;> field_simp <;> ring
  obtain ⟨s, ps, ls⟩ : ∃ s > 0, ∀ j, s * (η * r j)⁻¹ ≤ 1 := ⟨η * min (r 0) (r 1), mul_pos pη (lt_min (pr 0) (pr 1)), fun j =>
    mul_inv_le_one_of_le₀ (by fin_cases j <;> gcongr <;> simp) (mul_pos pη (pr j)).le⟩
  have neg : (fun _ : Fin 2 => -J) ≤ 0 := fun _ => neg_nonpos.2 pJ.le
  have main (n : ℕ) : Low (n * s) (fun _ => -J) ((κ - ε) * (n * s)) := by
    induction n with
    | zero => exact fun x h k => by simpa using (sup neg _).nonneg h k 0 le_rfl
    | succ n ih =>
      have p : 0 ≤ n * s := by positivity
      have p' := add_nonneg p ps.le
      rw [Nat.cast_succ, add_one_mul]; generalize n * s = θ at *
      have neg' : (fun j => -J - s * (η * r j)⁻¹) ≤ 0 := fun j => have := pr j; (sub_le_self _ (by positivity)).trans (neg j)
      have low : Low (θ + s) (fun j => -J - s * (η * r j)⁻¹) ((κ - ε) * θ + (κ - C * η) * s) := fun x h k => by
        obtain ⟨v, mv, good⟩ := dense x
        have k' : (fun j => up (v j).toGL⁻¹ * h j) ∈ D fun j => -J - s * (η * r j)⁻¹ := fun ⟨j, a, b⟩ => (mv j).1.inv_mul (fun a b => by
          simpa [both] using ultrametric_norm_sub_lt₆ (k ⟨j, a, b⟩) (((mv j).2 a b).trans_le (Real.rpow_le_rpow_of_exponent_le one_lt_l.le (sub_le_sub_left (ls j) _)))) a b
        refine ((sup neg fun j => (x j * v j).toGL).schwarz (ν := both fun j => (η * r j)⁻¹) (C := C) (b := 0) w (fun v => inv_pos.2 (mul_pos pη (pr _))) p ps.le
          (ih (x * v)) ((eventually_ge_atTop 0).mono fun θ p h k => ?_) _ k').trans_eq ?_
        · linarith [good θ p, t.slow (fun j => (x j * v j).toGL) θ p η pη h fun j a b => k ⟨j, a, b⟩]
        simp only [map_mul]; exact t.shift p' _ (fun j => (mv j).1) (top neg' k)
      have low := widen p' (update_le_iff.2 ⟨neg 0, fun i _ => neg' i⟩) (widen p' neg' low 0 ps.le rfl) 1 ps.le rfl
      rw [show update (update (fun j => -J - s * (η * r j)⁻¹) 0 (-J)) 1 (-J) = fun _ => -J by ext j; fin_cases j <;> rfl] at low
      exact fun x h k => le_trans (by linear_combination s * lη.le) (low x h k)
  intro y h o
  refine (t.super y).mul_le (B := K * (C * r 0) + K * (C * r 1)) (fun j => subset_beside (o j))
    ((tendsto_natCast_atTop_atTop.atTop_mul_const ps).frequently (.of_forall fun n => ?_))
  have p : 0 ≤ n * s := by positivity
  rw [← sub_sub]
  simpa only [update_eq_self] using har _ (t.vertex 1) _ (t.side p 1 y o) (mul_nonneg pC (pr 1).le) p (neg 1) (fun x k d => by
    convert whole p neg (main n) 0 (fun _ => x) (y 0) (h := update h 1 k) (Fin.forall_fin_two.2 ⟨o 0, polydisc_subset (t.vertex 1) (neg 1) d⟩)
      (Fin.forall_fin_two.2 ⟨by simp, fun _ => d⟩) using 2
    ext1 j; fin_cases j <;> rfl) (y 1) (h 1) (o 1)

end SteinbergForms.Length
