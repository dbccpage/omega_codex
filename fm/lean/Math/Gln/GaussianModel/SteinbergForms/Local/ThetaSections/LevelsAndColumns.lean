import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.LatticeComparison

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Filter Maass SteinbergRankThree.Half Set SteinbergForms.Leaf SteinbergForms.Leaf.Roots
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix Kronecker
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {n k : ℕ} {σ : Scale} {κ : σ → Type} [∀ i, Fintype (κ i)]
  {U U' : ℝ → Set (Pt (Fin n))} {s t : ℝ} {b : GL (Fin n) ℚ_[ℓ]} {M : GL R ℚ_[ℓ]}

variable (ι) in
def down (k : ℕ) : GL ι ℚ_[ℓ] := ⟨(ℓ : ℚ_[ℓ])⁻¹ ^ k • 1, (ℓ : ℚ_[ℓ]) ^ k • 1, by simp [p_ne], by simp [p_ne]⟩
theorem val_down : (down ι k).1 = (ℓ : ℚ_[ℓ])⁻¹ ^ k • 1 := rfl
theorem inv_down : (down ι k)⁻¹.1 = (ℓ : ℚ_[ℓ]) ^ k • 1 := rfl
theorem coordAt_down (x : Pt ι) : coordAt 0 (lin (down ι k).1 x) = coordAt k x := by rw [coordAt_eq k, val_down, lin_smul, lin_one]

theorem Curve.Rational.isSystem {E : Curve} {f : ∀ i, κ i → Pt ι → ℂ_[ℓ]} (h : E.Rational f) (m : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, (σ.N i : ℝ) ^ card ι ≤ C * card (κ i)) (k) :
    IsSystem k fun i u x => f i u (lin (down ι k).1 x) := by
  refine ⟨⟨fun x => E.τ (lin (down ι k).1 x), ⟨by simp, fun j => ?_, fun j => (isSeries_iff fun _ => E.τ_lt _).2 ⟨_, diag_within E.θ_int j, by simp only [E.ev_θ, coordAt_down, implies_true]⟩,
    fun t l => let ⟨x, e⟩ := E.exists_τ l; ⟨lin (down ι k)⁻¹.1 x, by rwa [lin_inv]⟩⟩, h.imp fun 𝕜 h i u => ?_⟩, m⟩
  · simpa [Curve.fn] using characterClosureSubring.isSeries (characterClosureSubring.level (k := k) (B := (down ι k).1) (E.fn_mem (X_within j)) fun i j => by by_cases e : i = j <;> simp [val_down, e])
  obtain ⟨F, o, e⟩ := h i u
  choose c m ce using fun d => exists_int (o.2 d) (o.1 d)
  exact ⟨c, m, fun x => by simpa only [ce, ← e] using! hasSum_ev (bdd o.1) (E.τ_lt _)⟩

def big : GL (Fin n) ℚ_[ℓ] × GL R ℚ_[ℓ] →* GL (Ix n R) ℚ_[ℓ] := MonoidHom.toHomUnits
  ⟨⟨fun x => Matrix.fromBlocks (1 ⊗ₖ x.1.1) 0 0 x.2.1, by simp⟩, fun _ _ => by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_kronecker_mul]⟩
theorem val_big : (big (b, M)).1 = Matrix.fromBlocks (1 ⊗ₖ b.1) 0 0 M.1 := rfl

theorem big_inl (x j i) : lin (big (b, M)).1 x (.inl (j, i)) = act b.1 (fun i => x (.inl (j, i))) i := by
  simp [lin_apply, act_apply, val_big, Fintype.sum_prod_type, Matrix.one_apply]
theorem big_inr (x j) : lin (big (b, M)).1 x (.inr j) = ∑ i, M.1 j i • x (.inr i) := by simp [lin_apply, val_big]

theorem periodic_columns (h : Periodic k (U s)) : Periodic k (columns R U s) := fun x m y e =>
  ⟨fun j => h _ (m.1 j) _ (funext fun _ => congrFun e _), fun j => le_trans (le_of_eq (congrArg _ (by
    simpa [coordAt] using characterClosureSubring.periodic (characterClosureSubring.up (characterClosureSubring.coord 0 (.inr j)) k.zero_le) e))) (m.2 j)⟩

theorem bdd_columns (h : Bdd (U s)) (p : 0 < s) : Bdd (columns R U s) := by
  refine (bdd_iff 0).2 (under_pi.2 ?_)
  rintro (⟨j, i⟩ | j)
  · exact Eventually.mono (under_pi.1 ((bdd_iff 0).1 h) i) fun _ h x m => h (fun i => x (.inl (j, i))) (m.1 j)
  · exact .of_le (Real.rpow_lt_one_of_one_lt_of_neg one_lt_p (neg_neg_of_pos p)) fun _ m => by simpa [coordAt] using m.2 j

theorem columns_subset (h : U' s ⊆ act b⁻¹.1 '' U t) (l : t ≤ s) (i : ∀ i j, ‖M.1 i j‖ ≤ 1) : columns R U' s ⊆ lin (big (b, M)).1 ⁻¹' columns R U t := fun x m => by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨y, o, e⟩ := h (m.1 j)
    simpa only [big_inl, ← e, ← act_mul, b.mul_inv, act_one]
  rw [big_inr]
  refine Finset.sum_induction _ (fun y : Roots ℂ_[ℓ] => ‖y 1 - 1‖ ≤ (ℓ : ℝ) ^ (-t)) (fun y z a c => near_trans ?_ c) (by simp [(p_rpow_pos _).le])
    fun r _ => (apply_le (x (.inr r)) (a := M.1 j r * 1) (b := 1) (by simpa using i j r)).trans ((m.2 r).trans (p_rpow_le.2 (neg_le_neg l)))
  rwa [← norm_sub_apply, add_sub_cancel_right]

def farWeight (o : Fin n) (r : ℝ) : Ix n R → ℝ := Sum.elim (fun j => if j.2 = o then r⁻¹ else 1) 1
theorem farWeight_pos {r} (p : 0 < r) (o : Fin n) (j : Ix n R) : 0 < farWeight o r j := by cases j; exacts [by dsimp [farWeight]; positivity, one_pos]

theorem mem_farTube {o r x} : x ∈ farTube b.1 o r s ↔ act b⁻¹.1 x ∈ box (fun j => if j = o then r⁻¹ else 1) s := by
  rw [farTube, axial, mem_image_iff_of_inverse (g := act b⁻¹.1) (fun x => by rw [← act_mul, b.inv_mul, act_one]) fun x => by rw [← act_mul, b.mul_inv, act_one]]
  refine .trans ?_ (and_forall_ne o)
  simp +contextual [coordAt, div_eq_mul_inv]

theorem columns_far (o r) : columns R (farTube b.1 o r) = (lin (big (b⁻¹, 1)).1 ⁻¹' box (farWeight o r) ·) := by
  ext s x
  simp [-Matrix.coe_units_inv, columns, mem_farTube, box, coordAt, big_inl, big_inr, farWeight, Matrix.one_apply]

theorem _root_.SteinbergForms.Local.periodic_farTube (h : ∀ i j, ‖b⁻¹.1 i j‖ ≤ ℓ ^ k) (o r s) : Periodic k (farTube b.1 o r s) := fun _ m _ e =>
  mem_farTube.2 (periodic_box _ (mem_farTube.1 m) _ (funext fun j => characterClosureSubring.periodic (characterClosureSubring.level (characterClosureSubring.coord 0 j) h) e))

theorem Curve.Rational.far {E : Curve} {f : ∀ i, κ i → Pt (Ix n R) → ℂ_[ℓ]} (h : E.Rational f) (l : ∀ i j, ‖b⁻¹.1 i j‖ ≤ ℓ ^ k) (o) {r} (p : 0 < r) (ν) :
    ∃ (ρ : σ → ℕ) (m : ∀ i, Matrix (Fin (ρ i)) _ Cl), ∀ C ≥ 2, ∀ K, Reads (columns R (farTube b.1 o r)) C K ν (fun i u x => f i u (lin (down _ k).1 x)) m := by
  obtain ⟨ρ, a, h⟩ := exists_reads_box (farWeight_pos p o) E h (B := big (b⁻¹, 1) * (down _ k)⁻¹) (ν := ν) fun i j => by
    rw [Units.val_mul, inv_down, Matrix.mul_smul, mul_one, Matrix.smul_apply, norm_smul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos p_pos k), val_big]
    cases i <;> cases j <;> simp [-Matrix.coe_units_inv, Matrix.one_apply] <;> split <;> simp [-Matrix.coe_units_inv, l, one_le_pow₀ one_lt_p.le]
  exact ⟨ρ, a, fun C l K => by simpa only [columns_far, preimage_preimage, Units.val_mul, lin_mul, inv_lin] using (h C l K).comp_lin (down _ k)⟩

theorem _root_.SteinbergForms.Local.Reads.of_lin {ρ : σ → Type} {U C K ν} {f : ∀ i, κ i → Pt ι → ℂ_[ℓ]} {a : ∀ i, Matrix (ρ i) (κ i) Cl} {B : GL ι ℚ_[ℓ]}
    (h : Reads U C K ν (fun i u x => f i u (lin B.1 x)) a) : Reads (lin B⁻¹.1 ⁻¹' U ·) C K ν f a := by simpa only [lin_inv] using h.comp_lin B⁻¹

theorem periodic_down {W : Set (Pt ι)} (h : Periodic k W) : Periodic 0 (lin (down ι k)⁻¹.1 ⁻¹' W) := fun _ m _ e => h _ m _ (by simpa only [← coordAt_down (k := k), lin_inv])
theorem bdd_preimage {W : Set (Pt ι)} (h : Bdd W) (B : GL ι ℚ_[ℓ]) : Bdd (lin B.1 ⁻¹' W) := (bdd_lin h B⁻¹.1).subset fun x m => ⟨_, m, inv_lin B x⟩

end SteinbergForms.Local.LocalThetaSections
