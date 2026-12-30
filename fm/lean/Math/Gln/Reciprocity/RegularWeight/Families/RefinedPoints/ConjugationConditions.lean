import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Matrix TensorProduct
open PadicHodge

noncomputable section
namespace NonPolarizableAndCovers.RefinedPointConjugation
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def conjugateRep₃ (X : GL (Fin N) (Qp p)) (ρ : LRep p N) : LRep p N := fun g => X * ρ g * X⁻¹

theorem rho_one {H : Subgroup (Γ p)} {ρ : LRep p N} (h : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) : ρ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem rho_inv {H : Subgroup (Γ p)} {ρ : LRep p N} (h : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {g : Γ p}
    (hg : g ∈ H) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have := h g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, rho_one h] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem isLocalRep_conjugateRep {H : Subgroup (Γ p)} {ρ : LRep p N} (X : GL (Fin N) (Qp p)) (h : IsRepL H ρ) :
    IsRepL H (conjugateRep₃ X ρ) := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · simp only [conjugateRep₃, h.2.1 a ha b hb, mul_assoc, inv_mul_cancel_left]
  · have : (fun g => (conjugateRep₃ X ρ g).val) = fun g => X.val * (ρ g).val * (X⁻¹).val := by
      funext g; simp [conjugateRep₃]
    rw [this]
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h.2.2


theorem mat_mem {F : PadicCoeffField p} {A B : Matrix (Fin N) (Fin N) (Qp p)} (hA : ∀ s t, A s t ∈ F) (hB : ∀ s t, B s t ∈ F) :
    ∀ s t, (A * B) s t ∈ F := fun s t => by
  rw [Matrix.mul_apply]; exact sum_mem fun i _ => mul_mem (hA s i) (hB i t)

def ents (X : GL (Fin N) (Qp p)) : Set (Qp p) :=
  Set.range (fun z : Fin N × Fin N => X.val z.1 z.2) ∪ Set.range (fun z : Fin N × Fin N => (X⁻¹).val z.1 z.2)

instance (X : GL (Fin N) (Qp p)) : Finite (ents X) := (Set.finite_range _ |>.union (Set.finite_range _)).to_subtype

theorem finiteDimensional_adjoin_entries (X : GL (Fin N) (Qp p)) : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (ents X)) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem finiteRep_conjugateRep {H : Subgroup (Γ p)} {ρ : LRep p N} (X : GL (Fin N) (Qp p)) (h : Classicality.IsIntegralRepOverFiniteExt H ρ)
    (hi : ∀ g ∈ H, ∀ s t, ‖(conjugateRep₃ X ρ g).val s t‖ ≤ 1) : Classicality.IsIntegralRepOverFiniteExt H (conjugateRep₃ X ρ) := by
  obtain ⟨hr, -, E, hE, hm⟩ := h
  refine ⟨isLocalRep_conjugateRep X hr, fun g hg s t => ⟨hi g hg s t, ?_⟩, ?_⟩
  · have : (conjugateRep₃ X ρ g)⁻¹ = conjugateRep₃ X ρ g⁻¹ := by
      simp only [conjugateRep₃, mul_inv_rev, inv_inv, rho_inv hr.2.1 hg, mul_assoc]
    rw [this]; exact hi _ (H.inv_mem hg) s t
  · have := finiteDimensional_adjoin_entries X
    refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] (ents X), inferInstance, fun g hg s t => ?_⟩
    have hX : ∀ s t, X.val s t ∈ E ⊔ IntermediateField.adjoin ℚ_[p] (ents X) := fun s t =>
      le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨(s, t), rfl⟩))
    have hY : ∀ s t, (X⁻¹).val s t ∈ E ⊔ IntermediateField.adjoin ℚ_[p] (ents X) := fun s t =>
      le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ (Or.inr ⟨(s, t), rfl⟩))
    have hR : ∀ s t, (ρ g).val s t ∈ E ⊔ IntermediateField.adjoin ℚ_[p] (ents X) := fun s t =>
      le_sup_left (b := IntermediateField.adjoin ℚ_[p] (ents X)) (hm g hg s t)
    exact mat_mem (mat_mem hX hR) hY s t

theorem map_lmul {T : Type} [CommRing T] [Algebra (Qp p) T] (f : T →ₐ[Qp p] T) (X : Matrix (Fin N) (Fin N) (Qp p))
    (W : Matrix (Fin N) (Fin N) T) : (X.map (algebraMap (Qp p) T) * W).map f = X.map (algebraMap (Qp p) T) * W.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, AlgHom.commutes]

theorem map_alg {T : Type} [CommRing T] [Algebra (Qp p) T] (f : T →ₐ[Qp p] T) (X : Matrix (Fin N) (Fin N) (Qp p)) :
    (X.map (algebraMap (Qp p) T)).map f = X.map (algebraMap (Qp p) T) := by
  ext i j; simp [AlgHom.commutes]

theorem act_conjugateRep {B : Type} [CommRing B] [Algebra ℤ_[p] B] (σ : Γ p → B →ₐ[ℤ_[p]] B) (ρ : LRep p N)
    (X : GL (Fin N) (Qp p)) (g : Γ p) (W : Matrix (Fin N) (Fin N) (Qp p ⊗[ℤ_[p]] B)) :
    act σ (conjugateRep₃ X ρ) g (X.val.map (algebraMap _ _) * W) = X.val.map (algebraMap _ _) * act σ ρ g W := by
  have hXX : (X⁻¹).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] B)) * X.val.map (algebraMap _ _) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [act, conjugateRep₃, Units.val_mul, Matrix.map_mul]
  rw [map_alg (algClosureTensorMap (σ g)), mul_assoc, mul_assoc, ← mul_assoc _ (X.val.map _), hXX, one_mul]

def glBaseChange {T : Type} [CommRing T] [Algebra (Qp p) T] (X : GL (Fin N) (Qp p)) : GL (Fin N) T :=
  Matrix.GeneralLinearGroup.map (algebraMap (Qp p) T) X

theorem coe_gmap {T : Type} [CommRing T] [Algebra (Qp p) T] (X : GL (Fin N) (Qp p)) :
    (glBaseChange (T := T) X).val = X.val.map (algebraMap (Qp p) T) := rfl

theorem crystalline_conjugateRep {H : Subgroup (Γ p)} {ρ : LRep p N} (X : GL (Fin N) (Qp p)) (h : Crys H ρ) : Crys H (conjugateRep₃ X ρ) := by
  obtain ⟨hr, W, hW⟩ := h
  refine ⟨isLocalRep_conjugateRep X hr, glBaseChange X * W, fun g hg => ?_⟩
  rw [Units.val_mul, coe_gmap, act_conjugateRep, hW g hg]

theorem frobeniusMatrix_conjugateRep {H : Subgroup (Γ p)} {ρ : LRep p N} {f : ℕ} {A : Matrix (Fin N) (Fin N) (Qp p)} (X : GL (Fin N) (Qp p))
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H (conjugateRep₃ X ρ) f A := by
  obtain ⟨W, hW, hφ⟩ := h
  refine ⟨glBaseChange X * W, fun g hg => ?_, ?_⟩
  · rw [Units.val_mul, coe_gmap, act_conjugateRep, hW g hg]
  · rw [Units.val_mul, coe_gmap, ← AlgHom.coe_pow, map_lmul, AlgHom.coe_pow, hφ, mul_assoc]

def fdInv (δ : Γ p) : Qp p →+* BdRPlus p := (PadicHodge.G.fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom

theorem fdInv_apply (δ : Γ p) (x : Qp p) : fdInv δ x = PadicHodge.G.fD p (δ⁻¹ x) := rfl

def translatedEntries (δ : Γ p) (X : GL (Fin N) (Qp p)) : Set (Qp p) := (fun x => (δ⁻¹ : Γ p) x) '' ents X

instance (δ : Γ p) (X : GL (Fin N) (Qp p)) : Finite (translatedEntries δ X) := (Set.toFinite (ents X) |>.image _).to_subtype

theorem fix_open (δ : Γ p) (X : GL (Fin N) (Qp p)) :
    IsOpen ((IntermediateField.adjoin ℚ_[p] (translatedEntries δ X)).fixingSubgroup : Set (Γ p)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := translatedEntries δ X) fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.fixingSubgroup_isOpen _

theorem deRhamBasis_conj {ρ : LRep p N} {δ : Γ p} {w : Fin N → ℤ} (X : GL (Fin N) (Qp p)) (h : PhiModuleTheory.T.DBs ρ δ w) :
    PhiModuleTheory.T.DBs (conjugateRep₃ X ρ) δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  refine ⟨U ⊓ (IntermediateField.adjoin ℚ_[p] (translatedEntries δ X)).fixingSubgroup,
    Matrix.GeneralLinearGroup.map (fdInv δ) X * M, hU.inter (fix_open δ X), fun g hg => ?_⟩
  have hfix : (X.val.map (fdInv δ)).map (PadicHodge.σDp g) = X.val.map (fdInv δ) := by
    ext i j
    simp only [Matrix.map_apply, fdInv_apply, PadicHodge.G.galois_algClosureToBdRPlus]
    congr 1
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.2 _
      (IntermediateField.subset_adjoin _ _ ⟨_, Or.inl ⟨(i, j), rfl⟩, rfl⟩)
  have hXX : (X⁻¹).val.map (fdInv δ) * X.val.map (fdInv δ) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have key := hM g hg.1
  change (ρ g).val.map (fdInv δ) * M.val.map (PadicHodge.σDp g) * _ = M.val at key
  change (conjugateRep₃ X ρ g).val.map (fdInv δ) * (X.val.map (fdInv δ) * M.val).map (PadicHodge.σDp g) * _ = X.val.map (fdInv δ) * M.val
  simp only [conjugateRep₃, Units.val_mul, Matrix.map_mul, hfix]
  simp only [mul_assoc]
  rw [← mul_assoc ((X⁻¹).val.map (fdInv δ)), hXX, one_mul]
  congr 1
  rw [← mul_assoc]; exact key

end NonPolarizableAndCovers.RefinedPointConjugation

end
end
section

open Filter Polynomial
open LocalLiftingRing (Cf)

noncomputable section
namespace NonPolarizableAndCovers
namespace RootsOfUnityFieldCounting
open PadicHodge in
theorem limPts_congr {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} {m M N : ℕ}
    {ρ ρ' : Γ p → Matrix (Fin N) (Fin N) (Qp p)} {w w' s : Γ p → Fin N → ℤ} {A A' : ℕ → Qp p}
    (h : Classicality.LimPts H f T π m M ρ w s A) (hw : w = w') (hρ : ∀ g ∈ H, ρ g = ρ' g) (hA : ∀ i ≤ m, A i = A' i) :
    Classicality.LimPts H f T π m M ρ' w' s A' := by
  subst hw
  obtain ⟨r, k, α, h1, h2, h3, h4⟩ := h
  exact ⟨r, k, α, h1, h2, fun ε hε => (h3 ε hε).mono fun n hn g hg a b => hρ g hg ▸ hn g hg a b,
    fun i hi => hA i hi ▸ h4 i hi⟩

theorem card_lt {m i : ℕ} (hi : i ≤ m) : (Finset.univ.filter fun l : Fin m => l.val < i).card = i := by
  rw [Fin.card_filter_val_lt]
  omega

theorem partialWeightSum_add_const {m i : ℕ} (w : Fin m → ℤ) (c : ℤ) (hi : i ≤ m) : PeriodModule.partialWeightSum (fun k => w k + c) i = PeriodModule.partialWeightSum w i + c * i := by
  unfold PeriodModule.partialWeightSum
  have : ∀ l : Fin m, (if l.val < i then w l + c else 0) = (if l.val < i then w l else 0) + if l.val < i then c else 0 :=
    fun l => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, card_lt hi, nsmul_eq_mul, mul_comm]

theorem exists_mu (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ z : AutomorphyLiftingStatement.Ql l, z ^ n = 1 → z ∈ E₁ := by
  refine ⟨IntermediateField.adjoin ℚ_[l] (nthRootsFinset n (1 : AutomorphyLiftingStatement.Ql l) : Set (AutomorphyLiftingStatement.Ql l)), ?_, fun z hz =>
    IntermediateField.subset_adjoin _ _ (by simpa [mem_nthRootsFinset hn] using hz)⟩
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  have hx' : x ^ n = 1 := (mem_nthRootsFinset hn (1 : AutomorphyLiftingStatement.Ql l)).1 (by simpa using hx)
  exact ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hx']⟩
theorem card_ge {V : Type*} [Fintype V] (d : V → ℕ) (c : ℕ) (v₀ : V) (hd : ∀ v, 0 < d v)
    (hm : ∀ v, c * d v ≤ ∑ v', d v') : c ≤ Fintype.card V := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ d ⟨v₀, Finset.mem_univ _⟩
  have h1 : ∑ v', d v' ≤ Fintype.card V * d v := by
    calc ∑ v', d v' ≤ ∑ _v' : V, d v := Finset.sum_le_sum fun v' _ => hv v' (Finset.mem_univ _)
    _ = _ := by simp [Finset.card_univ]
  exact le_of_mul_le_mul_right ((hm v).trans h1) (hd v)

end RootsOfUnityFieldCounting
end NonPolarizableAndCovers
end
end
section

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql)

noncomputable section
namespace NonPolarizableAndCovers
namespace PadicUnitGap
variable {l : ℕ} [Fact l.Prime]

theorem mul_near {x y : Ql l} (hx : ‖x‖ ≤ 1) (hx1 : ‖x - 1‖ < 1) (hy1 : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]
  refine LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ ?_ hx1
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) hy1

theorem norm_le_of_near {x : Ql l} (hx1 : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  have : x = (x - 1) + 1 := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1.le (by simp))

theorem pow_near {x : Ql l} (hx1 : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mul_near (norm_le_of_near ih) ih hx1

theorem norm_nat_one {n : ℕ} (hn : n.Prime) (hnl : n ≠ l) : ¬ ‖(n : Ql l)‖ < 1 := by
  have : (n : Ql l) = ((n : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff]
  intro h
  exact hnl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hn).1 h).symm

theorem root_far {ζ : Ql l} {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (hz : ζ ^ p = 1) (hz1 : ζ ≠ 1) : ¬ ‖ζ - 1‖ < 1 := by
  intro h
  have hs : ∑ k ∈ Finset.range p, ζ ^ k = 0 := by
    have := geom_sum_mul ζ p
    rw [hz, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hz1)
  have hb : ∀ n, ‖∑ k ∈ Finset.range n, (ζ ^ k - 1)‖ < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; exact LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ ih (pow_near h n)
  have := hb p
  rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg] at this
  exact norm_nat_one hp hpl this

theorem key {a b ζ : Ql l} {N p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (hc : N.Coprime p) (hζ : ‖ζ‖ ≤ 1)
    (ha : ‖a ^ N - 1‖ < 1) (hb : ‖b ^ N - 1‖ < 1) (hz : ζ ^ p = 1) (hz1 : ζ ≠ 1) : ¬ ‖ζ * (a * b) - 1‖ < 1 := by
  intro h
  have hab : ‖(a * b) ^ N - 1‖ < 1 := by rw [mul_pow]; exact mul_near (norm_le_of_near ha) ha hb
  have hx := pow_near h N
  rw [mul_pow] at hx
  have hzN : ‖ζ ^ N - 1‖ < 1 := by
    have : ζ ^ N - 1 = (ζ ^ N * (a * b) ^ N - 1) - ζ ^ N * ((a * b) ^ N - 1) := by ring
    rw [this, sub_eq_add_neg]
    refine LocalLiftingRing.norm_add_lt_of_lt_of_lt₂ hx ?_
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ)) hab
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  have : ζ = (ζ ^ N) ^ u := by rw [← pow_mul, pow_eq_pow_mod _ hz, hu, pow_one]
  exact root_far hp hpl hz hz1 (this ▸ pow_near hzN u)

theorem inv_val {E : Cf l} (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l) = ((u : OE E) : Ql l)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have := congrArg (fun x : OE E => (x : Ql l)) u.mul_inv
  first
  | exact (MulMemClass.coe_mul _ _).symm.trans (this.trans OneMemClass.coe_one)
  | (push_cast at this; exact this)

theorem norm_unit {E : Cf l} (u : (OE E)ˣ) : ‖((u : OE E) : Ql l)‖ = 1 :=
  le_antisymm (LocalLiftingRing.nle _) (not_lt.1 (LocalLiftingRing.unit_iff.1 u.isUnit))

theorem unit_gap {E : Cf l} {N p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (hc : N.Coprime p) (a b c d : (OE E)ˣ)
    (ha : ‖((a : OE E) : Ql l) ^ N - 1‖ < 1) (hb : ‖((b : OE E) : Ql l) ^ N - 1‖ < 1)
    (hz : (((c * d : (OE E)ˣ) : OE E) : Ql l) ^ p = 1) (hz1 : (((c * d : (OE E)ˣ) : OE E) : Ql l) ≠ 1) :
    IsUnit (((c * a : (OE E)ˣ) : OE E) - (((d * b)⁻¹ : (OE E)ˣ) : OE E)) := by
  rw [LocalLiftingRing.unit_iff]
  intro h
  have e : (((((c * a : (OE E)ˣ) : OE E) - (((d * b)⁻¹ : (OE E)ˣ) : OE E) : OE E)) : Ql l) =
      (((d * b : (OE E)ˣ) : OE E) : Ql l)⁻¹ * ((((c * d : (OE E)ˣ) : OE E) : Ql l) * (((a : OE E) : Ql l) * ((b : OE E) : Ql l)) - 1) := by
    have hd : ((d : OE E) : Ql l) ≠ 0 := fun h0 => by simpa [h0] using norm_unit d
    have hb0 : ((b : OE E) : Ql l) ≠ 0 := fun h0 => by simpa [h0] using norm_unit b
    rw [AddSubgroupClass.coe_sub, inv_val]
    push_cast
    field_simp
  rw [e, norm_mul, norm_inv, norm_unit, inv_one, one_mul] at h
  exact key hp hpl hc (LocalLiftingRing.nle _) ha hb hz hz1 h
end PadicUnitGap
end NonPolarizableAndCovers
end
end
