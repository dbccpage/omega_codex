import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.EigenvectorPurity

namespace PhiModuleTheory.G.WeightSpaceShift
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mem_maxGenEigenspace_toLin_iff (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) (x : Fin n → Qp p) :
    x ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α ↔ ∃ k : ℕ, ((Φ - α • 1) ^ k) *ᵥ x = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have e : Matrix.toLin' Φ - α • (1 : Module.End (Qp p) (Fin n → Qp p)) = Matrix.toLin' (Φ - α • 1) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]; rfl
  simp_rw [e, ← Matrix.toLin'_pow, Matrix.toLin'_apply]

theorem pow_rel {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (h : Φ * M = s • (M * Φ)) (α : Qp p) (k : ℕ) :
    (Φ - (s * α) • 1) ^ k * M = s ^ k • (M * (Φ - α • 1) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Φ - (s * α) • 1) * M = s • (M * (Φ - α • 1)) := by
      rw [Matrix.sub_mul, h, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_sub, mul_smul]
    rw [pow_succ, Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, ← pow_succ, ← pow_succ']

theorem mulVec_mem_maxGenEigenspace_mul {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (h : Φ * M = s • (M * Φ)) {α : Qp p}
    {x : Fin n → Qp p} (hx : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) :
    M *ᵥ x ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) (s * α) := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace_toLin_iff Φ α x).1 hx
  refine (mem_maxGenEigenspace_toLin_iff Φ _ _).2 ⟨k, ?_⟩
  rw [Matrix.mulVec_mulVec, pow_rel h α k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero,
    smul_zero]

theorem shift_wt (ι : Qp p ≃+* ℂ) {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (h : Φ * M = s • (M * Φ))
    {c : ℝ} {x : Fin n → Qp p} (hx : x ∈ SemistableCompatibility.weightSpace₃ ι Φ c) : M *ᵥ x ∈ SemistableCompatibility.weightSpace₃ ι Φ (‖ι s‖ ^ 2 * c) := by
  have : SemistableCompatibility.weightSpace₃ ι Φ c ≤ (SemistableCompatibility.weightSpace₃ ι Φ (‖ι s‖ ^ 2 * c)).comap (Matrix.toLin' M) := by
    refine iSup₂_le fun α hα y hy => ?_
    have hα' : ‖ι α‖ ^ 2 = c := hα
    rw [Submodule.mem_comap, Matrix.toLin'_apply]
    have := wt_ge (R := Φ) ι (s * α) (mulVec_mem_maxGenEigenspace_mul h hy)
    rwa [map_mul, norm_mul, mul_pow, hα'] at this
  have := this hx
  rwa [Submodule.mem_comap, Matrix.toLin'_apply] at this

end
end PhiModuleTheory.G.WeightSpaceShift
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace PhiModuleTheory.G.MonodromyWeightShift
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def wV (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (Q : ℝ) (w i : ℤ) :
    Submodule (Qp p) (Fin n → Qp p) := SemistableCompatibility.weightSpace₃ ι Φ (Q ^ (w + i))

variable {ι : Qp p ≃+* ℂ} {Φ N Y : Matrix (Fin n) (Fin n) (Qp p)} {q : Qp p} {w : ℤ}

theorem N_shift (hQ : 1 < ‖ι q‖) (hN : Φ * N = q⁻¹ • (N * Φ)) {i : ℤ} {x : Fin n → Qp p}
    (hx : x ∈ wV ι Φ ‖ι q‖ w i) : N *ᵥ x ∈ wV ι Φ ‖ι q‖ w (i - 2) := by
  have := WeightSpaceShift.shift_wt ι hN hx
  have hQ0 : ‖ι q‖ ≠ 0 := (zero_lt_one.trans hQ).ne'
  have e : ‖ι q⁻¹‖ ^ 2 * ‖ι q‖ ^ (w + i) = ‖ι q‖ ^ (w + (i - 2)) := by
    rw [map_inv₀, norm_inv, show w + (i - 2) = (w + i) - 2 by ring, zpow_sub₀ hQ0 (w + i) 2, zpow_ofNat]; ring
  rw [e] at this; exact this

theorem Y_shift (hQ : 1 < ‖ι q‖) (hY : Φ * Y = q • (Y * Φ)) {i : ℤ} {x : Fin n → Qp p}
    (hx : x ∈ wV ι Φ ‖ι q‖ w i) : Y *ᵥ x ∈ wV ι Φ ‖ι q‖ w (i + 2) := by
  have := WeightSpaceShift.shift_wt ι hY hx
  have hQ0 : ‖ι q‖ ≠ 0 := (zero_lt_one.trans hQ).ne'
  have e : ‖ι q‖ ^ 2 * ‖ι q‖ ^ (w + i) = ‖ι q‖ ^ (w + (i + 2)) := by
    rw [show w + (i + 2) = (w + i) + 2 by ring, zpow_add₀ hQ0 (w + i) 2, zpow_ofNat]; ring
  rw [e] at this; exact this

theorem N_pow_shift (hQ : 1 < ‖ι q‖) (hN : Φ * N = q⁻¹ • (N * Φ)) {i : ℤ} {x : Fin n → Qp p}
    (hx : x ∈ wV ι Φ ‖ι q‖ w i) (k : ℕ) : N ^ k *ᵥ x ∈ wV ι Φ ‖ι q‖ w (i - 2 * k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := N_shift hQ hN ih
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    convert this using 2; push_cast; ring

theorem bij {Q : ℝ} (hP : SemistableCompatibility.PurePair ι Q w Φ N) (k : ℕ) :
    Set.BijOn (fun x => N ^ k *ᵥ x) (wV ι Φ Q w k) (wV ι Φ Q w (-k)) := by
  have := hP.2 k
  rwa [sub_eq_add_neg] at this

end
end PhiModuleTheory.G.MonodromyWeightShift
end
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.MonodromyWeightShift

namespace PhiModuleTheory.G.WeightShiftVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {ι : Qp p ≃+* ℂ} {Φ N Y : Matrix (Fin n) (Fin n) (Qp p)} {q : Qp p} {w : ℤ}

theorem Y_zero (hQ : 1 < ‖ι q‖) (hP : SemistableCompatibility.PurePair ι ‖ι q‖ w Φ N) (hN : Φ * N = q⁻¹ • (N * Φ))
    (hY : Φ * Y = q • (Y * Φ)) (hc : Y * N = N * Y) (hnil : IsNilpotent N) : Y = 0 := by
  have cmv : ∀ (k : ℕ) (x : Fin n → Qp p), Y *ᵥ (N ^ k *ᵥ x) = N ^ k *ᵥ (Y *ᵥ x) := fun k x => by
    have cY : Commute Y N := hc
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (cY.pow_right k).eq]
  obtain ⟨m, hm⟩ := hnil
  have big : ∀ k : ℕ, m ≤ k → ∀ x ∈ wV ι Φ ‖ι q‖ w k, x = 0 := fun k hk x hx =>
    (bij hP k).injOn hx (Submodule.zero_mem _) (by
      show N ^ k *ᵥ x = N ^ k *ᵥ 0
      rw [pow_eq_zero_of_le hk hm, Matrix.zero_mulVec, Matrix.zero_mulVec])
  have prim : ∀ i : ℕ, ∀ x ∈ wV ι Φ ‖ι q‖ w i, N ^ (i + 1) *ᵥ x = 0 → Y *ᵥ x = 0 := fun i x hx h0 => by
    have h1 : Y *ᵥ x ∈ wV ι Φ ‖ι q‖ w ((i + 2 : ℕ) : ℤ) := by
      have := Y_shift hQ hY hx; push_cast; exact this
    refine (bij hP (i + 2)).injOn h1 (Submodule.zero_mem _) ?_
    show N ^ (i + 2) *ᵥ (Y *ᵥ x) = N ^ (i + 2) *ᵥ 0
    rw [← cmv, show i + 2 = (i + 1) + 1 by ring, pow_succ', ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have step : ∀ i : ℕ, (∀ x ∈ wV ι Φ ‖ι q‖ w ((i + 2 : ℕ) : ℤ), Y *ᵥ x = 0) →
      ∀ x ∈ wV ι Φ ‖ι q‖ w i, Y *ᵥ x = 0 := fun i ih x hx => by
    have h1 : N ^ (i + 1) *ᵥ x ∈ wV ι Φ ‖ι q‖ w (-((i + 2 : ℕ) : ℤ)) := by
      have := N_pow_shift hQ hN hx (i + 1)
      convert this using 2; push_cast; ring
    obtain ⟨u, hu, hue⟩ := (bij hP (i + 2)).surjOn h1
    have hue' : N ^ (i + 1 + 1) *ᵥ u = N ^ (i + 1) *ᵥ x := hue
    have hNu : N *ᵥ u ∈ wV ι Φ ‖ι q‖ w i := by
      have := N_shift hQ hN hu
      convert this using 2; push_cast; ring
    have hx' : x - N *ᵥ u ∈ wV ι Φ ‖ι q‖ w i := Submodule.sub_mem _ hx hNu
    have h0 : N ^ (i + 1) *ᵥ (x - N *ᵥ u) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ, hue', sub_self]
    have e : x = (x - N *ᵥ u) + N *ᵥ u := by abel
    rw [e, Matrix.mulVec_add, prim i _ hx' h0, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, ih u hu,
      Matrix.mulVec_zero, add_zero]
  have desc : ∀ j i : ℕ, m ≤ i + j → ∀ x ∈ wV ι Φ ‖ι q‖ w i, Y *ᵥ x = 0 := by
    intro j
    induction j with
    | zero => intro i h x hx; rw [big i (by omega) x hx, Matrix.mulVec_zero]
    | succ j ih => intro i h; exact step i (ih (i + 2) (by omega))
  have pos : ∀ i : ℕ, ∀ x ∈ wV ι Φ ‖ι q‖ w i, Y *ᵥ x = 0 := fun i => desc m i (by omega)
  have neg : ∀ i : ℕ, ∀ x ∈ wV ι Φ ‖ι q‖ w (-(i : ℤ)), Y *ᵥ x = 0 := fun i x hx => by
    obtain ⟨u, hu, rfl⟩ := (bij hP i).surjOn hx
    show Y *ᵥ (N ^ i *ᵥ u) = 0
    rw [cmv, pos i u hu, Matrix.mulVec_zero]
  have all : ∀ i : ℤ, ∀ x ∈ wV ι Φ ‖ι q‖ w i, Y *ᵥ x = 0 := fun i => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact pos k
    · exact neg k
  have hk : (⨆ i : ℤ, wV ι Φ ‖ι q‖ w i) ≤ LinearMap.ker (Matrix.toLin' Y) :=
    iSup_le fun i x hx => by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact all i x hx
  have hall : ∀ x, Y *ᵥ x = 0 := fun x => by
    have hx : x ∈ (⨆ i : ℤ, wV ι Φ ‖ι q‖ w i) := by
      rw [show (⨆ i : ℤ, wV ι Φ ‖ι q‖ w i) = ⊤ from hP.1]; trivial
    have := hk hx
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
  ext i j
  have := congrFun (hall (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

end
end PhiModuleTheory.G.WeightShiftVanishing
end
section

open scoped Matrix
open PadicHodge Polynomial

namespace PhiModuleTheory.G.GenericityFromPurity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem wd_res {H H' : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ r N) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨⟨-, a2, a3⟩, H₀, W, b, -, d, f, g⟩ := h
  refine ⟨⟨ho, fun x hx y hy => a2 x (hle hx) y (hle hy), a3.mono fun x hx => hle hx⟩, H₀ ⊓ H', W, ?_,
    inf_le_right, fun x hx => d x hx.1, f, fun x hx => g x (hle hx)⟩
  rw [Subgroup.coe_inf]; exact b.inter ho

theorem inv_conj_mul_inv_conj (Z : GL (Fin n) (Qp p)) (A B : Matrix (Fin n) (Fin n) (Qp p)) :
    Z⁻¹.val * A * Z.val * (Z⁻¹.val * B * Z.val) = Z⁻¹.val * (A * B) * Z.val := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z.val, Z.mul_inv, Matrix.one_mul]

theorem inv_conj_eq_of_mul_eq_mul {Z : GL (Fin n) (Qp p)} {A B : Matrix (Fin n) (Fin n) (Qp p)} (h : A * Z.val = Z.val * B) :
    Z⁻¹.val * A * Z.val = B := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Z.inv_mul, Matrix.one_mul]

theorem gen_core (hW : SemistableCompatibility.T.WeilDeligneLaws p) (ι : Qp p ≃+* ℂ) (w : ℤ) (H H' : Subgroup (Γ p)) (ρ : LRep p n)
    (hpl : SemistableCompatibility.IsWeilDelignePure ι w H ρ) (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsWeilDeligneGeneric H' ρ := by
  obtain ⟨r0, N0, hWD0, hpure⟩ := hpl
  intro r N hWD Y hY hc
  have hWD0' := wd_res hWD0 hle ho
  obtain ⟨Z, hZN, hZr⟩ := hW.uq n H' ρ r0 N0 r N hWD0' hWD
  obtain ⟨g, hg, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open ho
  have hs := hW.str n H' ρ r0 N0 hWD0'
  have hP := hpure g (hle hg) f hf hd
  have hΦ : Z⁻¹.val * r g * Z.val = r0 g := inv_conj_eq_of_mul_eq_mul (hZr g hg ⟨0, f, hd⟩)
  have hN0 : Z⁻¹.val * N * Z.val = N0 := inv_conj_eq_of_mul_eq_mul hZN
  have hYg := hY g hg 0 f hd
  rw [pow_zero, one_smul] at hYg
  have hNg := hs.2.2.2.1 g hg 0 f hd
  rw [pow_zero, one_smul] at hNg
  set q : Qp p := (p : Qp p) ^ f with hq
  have hqn : ‖ι q‖ = (p : ℝ) ^ f := by simp [hq, map_pow, norm_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hQ : 1 < ‖ι q‖ := by rw [hqn]; exact one_lt_pow₀ hp1 hf.ne'
  have q0 : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hY' : r0 g * (Z⁻¹.val * Y * Z.val) = q • (Z⁻¹.val * Y * Z.val * r0 g) := by
    rw [← hΦ, inv_conj_mul_inv_conj, inv_conj_mul_inv_conj, hYg, Matrix.mul_smul, Matrix.smul_mul]
  have hc' : Z⁻¹.val * Y * Z.val * N0 = N0 * (Z⁻¹.val * Y * Z.val) := by
    rw [← hN0, inv_conj_mul_inv_conj, inv_conj_mul_inv_conj, hc]
  have hN' : r0 g * N0 = q⁻¹ • (N0 * r0 g) := by
    rw [← hNg, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have hP' : SemistableCompatibility.PurePair ι ‖ι q‖ w (r0 g) N0 := by rw [hqn]; exact hP
  have h0 := PhiModuleTheory.G.WeightShiftVanishing.Y_zero hQ hP' hN' hY' hc' hs.1
  have e : Y = Z.val * (Z⁻¹.val * Y * Z.val) * Z⁻¹.val := by
    simp only [← Matrix.mul_assoc]; rw [Z.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Z.mul_inv, Matrix.mul_one]
  rw [e, h0, Matrix.mul_zero, Matrix.zero_mul]

end
end PhiModuleTheory.G.GenericityFromPurity₂
end
section

open PadicHodge

namespace PhiModuleTheory.G
noncomputable section

theorem genL_of_pureL_of_isOpen (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w n (H H' : Subgroup (Γ p)) (ρ : LRep p n), SemistableCompatibility.IsWeilDelignePure ι w H ρ → H' ≤ H →
      IsOpen (H' : Set (Γ p)) → SemistableCompatibility.IsWeilDeligneGeneric H' ρ :=
  fun ι w _ H H' ρ h hle ho => PhiModuleTheory.G.GenericityFromPurity₂.gen_core hW ι w H H' ρ h hle ho

theorem pureL_of_pure0 (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w n (H : Subgroup (Γ p)) (ρ : LRep p n), SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ → SemistableCompatibility.IsWeilDelignePure ι w H ρ :=
  fun ι w _ _ _ ⟨r, hr, h⟩ => ⟨r, 0, hr, fun g hg f hf hd =>
    PhiModuleTheory.G.PurePairMonodromyZero.purePair_zero_of_norm_roots ι (one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hf.ne') w
      (h g hg f hf hd)⟩

theorem pureL_and_tyL_of_rank_two (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w (H : Subgroup (Γ p)) (ρ : LRep p 2) r N (f₀ : ℕ) (g₀ : Γ p), IsWeilDeligneRepOf H ρ r N → N ≠ 0 →
      (∀ g ∈ H, Deg g 0 0 → r g = 1) → g₀ ∈ H → 0 < f₀ → Deg g₀ 0 f₀ →
      ‖ι (r g₀).det‖ = ((p : ℝ) ^ f₀) ^ w → SemistableCompatibility.IsWeilDelignePure ι w H ρ ∧ SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H ρ :=
  fun ι w _ ρ _ N f₀ g₀ h1 h2 h3 h4 h5 h6 h7 => PhiModuleTheory.G.DegreeDeterminantNorm.two_core hW ι w ρ N f₀ g₀ h1 h2 h3 h4 h5 h6 h7

end
end PhiModuleTheory.G
end
section

open PadicHodge PadicHodge.W SemistableCompatibility

namespace PhiModuleTheory.G
variable (p : ℕ) [Fact p.Prime]

theorem pure_and_type_restrict (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w n (H H' : Subgroup (Γ p)) (ρ ρ' : LRep p n) (Y : GL (Fin n) (Qp p)) (s : Γ p),
    IsOpen (H' : Set (Γ p)) → (∀ g ∈ H', s⁻¹ * g * s ∈ H) → (∀ g ∈ H', ρ' g = Y * ρ (s⁻¹ * g * s) * Y⁻¹) →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι w H' ρ') ∧ (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι w H' ρ') ∧ ∀ J, TyL J H ρ → TyL J H' ρ' := by
  intro ι w n H H' ρ ρ' Y s ho h1 e
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, N, hr, hp⟩
    exact ⟨_, N, wd_res ho h1 e hr, fun g hg f hf hd => hp _ (h1 g hg) f hf (deg_conj s hd)⟩
  · rintro ⟨r, hr, hp⟩
    exact ⟨_, wd_res ho h1 e hr, fun g hg f hf hd => hp _ (h1 g hg) f hf (deg_conj s hd)⟩
  · rintro J ⟨r, hr⟩
    exact ⟨_, wd_res ho h1 e hr⟩

end PhiModuleTheory.G
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace GenEigenspaceWeightBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev gE (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) : Submodule (Qp p) (Fin n → Qp p) :=
  maxGenEigenspace (Matrix.toLin' Φ) α

theorem gE_le_wt (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) {α : Qp p} {c : ℝ}
    (h : ‖ι α‖ ^ 2 = c) : gE Φ α ≤ weightSpace₃ ι Φ c :=
  le_biSup (fun α => gE Φ α) (show α ∈ {α : Qp p | ‖ι α‖ ^ 2 = c} from h)

theorem wt_indep (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) : iSupIndep (weightSpace₃ ι Φ) := by
  rw [iSupIndep_def]
  intro c
  have h1 : (⨆ (c' : ℝ) (_ : c' ≠ c), weightSpace₃ ι Φ c') ≤ ⨆ α ∈ {α : Qp p | ‖ι α‖ ^ 2 ≠ c}, gE Φ α :=
    iSup₂_le fun c' hc' => iSup₂_le fun α hα =>
      le_biSup (fun α => gE Φ α) (show ‖ι α‖ ^ 2 ≠ c from fun h => hc' ((show ‖ι α‖ ^ 2 = c' from hα).symm.trans h))
  exact ((independent_maxGenEigenspace _).disjoint_biSup_biSup
    (Set.disjoint_left.2 fun α (h1 : ‖ι α‖ ^ 2 = c) (h2 : ‖ι α‖ ^ 2 ≠ c) => h2 h1)).mono_right h1

theorem wt_eq {ι : Qp p ≃+* ℂ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} (k : ℤ → ℝ) (hk : Function.Injective k)
    (A : ℤ → Submodule (Qp p) (Fin n → Qp p)) (hA : ∀ i, A i ≤ weightSpace₃ ι Φ (k i)) (htop : iSup A = ⊤) (i : ℤ) :
    A i = weightSpace₃ ι Φ (k i) :=
  have hI : iSupIndep (fun i => weightSpace₃ ι Φ (k i)) := (wt_indep ι Φ).comp hk
  congrFun ((hI.le_iff_eq_of_iSup_eq_top htop).1 fun i => hA i) i

theorem wt_of_ne {ι : Qp p ≃+* ℂ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} (k : ℤ → ℝ)
    (htop : (⨆ i, weightSpace₃ ι Φ (k i)) = ⊤) {α : Qp p} (hα : gE Φ α ≠ ⊥) : ∃ i, ‖ι α‖ ^ 2 = k i := by
  by_contra h
  push Not at h
  apply hα
  have hd : Disjoint (weightSpace₃ ι Φ (‖ι α‖ ^ 2)) (⨆ i, weightSpace₃ ι Φ (k i)) :=
    (wt_indep ι Φ _).mono_right (iSup_le fun i => le_iSup₂_of_le (k i) (fun e => h i e.symm) le_rfl)
  rw [htop, disjoint_top] at hd
  exact eq_bot_iff.2 (hd ▸ gE_le_wt ι Φ rfl)

theorem root_iff (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) : Φ.charpoly.IsRoot α ↔ gE Φ α ≠ ⊥ := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    exact ne_bot_of_le_ne_bot (hasEigenvalue_iff.1 h) eigenspace_le_maxGenEigenspace
  · intro h
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have : 0 < Module.finrank (Qp p) (Fin n → Qp p) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨x, hx⟩
    change maxGenEigenspace (Matrix.toLin' Φ) α ≠ ⊥ at h
    rw [maxGenEigenspace_eq_genEigenspace_finrank] at h
    exact (hasGenEigenvalue_iff_hasEigenvalue this).1 h

theorem wt_top (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (c : ℝ)
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = c) : weightSpace₃ ι Φ c = ⊤ := by
  refine eq_top_iff.2 ((iSup_maxGenEigenspace_eq_top (Matrix.toLin' Φ)).symm.le.trans (iSup_le fun α => ?_))
  by_cases hα : gE Φ α = ⊥
  · change gE Φ α ≤ _
    rw [hα]; exact bot_le
  · exact gE_le_wt ι Φ (h α ((root_iff Φ α).2 hα))

theorem wt_bot {ι : Qp p ≃+* ℂ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {c c' : ℝ} (h : weightSpace₃ ι Φ c = ⊤) (hc : c' ≠ c) :
    weightSpace₃ ι Φ c' = ⊥ := by
  have : Disjoint (weightSpace₃ ι Φ c') (weightSpace₃ ι Φ c) := (wt_indep ι Φ).pairwiseDisjoint hc
  rwa [h, disjoint_top] at this

theorem mem_gE (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) (x : Fin n → Qp p) :
    x ∈ gE Φ α ↔ ∃ k : ℕ, ((Φ - α • 1) ^ k) *ᵥ x = 0 := by
  rw [mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  have e : (Matrix.toLin' Φ - α • 1) ^ k = Matrix.toLin' ((Φ - α • 1) ^ k) := by
    rw [show Matrix.toLin' ((Φ - α • 1) ^ k) = Matrix.toLinAlgEquiv' ((Φ - α • 1) ^ k) from rfl, map_pow,
      map_sub, map_smul, map_one]
    rfl
  rw [e, Matrix.toLin'_apply]

theorem conj_pow {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (hs : s ≠ 0) (h : s • (Φ * M) = M * Φ)
    (β : Qp p) (k : ℕ) : (Φ - (β / s) • 1) ^ k * M = (s⁻¹) ^ k • (M * (Φ - β • 1) ^ k) := by
  have h1 : (Φ - (β / s) • 1) * M = s⁻¹ • (M * (Φ - β • 1)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [← h, smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_smul, div_eq_mul_inv, mul_comm β]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, ← pow_succ', pow_succ]
    congr 1
    exact (pow_succ _ _).symm

theorem gE_map {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (hs : s ≠ 0) (h : s • (Φ * M) = M * Φ)
    {β : Qp p} {x : Fin n → Qp p} (hx : x ∈ gE Φ β) : M *ᵥ x ∈ gE Φ (β / s) := by
  obtain ⟨k, hk⟩ := (mem_gE Φ β x).1 hx
  refine (mem_gE Φ _ _).2 ⟨k, ?_⟩
  rw [Matrix.mulVec_mulVec, conj_pow hs h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero,
    smul_zero]

theorem wt_map (ι : Qp p ≃+* ℂ) {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (hs : s ≠ 0)
    (h : s • (Φ * M) = M * Φ) (c : ℝ) : Set.MapsTo (fun x => M *ᵥ x) (weightSpace₃ ι Φ c) (weightSpace₃ ι Φ (c / ‖ι s‖ ^ 2)) := by
  have : weightSpace₃ ι Φ c ≤ (weightSpace₃ ι Φ (c / ‖ι s‖ ^ 2)).comap (Matrix.toLin' M) :=
    iSup₂_le fun β (hβ : ‖ι β‖ ^ 2 = c) => fun x hx =>
      gE_le_wt ι Φ (show ‖ι (β / s)‖ ^ 2 = c / ‖ι s‖ ^ 2 by rw [map_div₀, norm_div, div_pow, hβ])
        (gE_map hs h hx)
  intro x hx
  have := this hx
  rwa [Submodule.mem_comap, Matrix.toLin'_apply] at this

theorem wt_map_pow (ι : Qp p ≃+* ℂ) {Φ M : Matrix (Fin n) (Fin n) (Qp p)} {s : Qp p} (hs : s ≠ 0)
    (h : s • (Φ * M) = M * Φ) (c : ℝ) (i : ℕ) :
    Set.MapsTo (fun x => (M ^ i) *ᵥ x) (weightSpace₃ ι Φ c) (weightSpace₃ ι Φ (c / (‖ι s‖ ^ 2) ^ i)) := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    intro x hx
    have := wt_map ι hs h _ (ih hx)
    simp only at this
    rwa [Matrix.mulVec_mulVec, ← pow_succ', div_div, ← pow_succ] at this

theorem purePair_zero_iff (ι : Qp p ≃+* ℂ) (Φ : Matrix (Fin n) (Fin n) (Qp p)) {q : ℝ} (hq : 1 < q) (w : ℤ) :
    PurePair ι q w Φ 0 ↔ ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = q ^ w := by
  have inj : Function.Injective fun i : ℤ => q ^ i := zpow_right_injective₀ (by linarith) hq.ne'
  constructor
  · rintro ⟨htop, hb⟩
    have hz : ∀ j : ℤ, j ≠ 0 → weightSpace₃ ι Φ (q ^ (w + j)) = ⊥ := by
      intro j hj
      obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
      · have hi : i ≠ 0 := by exact_mod_cast hj
        refine eq_bot_iff.2 fun x hx => ?_
        have := (hb i).injOn hx (Submodule.zero_mem _) (by simp [zero_pow hi])
        exact (Submodule.mem_bot _).2 this
      · have hi : i ≠ 0 := by simpa using hj
        refine eq_bot_iff.2 fun x hx => ?_
        obtain ⟨y, -, hy⟩ := (hb i).surjOn (show x ∈ (weightSpace₃ ι Φ (q ^ (w - i)) : Set _) by
          rwa [sub_eq_add_neg])
        simp only [zero_pow hi, Matrix.zero_mulVec] at hy
        exact (Submodule.mem_bot _).2 hy.symm
    intro α hα
    obtain ⟨i, hi⟩ := wt_of_ne (fun i => q ^ (w + i)) htop ((root_iff Φ α).1 hα)
    by_cases h0 : i = 0
    · simpa [h0] using hi
    · exact absurd (eq_bot_iff.2 ((gE_le_wt ι Φ hi).trans (hz i h0).le)) ((root_iff Φ α).1 hα)
  · intro h
    have ht := wt_top ι Φ _ h
    have hb : ∀ i : ℤ, i ≠ 0 → weightSpace₃ ι Φ (q ^ (w + i)) = ⊥ := fun i hi =>
      wt_bot ht fun e => hi (by simpa using inj e)
    refine ⟨eq_top_iff.2 (le_iSup_of_le 0 (by simp [ht])), fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero, sub_zero]
      exact Set.bijOn_id _
    · rw [hb i (by exact_mod_cast hi), show w - (i : ℤ) = w + (-i : ℤ) by ring, hb (-i) (by simpa using hi)]
      simp only [Submodule.bot_coe, zero_pow hi, Matrix.zero_mulVec]
      exact Set.bijOn_singleton.2 rfl

end
end GenEigenspaceWeightBound
end PhiModuleTheory.G
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace GenEigenspaceDuality
noncomputable section
open GenEigenspaceWeightBound
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem dual_id {Φ : Matrix (Fin n) (Fin n) (Qp p)} (hΦ : IsUnit Φ.det) (s : Qp p) (x y : Fin n → Qp p) :
    ((s • Φ⁻¹ᵀ) *ᵥ x) ⬝ᵥ (Φ *ᵥ y) = s * (x ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hΦ, Matrix.vecMul_smul,
    Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]

theorem gE_self {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} {y : Fin n → Qp p} (hy : y ∈ gE Φ α) :
    Φ *ᵥ y ∈ gE Φ α := by
  simpa using gE_map (s := 1) one_ne_zero (by rw [one_smul]) hy

theorem gE_surj {Φ : Matrix (Fin n) (Fin n) (Qp p)} {s α β : Qp p} (hab : α * β ≠ s) {y : Fin n → Qp p}
    (hy : y ∈ gE Φ α) : ∃ y' ∈ gE Φ α, s • y' - β • (Φ *ᵥ y') = y := by
  set V := gE Φ α
  set T : (Fin n → Qp p) →ₗ[Qp p] (Fin n → Qp p) := s • LinearMap.id - β • Matrix.toLin' Φ
  have hT : ∀ v, T v = s • v - β • (Φ *ᵥ v) := fun v => by simp [T, Matrix.toLin'_apply]
  have hm : ∀ v ∈ V, T v ∈ V := fun v hv => by
    rw [hT]; exact V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ (gE_self hv))
  set Tr := T.restrict hm
  have hinj : Function.Injective Tr := by
    refine (injective_iff_map_eq_zero Tr).2 fun v hv => ?_
    have h0 : s • v.1 - β • (Φ *ᵥ v.1) = 0 := by
      rw [← hT]; exact congrArg Subtype.val hv
    refine Subtype.ext ?_
    by_cases hb : β = 0
    · have hs : s ≠ 0 := fun h => hab (by rw [hb, h, mul_zero])
      simp only [hb, zero_smul, sub_zero] at h0
      exact (smul_eq_zero.1 h0).resolve_left hs
    · have h1 : v.1 ∈ gE Φ (s / β) := (mem_gE Φ _ _).2 ⟨1, by
        rw [pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        have : β • (Φ *ᵥ v.1) = s • v.1 := (sub_eq_zero.1 h0).symm
        rw [div_eq_inv_mul, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ hb, one_smul]⟩
      have hne : α ≠ s / β := fun h => hab (by rw [h, div_mul_cancel₀ _ hb])
      have hd := (independent_maxGenEigenspace (Matrix.toLin' Φ)).pairwiseDisjoint hne
      exact (Submodule.disjoint_def.1 hd) _ v.2 h1
  obtain ⟨y', hy'⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨y, hy⟩
  refine ⟨y'.1, y'.2, ?_⟩
  rw [← hT]; exact congrArg Subtype.val hy'

theorem orth {Φ : Matrix (Fin n) (Fin n) (Qp p)} (hΦ : IsUnit Φ.det) {s α β : Qp p} (hab : α * β ≠ s)
    {x y : Fin n → Qp p} (hx : x ∈ gE (s • Φ⁻¹ᵀ) β) (hy : y ∈ gE Φ α) : x ⬝ᵥ y = 0 := by
  obtain ⟨m, hm⟩ := (mem_gE _ β x).1 hx
  clear hx
  induction m generalizing x y with
  | zero => simp only [pow_zero, Matrix.one_mulVec] at hm; rw [hm, zero_dotProduct]
  | succ m ih =>
    obtain ⟨y', hy', rfl⟩ := gE_surj hab hy
    have h1 := ih (x := (s • Φ⁻¹ᵀ - β • 1) *ᵥ x) (gE_self hy')
      (by rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hm)
    rw [Matrix.sub_mulVec, show (β • (1 : Matrix (Fin n) (Fin n) (Qp p))) *ᵥ x = β • x by rw [Matrix.smul_mulVec, Matrix.one_mulVec], sub_dotProduct,
      dual_id hΦ, smul_dotProduct, smul_eq_mul] at h1
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← h1]

end
end GenEigenspaceDuality
end PhiModuleTheory.G
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace DualityRankBijection
noncomputable section
open GenEigenspaceWeightBound GenEigenspaceDuality
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def dotProductLeftLinear (x : Fin n → Qp p) : (Fin n → Qp p) →ₗ[Qp p] Qp p where
  toFun y := x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' c y := dotProduct_smul c x y

def dL (y : Fin n → Qp p) : (Fin n → Qp p) →ₗ[Qp p] Qp p where
  toFun x := x ⬝ᵥ y
  map_add' a b := add_dotProduct a b y
  map_smul' c x := smul_dotProduct c x y

theorem perp_sup {J : Type} (V : J → Submodule (Qp p) (Fin n → Qp p)) (htop : iSup V = ⊤)
    {x : Fin n → Qp p} (h : ∀ i, ∀ y ∈ V i, x ⬝ᵥ y = 0) : x = 0 := by
  have hle : ⊤ ≤ LinearMap.ker (dotProductLeftLinear x) := htop ▸ iSup_le fun i y hy => LinearMap.mem_ker.2 (h i y hy)
  funext k
  have := LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := Pi.single k 1)))
  simpa [dotProductLeftLinear] using this

theorem perp_sup' {J : Type} (V : J → Submodule (Qp p) (Fin n → Qp p)) (htop : iSup V = ⊤)
    {y : Fin n → Qp p} (h : ∀ i, ∀ x ∈ V i, x ⬝ᵥ y = 0) : y = 0 := by
  have hle : ⊤ ≤ LinearMap.ker (dL y) := htop ▸ iSup_le fun i x hx => LinearMap.mem_ker.2 (h i x hx)
  funext k
  have := LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := Pi.single k 1)))
  simpa [dL] using this

theorem bij_rank {A : Matrix (Fin n) (Fin n) (Qp p)} {S T : Submodule (Qp p) (Fin n → Qp p)}
    (h : Set.BijOn (fun x => A *ᵥ x) S T) : Module.finrank (Qp p) S = Module.finrank (Qp p) T := by
  set f := (Matrix.toLin' A).restrict (p := S) (q := T) fun x hx => by
    rw [Matrix.toLin'_apply]; exact h.mapsTo hx
  have hb : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (h.injOn a.2 b.2 (congrArg Subtype.val hab)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := h.surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact (LinearEquiv.ofBijective f hb).finrank_eq

theorem bij_of {A : Matrix (Fin n) (Fin n) (Qp p)} {S T : Submodule (Qp p) (Fin n → Qp p)}
    (hm : Set.MapsTo (fun x => A *ᵥ x) S T) (hi : Set.InjOn (fun x => A *ᵥ x) S)
    (hr : Module.finrank (Qp p) S = Module.finrank (Qp p) T) : Set.BijOn (fun x => A *ᵥ x) S T := by
  set f := (Matrix.toLin' A).restrict (p := S) (q := T) fun x hx => by
    rw [Matrix.toLin'_apply]; exact hm hx
  have hinj : Function.Injective f := fun a b hab => Subtype.ext (hi a.2 b.2 (congrArg Subtype.val hab))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hinj
  refine ⟨hm, hi, fun y hy => ?_⟩
  obtain ⟨x, e⟩ := hs ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val e⟩

end
end DualityRankBijection
end PhiModuleTheory.G
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace DualPurity
noncomputable section
open GenEigenspaceWeightBound GenEigenspaceDuality DualityRankBijection
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem wt_mul (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {e a b : ℤ} {s α β : Qp p}
    (hs : ‖ι s‖ ^ 2 = q ^ (2 * e)) (ha : ‖ι α‖ ^ 2 = q ^ a) (hb : ‖ι β‖ ^ 2 = q ^ b) (h : α * β = s) :
    a + b = 2 * e := by
  have inj : Function.Injective fun i : ℤ => q ^ i := zpow_right_injective₀ (by linarith) hq.ne'
  apply inj
  simp only
  rw [zpow_add₀ (by linarith : q ≠ 0), ← ha, ← hb, ← hs, ← h, map_mul, norm_mul, mul_pow]

theorem wt_div (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {e a : ℤ} {s α β : Qp p}
    (hs : ‖ι s‖ ^ 2 = q ^ (2 * e)) (ha : ‖ι α‖ ^ 2 = q ^ a) (h : α * β = s) : ‖ι β‖ ^ 2 = q ^ (2 * e - a) := by
  have hq0 : q ≠ 0 := by linarith
  have hα : ‖ι α‖ ^ 2 ≠ 0 := by rw [ha]; exact zpow_ne_zero _ hq0
  rw [zpow_sub₀ hq0, ← hs, ← ha, ← h, map_mul, norm_mul, mul_pow, mul_div_cancel_left₀ _ hα]

theorem dual_pure (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w e : ℤ} {Φ N : Matrix (Fin n) (Fin n) (Qp p)}
    {s : Qp p} (hΦ : IsUnit Φ.det) (hs : ‖ι s‖ ^ 2 = q ^ (2 * e)) (hP : PurePair ι q w Φ N)
    (hmap : ∀ i : ℕ, Set.MapsTo (fun x => (-Nᵀ) ^ i *ᵥ x) (weightSpace₃ ι (s • Φ⁻¹ᵀ) (q ^ (2 * e - w + i)))
      (weightSpace₃ ι (s • Φ⁻¹ᵀ) (q ^ (2 * e - w - i)))) :
    PurePair ι q (2 * e - w) (s • Φ⁻¹ᵀ) (-Nᵀ) := by
  set V : ℤ → Submodule (Qp p) (Fin n → Qp p) := fun i => weightSpace₃ ι Φ (q ^ (w + i)) with hV
  set V' : ℤ → Submodule (Qp p) (Fin n → Qp p) := fun j => weightSpace₃ ι (s • Φ⁻¹ᵀ) (q ^ (2 * e - w + j)) with hV'
  have htop : iSup V = ⊤ := hP.1
  have ortho : ∀ i j : ℤ, i + j ≠ 0 → ∀ x ∈ V' j, ∀ y ∈ V i, x ⬝ᵥ y = 0 := by
    intro i j hij x hx y hy
    have key : ∀ β, ‖ι β‖ ^ 2 = q ^ (2 * e - w + j) → ∀ x ∈ gE (s • Φ⁻¹ᵀ) β, ∀ y ∈ V i, x ⬝ᵥ y = 0 := by
      intro β hβ x hx
      have : V i ≤ LinearMap.ker (dotProductLeftLinear x) := iSup₂_le fun α (hα : ‖ι α‖ ^ 2 = q ^ (w + i)) y hy =>
        LinearMap.mem_ker.2 (orth hΦ (fun h => hij (by have := wt_mul ι hq hs hα hβ h; omega)) hx hy)
      exact fun y hy => LinearMap.mem_ker.1 (this hy)
    have h2 : V' j ≤ ⨅ y : V i, LinearMap.ker (dL y.1) := iSup₂_le fun β hβ x hx =>
      (Submodule.mem_iInf _).2 fun y => LinearMap.mem_ker.2 (key β hβ x hx y.1 y.2)
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (h2 hx) ⟨y, hy⟩)
  have htop' : iSup V' = ⊤ := by
    refine eq_top_iff.2 ((iSup_maxGenEigenspace_eq_top (Matrix.toLin' (s • Φ⁻¹ᵀ))).symm.le.trans
      (iSup_le fun β => ?_))
    by_cases hex : ∃ j : ℤ, ‖ι β‖ ^ 2 = q ^ (2 * e - w + j)
    · obtain ⟨j, hj⟩ := hex
      exact (gE_le_wt ι _ hj).trans (le_iSup V' j)
    · intro x hx
      have : x = 0 := perp_sup V htop fun i y hy => by
        have : V i ≤ LinearMap.ker (dotProductLeftLinear x) := iSup₂_le fun α (hα : ‖ι α‖ ^ 2 = q ^ (w + i)) y hy =>
          LinearMap.mem_ker.2 (orth hΦ (fun h => hex ⟨-i, by rw [wt_div ι hq hs hα h]; congr 1; ring⟩) hx hy)
        exact LinearMap.mem_ker.1 (this hy)
      rw [this]; exact zero_mem _
  have K1 : ∀ j, ∀ x ∈ V' j, (∀ y ∈ V (-j), x ⬝ᵥ y = 0) → x = 0 := fun j x hx h =>
    perp_sup V htop fun i y hy => by
      by_cases hi : i = -j
      · subst hi; exact h y hy
      · exact ortho i j (by omega) x hx y hy
  have K2 : ∀ j, ∀ y ∈ V (-j), (∀ x ∈ V' j, x ⬝ᵥ y = 0) → y = 0 := fun j y hy h =>
    perp_sup' V' htop' fun k x hx => by
      by_cases hk : k = j
      · subst hk; exact h x hx
      · exact ortho (-j) k (by omega) x hx y hy
  have rank : ∀ j, Module.finrank (Qp p) (V' j) = Module.finrank (Qp p) (V (-j)) := by
    intro j
    apply le_antisymm
    · let L : V' j →ₗ[Qp p] Module.Dual (Qp p) (V (-j)) := LinearMap.mk₂ (Qp p) (fun x y => x.1 ⬝ᵥ y.1)
        (fun a b c => add_dotProduct _ _ _) (fun c a b => smul_dotProduct _ _ _)
        (fun a b c => dotProduct_add _ _ _) (fun c a b => dotProduct_smul _ _ _)
      have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
        Subtype.ext (K1 j x.1 x.2 fun y hy => by simpa [L] using LinearMap.congr_fun hx ⟨y, hy⟩)
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Subspace.dual_finrank_eq)
    · let L : V (-j) →ₗ[Qp p] Module.Dual (Qp p) (V' j) := LinearMap.mk₂ (Qp p) (fun y x => x.1 ⬝ᵥ y.1)
        (fun a b c => dotProduct_add _ _ _) (fun c a b => dotProduct_smul _ _ _)
        (fun a b c => add_dotProduct _ _ _) (fun c a b => smul_dotProduct _ _ _)
      have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun y hy =>
        Subtype.ext (K2 j y.1 y.2 fun x hx => by simpa [L] using LinearMap.congr_fun hy ⟨x, hx⟩)
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Subspace.dual_finrank_eq)
  refine ⟨htop', fun i => ?_⟩
  have hPi := hP.2 i
  rw [show w - (i : ℤ) = w + -(i : ℤ) by ring] at hPi
  have hm := hmap i
  rw [show 2 * e - w - (i : ℤ) = 2 * e - w + -(i : ℤ) by ring] at hm ⊢
  refine bij_of hm (fun x1 hx1 x2 hx2 h12 => ?_) ?_
  · simp only at h12
    have h0 : (Nᵀ) ^ i *ᵥ (x1 - x2) = 0 := by
      have : (-Nᵀ) ^ i *ᵥ (x1 - x2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
      rw [← neg_one_smul (Qp p) (Nᵀ), smul_pow, Matrix.smul_mulVec] at this
      exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    have : x1 - x2 = 0 := K1 i _ (sub_mem hx1 hx2) fun y hy => by
      obtain ⟨z, -, rfl⟩ := hPi.surjOn hy
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_pow, h0, zero_dotProduct]
    exact sub_eq_zero.1 this
  · calc Module.finrank (Qp p) (V' i) = Module.finrank (Qp p) (V (-i)) := rank i
      _ = Module.finrank (Qp p) (V i) := (bij_rank hPi).symm
      _ = Module.finrank (Qp p) (V' (-i)) := by rw [rank (-i), neg_neg]

end
end DualPurity
end PhiModuleTheory.G
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace ProductPurity
noncomputable section
open GenEigenspaceWeightBound
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem max_mul {V : Type} [AddCommGroup V] [Module (Qp p) V] {f g : Module.End (Qp p) V} (h : Commute f g)
    (α β : Qp p) : f.maxGenEigenspace α ⊓ g.maxGenEigenspace β ≤ (f * g).maxGenEigenspace (α * β) := by
  intro m hm
  simp only [Submodule.mem_inf, mem_maxGenEigenspace] at hm ⊢
  obtain ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩ := hm
  refine ⟨l₁ + l₂, ?_⟩
  have hfb : Commute (f - α • 1) (g - β • 1) :=
    (h.sub_right (Algebra.commute_algebraMap_right β f)).sub_left (Algebra.commute_algebraMap_left α _)
  have hga : Commute (f - α • 1) g := h.sub_left (Algebra.commute_algebraMap_left α g)
  have hgb : Commute g (g - β • 1) := (Commute.refl g).sub_right (Algebra.commute_algebraMap_right β g)
  have hc : Commute ((f - α • 1) * g) (α • (g - β • 1)) := (hfb.mul_left hgb).smul_right α
  have e : f * g - (α * β) • 1 = (f - α • 1) * g + α • (g - β • 1) := by
    rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel
  rw [e, hc.add_pow', LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
  suffices (((f - α • 1) * g) ^ i * (α • (g - β • 1)) ^ j) m = 0 by
    rw [LinearMap.smul_apply, this, smul_zero]
  have hij : i + j = l₁ + l₂ := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  obtain hi | hj : l₁ ≤ i ∨ l₂ ≤ j := by omega
  · rw [(hc.pow_pow i j).eq, Module.End.mul_apply, hga.mul_pow, (hga.pow_pow i i).eq, Module.End.mul_apply,
      Module.End.pow_map_zero_of_le hi hl₁, map_zero, map_zero]
  · rw [Module.End.mul_apply, smul_pow, LinearMap.smul_apply, Module.End.pow_map_zero_of_le hj hl₂, smul_zero,
      map_zero]

theorem lin_comm {S T : Matrix (Fin n) (Fin n) (Qp p)} (h : S * T = T * S) :
    Commute (Matrix.toLin' S) (Matrix.toLin' T) := by
  show Matrix.toLin' S * Matrix.toLin' T = Matrix.toLin' T * Matrix.toLin' S
  calc Matrix.toLin' S * Matrix.toLin' T = Matrix.toLin' (S * T) := (Matrix.toLin'_mul S T).symm
    _ = Matrix.toLin' (T * S) := by rw [h]
    _ = _ := Matrix.toLin'_mul T S

theorem gE_mul {S T : Matrix (Fin n) (Fin n) (Qp p)} (h : S * T = T * S) (α β : Qp p) :
    gE S α ⊓ gE T β ≤ gE (S * T) (α * β) := by
  have := max_mul (lin_comm h) α β
  have e : Matrix.toLin' (S * T) = Matrix.toLin' S * Matrix.toLin' T := Matrix.toLin'_mul S T
  change _ ≤ maxGenEigenspace (Matrix.toLin' (S * T)) (α * β)
  rwa [e]

theorem gE_split {S T : Matrix (Fin n) (Fin n) (Qp p)} (h : S * T = T * S) (α : Qp p) :
    gE S α = ⨆ β, gE S α ⊓ gE T β := by
  have := Submodule.inf_iSup_genEigenspace (p := gE S α) (f := Matrix.toLin' T)
    (fun x hx => mapsTo_maxGenEigenspace_of_comm (lin_comm h) α hx) ⊤
  rw [← this]
  have h2 := iSup_maxGenEigenspace_eq_top (Matrix.toLin' T)
  rw [h2, inf_top_eq]

theorem pure_mul (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w w' : ℤ} {S T M : Matrix (Fin n) (Fin n) (Qp p)}
    (h : S * T = T * S) (hP : PurePair ι q w S M) (hT : ∀ β, gE T β ≠ ⊥ → ‖ι β‖ ^ 2 = q ^ w') :
    PurePair ι q (w + w') (S * T) M := by
  have hq0 : q ≠ 0 := by linarith
  have inj : Function.Injective fun i : ℤ => q ^ (w + w' + i) := fun a b e => by
    have := zpow_right_injective₀ (by linarith : 0 < q) hq.ne' e
    simpa using this
  have hA : ∀ i : ℤ, weightSpace₃ ι S (q ^ (w + i)) ≤ weightSpace₃ ι (S * T) (q ^ (w + w' + i)) := fun i =>
    iSup₂_le fun α (hα : ‖ι α‖ ^ 2 = q ^ (w + i)) => by
      change gE S α ≤ _
      rw [gE_split h α]
      refine iSup_le fun β => ?_
      by_cases hb : gE T β = ⊥
      · rw [hb, inf_bot_eq]; exact bot_le
      · refine (gE_mul h α β).trans (gE_le_wt ι _ ?_)
        rw [map_mul, norm_mul, mul_pow, hα, hT β hb, ← zpow_add₀ hq0]
        congr 1; ring
  have key : ∀ i : ℤ, weightSpace₃ ι S (q ^ (w + i)) = weightSpace₃ ι (S * T) (q ^ (w + w' + i)) :=
    wt_eq (fun i => q ^ (w + w' + i)) inj (fun i => weightSpace₃ ι S (q ^ (w + i))) hA hP.1
  refine ⟨(iSup_congr fun i => (key i).symm).trans hP.1, fun i => ?_⟩
  have h2 := hP.2 i
  rw [key i, show w - (i : ℤ) = w + -(i : ℤ) by ring, key (-i)] at h2
  rw [show w + w' - (i : ℤ) = w + w' + -(i : ℤ) by ring]
  exact h2

end
end ProductPurity
end PhiModuleTheory.G
end
section

open scoped Matrix Kronecker
open PadicHodge SemistableCompatibility Module.End

namespace PhiModuleTheory.G
namespace KroneckerOnePurity
noncomputable section
open GenEigenspaceWeightBound
variable {p : ℕ} [Fact p.Prime] {n m d : ℕ}

def kr1 (e : Fin n × Fin m ≃ Fin d) (A : Matrix (Fin n) (Fin n) (Qp p)) : Matrix (Fin d) (Fin d) (Qp p) :=
  Matrix.reindex e e (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) (Qp p)))

def col (e : Fin n × Fin m ≃ Fin d) (b : Fin m) : (Fin d → Qp p) →ₗ[Qp p] (Fin n → Qp p) :=
  LinearMap.funLeft (Qp p) (Qp p) fun a => e (a, b)

theorem col_apply (e : Fin n × Fin m ≃ Fin d) (b : Fin m) (v : Fin d → Qp p) (a : Fin n) :
    col e b v a = v (e (a, b)) := rfl

theorem col_ext (e : Fin n × Fin m ≃ Fin d) {v v' : Fin d → Qp p} (h : ∀ b, col e b v = col e b v') : v = v' := by
  funext k
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective k
  exact congrFun (h b) a

theorem col_mul (e : Fin n × Fin m ≃ Fin d) (A : Matrix (Fin n) (Fin n) (Qp p)) (b : Fin m) (v : Fin d → Qp p) :
    col e b (kr1 e A *ᵥ v) = A *ᵥ col e b v := by
  funext a
  simp only [col_apply, kr1, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp [Fintype.sum_prod_type, Matrix.one_apply]

theorem col_sub (e : Fin n × Fin m ≃ Fin d) (A : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) (b : Fin m)
    (v : Fin d → Qp p) : col e b ((kr1 e A - α • 1) *ᵥ v) = (A - α • 1) *ᵥ col e b v := by
  rw [Matrix.sub_mulVec, map_sub, col_mul, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem col_subPow (e : Fin n × Fin m ≃ Fin d) (A : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) (b : Fin m)
    (k : ℕ) (v : Fin d → Qp p) : col e b (((kr1 e A - α • 1) ^ k) *ᵥ v) = ((A - α • 1) ^ k) *ᵥ col e b v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ih, col_sub, Matrix.mulVec_mulVec, ← pow_succ]

theorem col_pow (e : Fin n × Fin m ≃ Fin d) (A : Matrix (Fin n) (Fin n) (Qp p)) (b : Fin m)
    (k : ℕ) (v : Fin d → Qp p) : col e b ((kr1 e A ^ k) *ᵥ v) = (A ^ k) *ᵥ col e b v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ih, col_mul, Matrix.mulVec_mulVec, ← pow_succ]

def Col (e : Fin n × Fin m ≃ Fin d) (W : Submodule (Qp p) (Fin n → Qp p)) : Submodule (Qp p) (Fin d → Qp p) :=
  ⨅ b, W.comap (col e b)

theorem mem_Col (e : Fin n × Fin m ≃ Fin d) (W : Submodule (Qp p) (Fin n → Qp p)) (v : Fin d → Qp p) :
    v ∈ Col e W ↔ ∀ b, col e b v ∈ W := by
  simp [Col, Submodule.mem_iInf]

theorem Col_mono (e : Fin n × Fin m ≃ Fin d) {A B : Submodule (Qp p) (Fin n → Qp p)} (h : A ≤ B) :
    Col e A ≤ Col e B := fun v hv => (mem_Col e B v).2 fun b => h ((mem_Col e A v).1 hv b)

theorem Col_disj (e : Fin n × Fin m ≃ Fin d) {A B : Submodule (Qp p) (Fin n → Qp p)} (h : Disjoint A B) :
    Disjoint (Col e A) (Col e B) := by
  rw [Submodule.disjoint_def] at h ⊢
  intro v hA hB
  exact col_ext e fun b => by
    rw [map_zero]; exact h _ ((mem_Col e A v).1 hA b) ((mem_Col e B v).1 hB b)

theorem Col_bot (e : Fin n × Fin m ≃ Fin d) : Col e (⊥ : Submodule (Qp p) (Fin n → Qp p)) = ⊥ :=
  eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (col_ext e fun b => by
    rw [map_zero]; exact (Submodule.mem_bot _).1 ((mem_Col e ⊥ v).1 hv b))

theorem gE_fin (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) (x : Fin n → Qp p) (hx : x ∈ gE Φ α) :
    ((Φ - α • 1) ^ n) *ᵥ x = 0 := by
  change x ∈ maxGenEigenspace _ _ at hx
  rw [maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun, mem_genEigenspace_nat] at hx
  have e : (Matrix.toLin' Φ - α • 1) ^ n = Matrix.toLin' ((Φ - α • 1) ^ n) := by
    rw [show Matrix.toLin' ((Φ - α • 1) ^ n) = Matrix.toLinAlgEquiv' ((Φ - α • 1) ^ n) from rfl, map_pow,
      map_sub, map_smul, map_one]
    rfl
  rwa [e, LinearMap.mem_ker, Matrix.toLin'_apply] at hx

theorem genEigenspace_kroneckerOne (e : Fin n × Fin m ≃ Fin d) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (α : Qp p) :
    gE (kr1 e Φ) α = Col e (gE Φ α) := by
  ext v
  rw [mem_Col]
  constructor
  · intro hv b
    obtain ⟨k, hk⟩ := (mem_gE _ α v).1 hv
    exact (mem_gE Φ α _).2 ⟨k, by rw [← col_subPow, hk, map_zero]⟩
  · intro hv
    refine (mem_gE _ α v).2 ⟨n, col_ext e fun b => ?_⟩
    rw [col_subPow, map_zero]
    exact gE_fin Φ α _ (hv b)

theorem genEigenspace_ne_bot_of_kroneckerOne (e : Fin n × Fin m ≃ Fin d) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p}
    (h : gE (kr1 e Φ) α ≠ ⊥) : gE Φ α ≠ ⊥ := fun h0 => h (by rw [genEigenspace_kroneckerOne, h0, Col_bot])

theorem col_bij (e : Fin n × Fin m ≃ Fin d) {N : Matrix (Fin n) (Fin n) (Qp p)} {i : ℕ}
    {A B : Submodule (Qp p) (Fin n → Qp p)} (hb : Set.BijOn (fun x => (N ^ i) *ᵥ x) A B) :
    Set.BijOn (fun x => (kr1 e N ^ i) *ᵥ x) (Col e A) (Col e B) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' h => ?_, fun u hu => ?_⟩
  · refine (mem_Col e B _).2 fun b => ?_
    rw [col_pow]; exact hb.mapsTo ((mem_Col e A v).1 hv b)
  · refine col_ext e fun b => hb.injOn ((mem_Col e A v).1 hv b) ((mem_Col e A v').1 hv' b) ?_
    simp only at h ⊢
    rw [← col_pow, ← col_pow, h]
  · have hu' := (mem_Col e B u).1 hu
    choose x hx hxe using fun b => hb.surjOn (hu' b)
    set v : Fin d → Qp p := fun k => x (e.symm k).2 (e.symm k).1
    have hv : ∀ b, col e b v = x b := fun b => by funext a; simp [col_apply, v]
    refine ⟨v, (mem_Col e A v).2 fun b => by rw [hv]; exact hx b, col_ext e fun b => ?_⟩
    simp only
    rw [col_pow, hv]
    exact hxe b

theorem purePair_kroneckerOne (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w : ℤ} (e : Fin n × Fin m ≃ Fin d)
    {Φ N : Matrix (Fin n) (Fin n) (Qp p)} (hP : PurePair ι q w Φ N) : PurePair ι q w (kr1 e Φ) (kr1 e N) := by
  have inj : Function.Injective fun i : ℤ => q ^ (w + i) := fun a b h => by
    have := zpow_right_injective₀ (by linarith : 0 < q) hq.ne' h
    simpa using this
  set V : ℤ → Submodule (Qp p) (Fin n → Qp p) := fun i => weightSpace₃ ι Φ (q ^ (w + i)) with hV
  set F : ℤ → Submodule (Qp p) (Fin d → Qp p) := fun i => weightSpace₃ ι (kr1 e Φ) (q ^ (w + i)) with hF
  have hle : ∀ i, F i ≤ Col e (V i) := fun i => iSup₂_le fun α (hα : ‖ι α‖ ^ 2 = q ^ (w + i)) => by
    change gE (kr1 e Φ) α ≤ _
    rw [genEigenspace_kroneckerOne]
    exact Col_mono e (gE_le_wt ι Φ hα)
  have htopF : iSup F = ⊤ := by
    refine eq_top_iff.2 ((iSup_maxGenEigenspace_eq_top (Matrix.toLin' (kr1 e Φ))).symm.le.trans
      (iSup_le fun α => ?_))
    by_cases hα : gE Φ α = ⊥
    · change gE (kr1 e Φ) α ≤ _
      rw [genEigenspace_kroneckerOne, hα, Col_bot]; exact bot_le
    · obtain ⟨i, hi⟩ := wt_of_ne (fun i => q ^ (w + i)) hP.1 hα
      exact (gE_le_wt ι _ hi).trans (le_iSup F i)
  have hI : iSupIndep V := (wt_indep ι Φ).comp inj
  have hind : iSupIndep fun i => Col e (V i) := by
    rw [iSupIndep_def]
    intro i
    refine (Col_disj e (hI i)).mono_right ?_
    exact iSup₂_le fun j hj => Col_mono e (le_iSup₂_of_le j hj le_rfl)
  have heq : ∀ i, F i = Col e (V i) := congrFun ((hind.le_iff_eq_of_iSup_eq_top htopF).1 hle)
  refine ⟨htopF, fun i => ?_⟩
  have hb := hP.2 i
  rw [show w - (i : ℤ) = w + -(i : ℤ) by ring] at hb ⊢
  change Set.BijOn _ (F i : Set (Fin d → Qp p)) (F (-i) : Set (Fin d → Qp p))
  rw [heq, heq]
  exact col_bij e hb

end
end KroneckerOnePurity
end PhiModuleTheory.G
end
section

open scoped Matrix Kronecker
open PadicHodge SemistableCompatibility

namespace PhiModuleTheory.G
namespace KroneckerDualRank
noncomputable section
open GenEigenspaceWeightBound
variable {p : ℕ} [Fact p.Prime]

theorem q_gt {f : ℕ} (hf : 0 < f) : 1 < (p : ℝ) ^ f :=
  one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hf.ne'

theorem kronecker_mul_kronecker_fin₂ {n n' : ℕ} (A C : Matrix (Fin n) (Fin n) (Qp p)) (B D : Matrix (Fin n') (Fin n') (Qp p)) :
    reindexedKronecker₂ A B * reindexedKronecker₂ C D = reindexedKronecker₂ (A * C) (B * D) := by
  simp [reindexedKronecker₂, Matrix.mul_kronecker_mul]

theorem kronecker_fin_zero_left {n n' : ℕ} (B : Matrix (Fin n') (Fin n') (Qp p)) :
    reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) (Qp p)) B = 0 := by
  ext; simp [reindexedKronecker₂]

theorem kronecker_fin_zero_right {n n' : ℕ} (A : Matrix (Fin n) (Fin n) (Qp p)) :
    reindexedKronecker₂ A (0 : Matrix (Fin n') (Fin n') (Qp p)) = 0 := by
  ext; simp [reindexedKronecker₂]

def swapFinProdEquiv (n n' : ℕ) : Fin n' × Fin n ≃ Fin (n * n') := (Equiv.prodComm _ _).trans finProdFinEquiv

theorem one_kronecker_eq_kroneckerOne_swap {n n' : ℕ} (A : Matrix (Fin n') (Fin n') (Qp p)) :
    reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) A = KroneckerOnePurity.kr1 (swapFinProdEquiv n n') A := by
  ext k l
  simp [reindexedKronecker₂, KroneckerOnePurity.kr1, swapFinProdEquiv, Matrix.one_apply, mul_comm]

theorem purePair_kronecker_left (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w w' : ℤ} {n n' : ℕ} {A N : Matrix (Fin n) (Fin n) (Qp p)}
    {B : Matrix (Fin n') (Fin n') (Qp p)} (hA : PurePair ι q w A N)
    (hB : ∀ β, B.charpoly.IsRoot β → ‖ι β‖ ^ 2 = q ^ w') : PurePair ι q (w + w') (reindexedKronecker₂ A B) (reindexedKronecker₂ N 1) := by
  have h1 : PurePair ι q w (reindexedKronecker₂ A (1 : Matrix (Fin n') (Fin n') (Qp p))) (reindexedKronecker₂ N (1 : Matrix (Fin n') (Fin n') (Qp p))) :=
    KroneckerOnePurity.purePair_kroneckerOne ι hq finProdFinEquiv hA
  have hc : reindexedKronecker₂ A 1 * reindexedKronecker₂ 1 B = reindexedKronecker₂ 1 B * reindexedKronecker₂ A 1 := by rw [kronecker_mul_kronecker_fin₂, kronecker_mul_kronecker_fin₂]; simp
  have := ProductPurity.pure_mul ι hq hc h1 fun β hβ =>
    hB β ((root_iff B β).2 (KroneckerOnePurity.genEigenspace_ne_bot_of_kroneckerOne (swapFinProdEquiv n n') (by rwa [← one_kronecker_eq_kroneckerOne_swap])))
  rwa [kronecker_mul_kronecker_fin₂, Matrix.mul_one, Matrix.one_mul] at this

theorem purePair_kronecker_right (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w w' : ℤ} {n n' : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    {B N' : Matrix (Fin n') (Fin n') (Qp p)} (hA : ∀ α, A.charpoly.IsRoot α → ‖ι α‖ ^ 2 = q ^ w)
    (hB : PurePair ι q w' B N') : PurePair ι q (w + w') (reindexedKronecker₂ A B) (reindexedKronecker₂ 1 N') := by
  have h1 : PurePair ι q w' (reindexedKronecker₂ 1 B) (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) (Qp p)) N') := by
    rw [one_kronecker_eq_kroneckerOne_swap, one_kronecker_eq_kroneckerOne_swap]; exact KroneckerOnePurity.purePair_kroneckerOne ι hq (swapFinProdEquiv n n') hB
  have hc : reindexedKronecker₂ 1 B * reindexedKronecker₂ A 1 = reindexedKronecker₂ A 1 * reindexedKronecker₂ 1 B := by rw [kronecker_mul_kronecker_fin₂, kronecker_mul_kronecker_fin₂]; simp
  have := ProductPurity.pure_mul ι hq hc h1 fun α hα =>
    hA α ((root_iff A α).2 (KroneckerOnePurity.genEigenspace_ne_bot_of_kroneckerOne (Φ := A) finProdFinEquiv hα))
  rwa [kronecker_mul_kronecker_fin₂, Matrix.mul_one, Matrix.one_mul, add_comm] at this

theorem zq (q : ℝ) (hq : q ≠ 0) (v : ℤ) (i : ℕ) : q ^ (v + i) / (q ^ 2) ^ i = q ^ (v - i) := by
  rw [← pow_mul, ← zpow_natCast q (2 * i), ← zpow_sub₀ hq]
  congr 1; push_cast; ring

theorem dual_at (ι : Qp p ≃+* ℂ) {f : ℕ} (hf : 0 < f) {w e d : ℤ} {n : ℕ} {Φ N : Matrix (Fin n) (Fin n) (Qp p)}
    (hΦ : IsUnit Φ.det) (hP : PurePair ι ((p : ℝ) ^ f) w Φ N)
    (hrel : (p : Qp p) ^ f • (((p : Qp p) ^ (-e * d) • Φ⁻¹ᵀ) * -Nᵀ) = -Nᵀ * ((p : Qp p) ^ (-e * d) • Φ⁻¹ᵀ))
    (hd : d = ((0 : ℕ) : ℤ) - f) :
    PurePair ι ((p : ℝ) ^ f) (2 * e - w) ((p : Qp p) ^ (-e * d) • Φ⁻¹ᵀ) (-Nᵀ) := by
  have hq := q_gt (p := p) hf
  have hq0 : (p : ℝ) ^ f ≠ 0 := (by linarith : (0 : ℝ) < (p : ℝ) ^ f).ne'
  have hι : ‖ι (p : Qp p)‖ = p := by rw [map_natCast, Complex.norm_natCast]
  have hs : ‖ι ((p : Qp p) ^ (-e * d))‖ ^ 2 = ((p : ℝ) ^ f) ^ (2 * e) := by
    rw [map_zpow₀, norm_zpow, hι, hd, ← zpow_natCast (_ ^ _) 2, ← zpow_mul, ← zpow_natCast (p : ℝ) f, ← zpow_mul]
    congr 1; push_cast; ring
  have hsf : ‖ι ((p : Qp p) ^ f)‖ ^ 2 = ((p : ℝ) ^ f) ^ 2 := by rw [map_pow, norm_pow, hι]
  refine DualPurity.dual_pure ι hq hΦ hs hP fun i => ?_
  have := GenEigenspaceWeightBound.wt_map_pow ι (pow_ne_zero f TwistedPeriodAction.p_ne) hrel (((p : ℝ) ^ f) ^ (2 * e - w + i)) i
  rwa [hsf, zq _ hq0 _ i] at this

theorem rank_dual {n : ℕ} (N : Matrix (Fin n) (Fin n) (Qp p)) (i : ℕ) : (N ^ i).rank = ((-Nᵀ) ^ i).rank := by
  rw [← neg_one_smul (Qp p) Nᵀ, smul_pow, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))), ← Matrix.transpose_pow,
    Matrix.rank_transpose]

end
end KroneckerDualRank

variable (p : ℕ) [Fact p.Prime]

theorem pure_tensor_weight_add (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w w' n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ, IsTensorOn H ρ ρ' τ →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePureZeroMonodromy ι w' H ρ' → IsWeilDelignePure ι (w + w') H τ) ∧
    (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePure ι w' H ρ' → IsWeilDelignePure ι (w + w') H τ) ∧
    (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι w' H ρ' → IsWeilDelignePureZeroMonodromy ι (w + w') H τ) := by
  open KroneckerDualRank GenEigenspaceWeightBound in
  intro ι w w' n n' H ρ ρ' τ hT
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, N, hr, hp⟩ ⟨r', hr', hp'⟩
    refine ⟨_, _, hW.tens n n' H ρ ρ' τ r N r' 0 hT hr hr', fun g hg f hf hd => ?_⟩
    rw [kronecker_fin_zero_right, add_zero]
    exact purePair_kronecker_left ι (q_gt hf) (hp g hg f hf hd) (hp' g hg f hf hd)
  · rintro ⟨r, hr, hp⟩ ⟨r', N', hr', hp'⟩
    refine ⟨_, _, hW.tens n n' H ρ ρ' τ r 0 r' N' hT hr hr', fun g hg f hf hd => ?_⟩
    rw [kronecker_fin_zero_left, zero_add]
    exact purePair_kronecker_right ι (q_gt hf) (hp g hg f hf hd) (hp' g hg f hf hd)
  · rintro ⟨r, hr, hp⟩ ⟨r', hr', hp'⟩
    have h := hW.tens n n' H ρ ρ' τ r 0 r' 0 hT hr hr'
    rw [kronecker_fin_zero_left, kronecker_fin_zero_right, add_zero] at h
    refine ⟨_, h, fun g hg f hf hd => ?_⟩
    have := purePair_kronecker_left ι (q_gt hf) ((purePair_zero_iff ι _ (q_gt hf) w).2 (hp g hg f hf hd)) (hp' g hg f hf hd)
    rw [kronecker_fin_zero_left] at this
    exact (purePair_zero_iff ι _ (q_gt hf) _).1 this

theorem pure_and_type_dual (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) :
    ∀ ι w n (H : Subgroup (Γ p)) (ρ τ : LRep p n) (e : ℤ),
    (∀ g ∈ H, (τ g).val = ((epsL g ^ (-e) : (Qp p)ˣ) : Qp p) • (ρ g)⁻¹.valᵀ) →
    (IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι (2 * e - w) H τ) ∧ (IsWeilDelignePureZeroMonodromy ι w H ρ → IsWeilDelignePureZeroMonodromy ι (2 * e - w) H τ) ∧
    ∀ J, TyL J H ρ → TyL J H τ := by
  open KroneckerDualRank GenEigenspaceWeightBound in
  intro ι w n H ρ τ e he
  set ρd : LRep p n := fun g => PadicHodge.W.inverseTransposeGL (ρ g)
  have hd : ∀ g ∈ H, (ρd g).val = (ρ g)⁻¹.valᵀ := fun _ _ => rfl
  have weilDeligneDiagonal : ∀ r N, IsWeilDeligneRepOf H ρ r N →
      IsWeilDeligneRepOf H τ (fun g => (p : Qp p) ^ (-e * WeilGroupDegree.weilDegree g) • (r g)⁻¹ᵀ) (-Nᵀ) :=
    fun r N h => wdTwist p n H ρd τ (-e) _ _ he (hW.dual n H ρ ρd r N hd h)
  have at_g : ∀ r N, IsWeilDeligneRepOf H ρ r N → ∀ g ∈ H, ∀ f : ℕ, 0 < f → Deg g 0 f →
      PurePair ι ((p : ℝ) ^ f) w (r g) N →
      PurePair ι ((p : ℝ) ^ f) (2 * e - w) ((p : Qp p) ^ (-e * WeilGroupDegree.weilDegree g) • (r g)⁻¹ᵀ) (-Nᵀ) := by
    intro r N hr g hg f hf hdg hP
    obtain ⟨-, hunit, -, -, -⟩ := hW.str n H ρ r N hr
    obtain ⟨-, -, -, hrel, -⟩ := hW.str n H τ _ _ (weilDeligneDiagonal r N hr)
    have hΦ : IsUnit (r g).det := (Matrix.isUnit_iff_isUnit_det _).1 (hunit g hg ⟨0, f, hdg⟩)
    have h2 := hrel g hg 0 f hdg
    rw [pow_zero, one_smul] at h2
    exact dual_at ι hf hΦ hP h2 (WeilGroupDegree.weilDegree_eq_sub hdg)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, N, hr, hp⟩
    exact ⟨_, _, weilDeligneDiagonal r N hr, fun g hg f hf hdg => at_g r N hr g hg f hf hdg (hp g hg f hf hdg)⟩
  · rintro ⟨r, hr, hp⟩
    have h0 := weilDeligneDiagonal r 0 hr
    rw [Matrix.transpose_zero, neg_zero] at h0
    refine ⟨_, h0, fun g hg f hf hdg => ?_⟩
    have := at_g r 0 hr g hg f hf hdg ((purePair_zero_iff ι _ (q_gt hf) w).2 (hp g hg f hf hdg))
    rw [Matrix.transpose_zero, neg_zero] at this
    exact (purePair_zero_iff ι _ (q_gt hf) _).1 this
  · rintro J ⟨r, hr⟩
    obtain ⟨hnil, -⟩ := hW.str n H ρ r _ hr
    obtain ⟨-, hY, -⟩ := hW.jordanForm (Qp p) n (J.map (Int.castRingHom (Qp p))) (-(J.map (Int.castRingHom (Qp p)))ᵀ) hnil
    obtain ⟨Y, hY⟩ := hY fun i => rank_dual _ i
    have h2 := hW.conj n H τ _ _ Y (weilDeligneDiagonal r _ hr)
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h2
    exact ⟨_, h2⟩

end PhiModuleTheory.G
end
section

namespace PhiModuleTheory.G
theorem purityLaws_of_weilDeligneLaws (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.PurityLaws p :=
  ⟨genL_of_pureL_of_isOpen p hN hW, pure_and_type_restrict p hN hW, pureL_of_pure0 p hN hW, pure_tensor_weight_add p hN hW, pure_and_type_dual p hN hW, pureL_and_tyL_of_rank_two p hN hW⟩
end PhiModuleTheory.G
end
