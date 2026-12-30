import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped Matrix Classical Topology
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.DeRhamTensorComponents
open PadicHodge PadicHodge.G
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def cS {E : PadicCoeffField p} (σ : Sg E) : E →+* ℂ_[p] := (thD p).comp ((fD p).comp σ.toRingHom)

theorem cS_apply {E : PadicCoeffField p} (σ : Sg E) (a : E) : cS σ a = ((σ a : Qp p) : ℂ_[p]) := thetaBdR_algClosureToBdRPlus _

theorem norm_cS {E : PadicCoeffField p} (σ : Sg E) (a : E) : ‖cS σ a‖ = ‖(a : Qp p)‖ := by
  obtain ⟨δ, h⟩ := ex_ext σ
  rw [cS_apply, PadicComplex.norm_extends, ← h, norm_gal]

theorem cont_σC (x : ℂ_[p]) : Tendsto (fun g : Γ p => σC g x) (𝓝 1) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq⟩ := (UniformSpace.Completion.denseRange_coe (α := Qp p)).exists_dist_lt x (half_pos hε)
  obtain ⟨U, hU, hs⟩ := open_stab q
  filter_upwards [hU.mem_nhds (one_mem U)] with g hg
  have e : σC g x - x = σC g (x - (q : ℂ_[p])) + ((q : ℂ_[p]) - x) := by
    rw [map_sub, σC_coe, hs g hg]; ring
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_σC, norm_sub_rev (q : ℂ_[p]) x]
  rw [dist_eq_norm] at hq
  linarith

section
variable {E : PadicCoeffField p} {ι : Type}

theorem continuous_at_one_of_tendsto_embedding [Finite ι] (H : Subgroup (Γ p)) (f : Γ p → ι → E) (σ : Sg E)
    (h : ∀ i, Tendsto (fun g => cS σ (f g i)) (𝓝[(H : Set (Γ p))] 1) (𝓝 0)) : TendsToZeroAtOneOn H f := by
  intro ε hε
  have h1 : ∀ᶠ g in 𝓝[(H : Set (Γ p))] 1, ∀ i, ‖cS σ (f g i)‖ < ε := by
    rw [eventually_all]
    intro i
    have := (Metric.tendsto_nhds.1 (h i)) ε hε
    simpa [dist_eq_norm] using this
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg hu i => ?_⟩
  rw [← norm_cS σ]
  exact (h3 hu hg i).le

theorem tendsto_cS_of_Ct (H : Subgroup (Γ p)) (f : Γ p → ι → E) (h : TendsToZeroAtOneOn H f) (σ : Sg E) (i : ι) :
    Tendsto (fun g => cS σ (f g i)) (𝓝[(H : Set (Γ p))] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU, hb⟩ := h (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU.mem_nhds (one_mem U)] with g hg hH
  rw [dist_eq_norm, sub_zero, norm_cS]
  have := hb g hH hg i
  linarith
end

theorem chi_cS {E : PadicCoeffField p} (σ : Sg E) (g : Γ p) : cS σ (cyclotomicCharacterCoeffField E g) = eC g := by
  have : (σ (cyclotomicCharacterCoeffField E g) : Qp p) = (epsL g : Qp p) := by
    rw [cyclotomicCharacterCoeffField, AlgHom.commutes, cyclotomicCharacter_val_eq_algebraMap]
    exact (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) (chi g)).symm
  rw [cS_apply, this]; rfl

theorem chi_tend {E : PadicCoeffField p} (σ : Sg E) (H : Set (Γ p)) :
    Tendsto (fun g => cS σ (cyclotomicCharacterCoeffField E g)) (𝓝[H] 1) (𝓝 1) := by
  have h1 : Continuous fun g : Γ p => eC g := by
    have := (PadicHodge.W.cont_eps (p := p) 1)
    simp only [zpow_one] at this
    exact (UniformSpace.Completion.continuous_coe (Qp p)).comp this
  have h2 := h1.tendsto (1 : Γ p)
  have e1 : eC (1 : Γ p) = 1 := by simp [eC, cyclotomicCharacter_map_one]
  rw [e1] at h2
  simp only [chi_cS]
  exact h2.mono_left nhdsWithin_le_nhds

theorem cyclotomicCharacterCoeffField_one (E : PadicCoeffField p) : cyclotomicCharacterCoeffField E (1 : Γ p) = 1 := by
  show algebraMap ℚ_[p] E ((chi (1 : Γ p) : ℤ_[p]) : ℚ_[p]) = 1
  rw [chi_one]; simp

theorem cyclotomicCharacterCoeffField_mul (E : PadicCoeffField p) (a b : Γ p) : cyclotomicCharacterCoeffField E (a * b) = cyclotomicCharacterCoeffField E a * cyclotomicCharacterCoeffField E b := by
  have := chi_mul a b
  simp only [chi] at this
  simp only [cyclotomicCharacterCoeffField, this, PadicInt.coe_mul, map_mul]

section
variable {E : PadicCoeffField p}

def cpn (σ : Sg E) : DDr E →+* BdRPlus p := Pi.evalRingHom (fun _ : Sg E => BdRPlus p) σ

theorem deRhamComponent_apply (σ : Sg E) (x : DDr E) : cpn σ x = x σ := rfl
theorem deRhamComponent_algebraMap (σ : Sg E) (a : E) : cpn σ (algebraMap E (DDr E) a) = fD p (σ a) := rfl
theorem deRhamComponent_galoisAction (σ : Sg E) (g : Γ p) (x : DDr E) : cpn σ (componentwiseGaloisAction E g x) = σDp g (cpn σ x) := rfl
theorem deRhamComponent_smul (σ : Sg E) (a : E) (x : DDr E) : cpn σ (a • x) = fD p (σ a) * cpn σ x := by
  rw [Algebra.smul_def, map_mul, deRhamComponent_algebraMap]
theorem deRhamComponent_ext {x y : DDr E} (h : ∀ σ, cpn σ x = cpn σ y) : x = y := funext h
theorem dvd_of_deRhamComponent_dvd {x y : DDr E} (h : ∀ σ, cpn σ x ∣ cpn σ y) : x ∣ y := by
  choose c hc using h
  exact ⟨c, deRhamComponent_ext fun σ => hc σ⟩
theorem sig_alg {g : Γ p} (hg : g ∈ conjugatesFixer E) (a : E) :
    componentwiseGaloisAction E g (algebraMap E (DDr E) a) = algebraMap E (DDr E) a :=
  deRhamComponent_ext fun σ => by rw [deRhamComponent_galoisAction, deRhamComponent_algebraMap, galois_algClosureToBdRPlus, hg σ a]
theorem sig_smul {g : Γ p} (hg : g ∈ conjugatesFixer E) (a : E) (x : DDr E) :
    componentwiseGaloisAction E g (a • x) = a • componentwiseGaloisAction E g x := by
  rw [Algebra.smul_def, map_mul, sig_alg hg, Algebra.smul_def]
theorem deRhamGaloisAction_mul_apply (g h : Γ p) (x : DDr E) : componentwiseGaloisAction E (g * h) x = componentwiseGaloisAction E g (componentwiseGaloisAction E h x) :=
  deRhamComponent_ext fun σ => by simp only [deRhamComponent_galoisAction, σDp_mul]
theorem mem_nonZeroDivisors_of_components_ne_zero {x : DDr E} (h : ∀ σ, cpn σ x ≠ 0) : x ∈ nonZeroDivisors (DDr E) := by
  refine mem_nonZeroDivisors_iff_left.2 fun y hy => deRhamComponent_ext fun σ => ?_
  have := congrArg (cpn σ) hy
  rw [map_mul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.1 this).resolve_left (h σ)
end

theorem isOpen_fixingSubgroup_embeddings (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : IsOpen (conjugatesFixer E : Set (Γ p)) := by
  obtain ⟨U, hU, h⟩ := PadicHodge.exists_open_subgroup_fix_embeddings (p := p) E
  exact Subgroup.isOpen_mono (H₁ := U) (fun g hg => h g hg) hU

theorem inv_bd (H : Subgroup (Γ p)) (x : BdRPlus p) (ho : IsOpen (H : Set (Γ p))) (h : ∀ g ∈ H, σDp g x = x) :
    ∃ a : Qp p, (∀ g ∈ H, g a = a) ∧ x = fD p a := by
  obtain ⟨a, ha⟩ := PadicHodge.W.D_inv ho (PadicHodge.W.dD p x) fun g hg => by rw [PadicHodge.W.sD_d, h g hg]
  have e : x = fD p a := PadicHodge.W.dD_injective ha
  refine ⟨a, fun g hg => (fD p).injective ?_, e⟩
  rw [← galois_algClosureToBdRPlus, ← e, h g hg]

theorem card_embeddings_eq_finrank {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] : Nat.card (Sg E) = Module.finrank ℚ_[p] E := by
  have := AlgHom.card ℚ_[p] E (Qp p)
  rw [Nat.card_eq_fintype_card]; exact this

end
end PhiModuleTheory.X.DeRhamTensorComponents
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge
namespace InvariantFlag
section
variable {F ι J : Type} [Field F] [Fintype ι] (σ : J → F →+* F)

theorem span_inv (V : Submodule F (ι → F)) (hV : ∀ j, ∀ v ∈ V, (fun i => σ j (v i)) ∈ V) :
    ∀ v ∈ V, v ∈ Submodule.span F {w | w ∈ V ∧ ∀ j i, σ j (w i) = w i} := by
  have key : ∀ N, ∀ v ∈ V, (Finset.univ.filter fun i => v i ≠ 0).card = N →
      v ∈ Submodule.span F {w | w ∈ V ∧ ∀ j i, σ j (w i) = w i} := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro v hv hN
    by_cases h0 : v = 0
    · rw [h0]; exact zero_mem _
    have ex : ∃ m, ∃ w ∈ V, w ≠ 0 ∧ (∀ i, v i = 0 → w i = 0) ∧
        (Finset.univ.filter fun i => w i ≠ 0).card = m := ⟨_, v, hv, h0, fun _ h => h, rfl⟩
    obtain ⟨w, w1, w2, w3, w4⟩ := Nat.find_spec ex
    obtain ⟨i, hi⟩ := Function.ne_iff.1 w2
    have hi : w i ≠ 0 := hi
    let u : ι → F := (w i)⁻¹ • w
    have u1 : u ∈ V := V.smul_mem _ w1
    have u2 : u i = 1 := inv_mul_cancel₀ hi
    have u3 : ∀ l, w l = 0 → u l = 0 := fun l h => by simp [u, h]
    have u4 : ∀ j l, σ j (u l) = u l := fun j => by
      by_contra hn
      have : (fun l => σ j (u l)) - u ≠ 0 := fun h => hn fun l => sub_eq_zero.1 (congrFun h l)
      refine Nat.find_min ex (m := (Finset.univ.filter fun l => ((fun l => σ j (u l)) - u) l ≠ 0).card) ?_
        ⟨_, V.sub_mem (hV j u u1) u1, this, fun l h => by simp [u3 l (w3 l h)], rfl⟩
      rw [← w4]
      refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact fun h => hl (by simp [u3 l h])
      · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
        simp [u2] at this
    have := ih _ ?_ (v - v i • u) (V.sub_mem hv (V.smul_mem _ u1)) rfl
    · simpa using add_mem this (Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨u1, u4⟩))
    · rw [← hN]
      refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact fun h => hl (by simp [h, u3 l (w3 l h)])
      · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => hi (w3 i h)⟩)
        simp [u2] at this
  exact fun v hv => key _ v hv rfl

theorem pick [DecidableEq ι] (S : ι → Set (ι → F)) (A : Matrix ι ι F) (h0 : A.det ≠ 0)
    (h : ∀ j, A j ∈ Submodule.span F (S j)) : ∃ B : Matrix ι ι F, B.det ≠ 0 ∧ ∀ j, B j ∈ S j := by
  have key : ∀ s : Finset ι, ∃ B : Matrix ι ι F, B.det ≠ 0 ∧ (∀ j ∈ s, B j ∈ S j) ∧
      ∀ j, B j ∈ Submodule.span F (S j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A, h0, by simp, h⟩
    | insert a s _ ih =>
      obtain ⟨B, b1, b2, b3⟩ := ih
      obtain ⟨x, x1, x2⟩ : ∃ x ∈ S a, (B.updateRow a x).det ≠ 0 := by
        by_contra hn
        push Not at hn
        have : ∀ x ∈ Submodule.span F (S a), (B.updateRow a x).det = 0 := fun x hx => by
          induction hx using Submodule.span_induction with
          | mem x hx => exact hn x hx
          | zero => exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp
          | add x y _ _ e1 e2 => rw [Matrix.det_updateRow_add, e1, e2, add_zero]
          | smul c x _ e1 => rw [Matrix.det_updateRow_smul, e1, mul_zero]
        exact b1 (by simpa using this _ (b3 a))
      refine ⟨_, x2, fun j hj => ?_, fun j => ?_⟩
      · by_cases e : j = a
        · subst e; simpa using x1
        · rw [Matrix.updateRow_ne e]; exact b2 j (by simpa [e] using hj)
      · by_cases e : j = a
        · subst e; simpa using Submodule.subset_span x1
        · rw [Matrix.updateRow_ne e]; exact b3 j
  obtain ⟨B, b1, b2, -⟩ := key Finset.univ
  exact ⟨B, b1, fun j => b2 j (Finset.mem_univ _)⟩

theorem flag [DecidableEq ι] (k : ι → ℤ) (γ : Matrix ι ι F) (h0 : γ.det ≠ 0) (c : J → Matrix ι ι F)
    (h1 : ∀ j, γ * c j = γ.map (σ j)) (h2 : ∀ j a b, k a < k b → c j a b = 0) :
    ∃ β q : Matrix ι ι F, β.det ≠ 0 ∧ (∀ j, β.map (σ j) = β) ∧ γ = β * q ∧ ∀ a b, k a < k b → q a b = 0 := by
  let V : ι → Submodule F (ι → F) := fun b =>
    (Submodule.pi {a | k a < k b} fun _ => (⊥ : Submodule F F)).map γ.mulVecLin
  have mV : ∀ b v, v ∈ V b ↔ ∃ x : ι → F, (∀ a, k a < k b → x a = 0) ∧ γ *ᵥ x = v := fun b v =>
    ⟨fun ⟨x, h, e⟩ => ⟨x, fun a ha => h a ha, e⟩, fun ⟨x, h, e⟩ => ⟨x, fun a ha => h a ha, e⟩⟩
  have st : ∀ b j, ∀ v ∈ V b, (fun i => σ j (v i)) ∈ V b := fun b j v hv => by
    obtain ⟨x, x1, rfl⟩ := (mV b v).1 hv
    refine (mV _ _).2 ⟨c j *ᵥ fun a => σ j (x a), fun a ha => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases e : k l < k b
      · simp [x1 l e]
      · simp [h2 j a l (by omega)]
    · rw [Matrix.mulVec_mulVec, h1]
      ext i
      exact (RingHom.map_mulVec (σ j) γ x i).symm
  obtain ⟨B, b1, b2⟩ := pick (fun b => {w | w ∈ V b ∧ ∀ j i, σ j (w i) = w i}) γᵀ (by simpa using h0)
    fun b => span_inv σ (V b) (st b) _ ((mV _ _).2 ⟨Pi.single b 1, fun a ha =>
      Pi.single_eq_of_ne (fun e => by subst e; exact lt_irrefl _ ha) _, by ext i; simp⟩)
  choose x x1 x2 using fun b => (mV b _).1 (b2 b).1
  let r : Matrix ι ι F := fun a b => x b a
  have e : γ * r = Bᵀ := by
    ext a b
    exact congrFun (x2 b) a
  have r0 : r.det ≠ 0 := fun h => b1 (by rw [← Matrix.det_transpose, ← e, Matrix.det_mul, h, mul_zero])
  have := r.invertibleOfIsUnitDet (Ne.isUnit r0)
  have tr : r.BlockTriangular fun a => -k a := fun a b h => x1 b a (by simpa using h)
  refine ⟨Bᵀ, r⁻¹, by simpa using b1, fun j => ?_, ?_, fun a b h => ?_⟩
  · ext a b; exact (b2 b).2 j a
  · rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit r0), Matrix.mul_one]
  · exact Matrix.blockTriangular_inv_of_blockTriangular tr (by simpa using h)
end
end InvariantFlag
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge
namespace DeRhamFieldInvariantMatrix
theorem abs {R T L ι J : Type} [CommRing R] [CommRing T] [Field L] [Fintype ι] [DecidableEq ι]
    (hT : IsField T) (d : R →+* T) (di : Function.Injective d) (f : L →+* R) (s : J → R →+* R)
    (σ : J → T →+* T) (h : ∀ j x, σ j (d x) = d (s j x)) (inv : ∀ x, (∀ j, σ j x = x) → ∃ a, x = d (f a))
    (k : ι → ℤ) (γ : Matrix ι ι R) (h0 : IsUnit γ.det) (c : J → Matrix ι ι R)
    (h1 : ∀ j, γ * c j = γ.map (s j)) (h2 : ∀ j a b, k a < k b → c j a b = 0) :
    ∃ ν ν' : Matrix ι ι R, ν * ν' = 1 ∧ (∀ j, ν.map (s j) = ν) ∧ ∀ a b, k a < k b → (ν * γ) a b = 0 := by
  let _ := hT.toField
  obtain ⟨β, q, b1, b2, b3, b4⟩ := InvariantFlag.flag σ k (γ.map d)
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (h0.map d).ne_zero) (fun j => (c j).map d)
    (fun j => by rw [← Matrix.map_mul, h1]; ext a b; exact (h j _).symm)
    (fun j a b e => by simp [h2 j a b e])
  choose A hA using fun z : ι × ι => inv (β z.1 z.2) fun j => congrFun (congrFun (b2 j) z.1) z.2
  let B : Matrix ι ι L := fun a b => A (a, b)
  have e : β = (B.map f).map d := by ext a b; exact hA (a, b)
  have B0 : IsUnit B.det := Ne.isUnit fun hz => b1 (by
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det, hz,
      map_zero, map_zero])
  have i1 : B⁻¹.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ B0, Matrix.map_one _ (map_zero f) (map_one f)]
  have fx : ∀ j, (B.map f).map (s j) = B.map f := fun j => Matrix.map_injective di (by
    change ((B.map f).map (s j)).map d = (B.map f).map d
    rw [← e, ← b2 j, e]; ext a b; exact (h j _).symm)
  refine ⟨B⁻¹.map f, B.map f, i1, fun j => ?_, fun a b hk => di ?_⟩
  · have := congrArg (fun M => M.map (s j)) i1
    simp only [Matrix.map_mul, fx, Matrix.map_one _ (map_zero (s j)) (map_one (s j))] at this
    exact Matrix.left_inv_eq_left_inv this i1
  · have : (B⁻¹.map f * γ).map d = q := by
      rw [Matrix.map_mul, b3, e, ← Matrix.mul_assoc, ← Matrix.map_mul, i1,
        Matrix.map_one _ (map_zero d) (map_one d), Matrix.one_mul]
    rw [map_zero]
    exact (congrFun (congrFun this a) b).trans (b4 a b hk)

theorem isField (p : ℕ) [Fact p.Prime] : IsField (BdR p) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (W.dD_injective (p := p) (by rw [map_zero, map_one, h]))⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} h0 := by
    obtain ⟨k, y, hy⟩ := W.D_rep x
    obtain ⟨m, v, rfl⟩ := G.D_fac (x := y) (fun e => h0 (by
      rw [e, map_zero] at hy; exact ((W.tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm))
    refine IsUnit.exists_right_inv (isUnit_of_mul_isUnit_right (x := (W.tU p).val ^ k) ?_)
    rw [← hy, map_mul, map_pow]
    exact (W.isUnit_dD_xB.pow m).mul (v.isUnit.map _)
end DeRhamFieldInvariantMatrix

theorem triAll (p : ℕ) [Fact p.Prime] : Tri p := by
  intro E n k H γ c ho h
  let ev : Sg E → DDr E →+* BdRPlus p := fun σ => Pi.evalRingHom (fun _ : Sg E => BdRPlus p) σ
  have ext : ∀ x y : DDr E, (∀ σ, ev σ x = ev σ y) → x = y := fun x y e => funext e
  have es : ∀ σ g x, ev σ (componentwiseGaloisAction E g x) = σDp g (ev σ x) := fun _ _ _ => rfl
  choose ν ν' a1 a2 a3 using fun σ : Sg E => DeRhamFieldInvariantMatrix.abs (J := H) (DeRhamFieldInvariantMatrix.isField p) (W.dD p) W.dD_injective (G.fD p)
    (fun g => σDp g.1) (fun g => (σD g.1).toRingHom) (fun g x => W.sD_d g.1 x)
    (fun x hx => W.D_inv ho x fun g hg => hx ⟨g, hg⟩) k (γ.val.map (ev σ))
    (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).map _)
    (fun g => (c g.1).map (ev σ))
    (fun g => by rw [← Matrix.map_mul, (h g.1 g.2).1]; rfl)
    (fun g a b e => by simp [(h g.1 g.2).2 a b e])
  let N : Matrix (Fin n) (Fin n) (DDr E) := fun a b => (fun σ => ν σ a b : Sg E → BdRPlus p)
  let N' : Matrix (Fin n) (Fin n) (DDr E) := fun a b => (fun σ => ν' σ a b : Sg E → BdRPlus p)
  have e : N * N' = 1 := by
    ext a b
    refine ext _ _ fun σ => ?_
    have : (N * N').map (ev σ) = (1 : Matrix _ _ (DDr E)).map (ev σ) := by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact a1 σ
    exact congrFun (congrFun this a) b
  refine ⟨⟨N, N', e, mul_eq_one_comm.1 e⟩, fun g hg => ?_, fun a b hk => ext _ _ fun σ => ?_⟩
  · ext a b
    exact ext _ _ fun σ => congrFun (congrFun (a2 σ ⟨g, hg⟩) a) b
  · have : (N * γ.val).map (ev σ) = ν σ * γ.val.map (ev σ) := Matrix.map_mul
    rw [map_zero]
    exact (congrFun (congrFun this a) b).trans (a3 σ a b hk)

end PhiModuleTheory.X
end
section

open scoped Matrix Classical TensorProduct

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.V
namespace InvariantMatrixNearIdentity
variable {p : ℕ} [Fact p.Prime]

theorem core {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p)))
    (r : Γ p → Matrix (Fin n) (Fin n) (OE E)) (r1 : r 1 = 1) (rm : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b)
    (ru : ∀ g ∈ H, Deg g 0 0 → r g = 1) (rp : ∀ g ∈ H, DvdEntries₂ (p : OE E) (r g - 1))
    (rc : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ H, g ∈ U → DvdEntries₂ ((p : OE E) ^ k) (r g - 1)) :
    ∃ W : GL (Fin n) (IntegersTensorAinf E), ∀ g ∈ H, (r g).map (algebraMap _ _) * W.val.map (coeffTensorMap (OE E) (σA g)) = W.val := by
  have cz : ∀ k, ∃ f, ∀ g ∈ H, g ∈ FiniteFieldFixingSubgroup p f → DvdEntries₂ ((p : OE E) ^ k) (r g - 1) := fun k => by
    let K : Subgroup (Γ p) :=
      { carrier := {g | g ∈ H ∧ DvdEntries₂ ((p : OE E) ^ k) (r g - 1)}
        one_mem' := ⟨one_mem _, fun i j => by simp [r1]⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun i j => by
          rw [rm a ha.1 b hb.1, show r a * r b - 1 = r a * (r b - 1) + (r a - 1) by noncomm_ring,
            Matrix.add_apply, Matrix.mul_apply]
          exact dvd_add (Finset.dvd_sum fun l _ => (hb.2 l j).mul_left _) (ha.2 i j)⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun i j => by
          have e : r a⁻¹ * r a = 1 := by rw [← rm _ (inv_mem ha.1) a ha.1, inv_mul_cancel, r1]
          rw [show r a⁻¹ - 1 = -(r a⁻¹ * (r a - 1)) by rw [mul_sub, e]; noncomm_ring,
            Matrix.neg_apply, Matrix.mul_apply]
          exact (Finset.dvd_sum fun l _ => (ha.2 l j).mul_left _).neg_right⟩ }
    obtain ⟨U, u1, u2⟩ := rc k
    have oK : IsOpen (K : Set (Γ p)) := Subgroup.isOpen_mono (H₁ := H ⊓ U)
      (fun g hg => ⟨hg.1, u2 g hg.1 hg.2⟩) (ho.inter u1)
    obtain ⟨f, hf⟩ := exists_Zf_inter_subset_of_isOpen ho oK fun g hg d => ⟨hg, fun i j => by simp [ru g hg d]⟩
    exact ⟨f, fun g a b => (hf g a b).2⟩
  have dv : ∀ k g, DvdEntries₂ ((p : OE E) ^ k) (r g - 1) →
      DvdEntries₂ (algebraMap (OE E) (IntegersTensorAinf E) p ^ k) ((r g).map (algebraMap _ (IntegersTensorAinf E)) - 1) := fun k g a i j => by
    have := map_dvd (algebraMap _ (IntegersTensorAinf E)) (a i j)
    rw [map_pow, Matrix.sub_apply, map_sub] at this
    rw [Matrix.sub_apply, ← Matrix.map_one _ (map_zero (algebraMap (OE E) (IntegersTensorAinf E))) (map_one _)]
    exact this
  have := O.isAdicComplete_TO_span_of_dvd_p (E := E) (a := p) dvd_rfl (by simpa [npQ] using norm_p_lt (p := p))
  have := fun m => Fintype.ofFinite (H ⧸ (FiniteFieldFixingSubgroup p m).subgroupOf H)
  have act : Act (fun g : H => (coeffTensorMap (OE E) (σA g.1)).toRingHom) fun g => (r g).map (algebraMap _ (IntegersTensorAinf E)) :=
    { mul := fun a b x => (O.coeffTensorMap_comm (f := σA a.1) (g := σA b.1) (f' := σA (a.1 * b.1)) (g' := AlgHom.id _ _)
        (fun y => (σA_mul _ _ y).symm) x).symm ▸ by simp [coeffTensorMap]
      hom := fun a b => by
        rw [← Matrix.map_mul]
        rw [← rm a a.2 b b.2]; rfl
      fix := fun a b => Matrix.ext fun i j => (coeffTensorMap (OE E) (σA a.1)).commutes _ }
  obtain ⟨W, hW⟩ := V.approx act (algebraMap (OE E) (IntegersTensorAinf E) p)
    (fun g => (coeffTensorMap (OE E) (σA g.1)).commutes _) (fun m => (FiniteFieldFixingSubgroup p m).subgroupOf _)
    (fun _ _ e _ hg => Zf_antitone e hg)
    (fun m => by
      obtain ⟨x, x1, x2⟩ := ex_tr H m
      refine ⟨O.iT E x, fun z hz => congrArg (O.iT E) (x1 z hz), ?_⟩
      rw [← map_one (O.iT E), ← x2, map_sum]; rfl)
    (fun k => (cz k).imp fun _ a z hz => dv k _ (a _ z.2 hz))
    fun g => pow_one (algebraMap (OE E) (IntegersTensorAinf E) p) ▸ dv 1 _ (by simpa using rp g g.2)
  exact ⟨W, fun g hg => hW ⟨g, hg⟩⟩
end InvariantMatrixNearIdentity

theorem unrB (p : ℕ) [Fact p.Prime] : UnramifiedRepOverBmax p := by
  intro E _ f hf ι _ _ H W h hu
  have np : (0 : ℝ) < ‖(p : ℂ_[p])‖ := norm_p_padicComplex_pos
  obtain ⟨U, u1, u2⟩ := h.ct _ np
  let e := (Fintype.equivFin ι).symm
  let r : Γ p → Matrix ι ι (OE E) := fun g i j =>
    if c : ‖(W g i j : Qp p)‖ ≤ 1 then ⟨W g i j, (W g i j).2, c⟩ else 0
  let v : OE E →+* E := (OE E).val.toRingHom.codRestrict E fun a => a.2.1
  have vi : Function.Injective v := fun a b c => Subtype.ext (congrArg (fun x : E => x.1) c)
  have rv : ∀ g ∈ H ⊓ U, (r g).map v = W g := fun g hg => by
    ext i j : 1
    have c : ‖(W g i j : Qp p)‖ ≤ 1 := by
      have a := (u2 g hg.1 hg.2 (i, j)).trans norm_p_lt.le
      have b : W g i j = (W g - 1) i j + (1 : Matrix ι ι E) i j := by simp
      rw [b, IntermediateField.coe_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a ?_)
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact congrArg v (dif_pos c)
  have mi := Matrix.map_injective (m := ι) (n := ι) vi
  have m1 : (1 : Matrix ι ι (OE E)).map v = 1 := Matrix.map_one _ (map_zero v) (map_one v)
  have dv : ∀ k, ∀ g ∈ H ⊓ U, (∀ x : ι × ι, ‖((W g - 1) x.1 x.2 : Qp p)‖ ≤ ‖(p : ℂ_[p])‖ ^ k) →
      DvdEntries₂ ((p : OE E) ^ k) ((r g).submatrix e e - 1) := fun k g hg a i j => by
    refine (p_pow_dvd_integers_iff_norm_le E k _).2 ((le_of_eq (congrArg norm ?_)).trans (a (e i, e j)))
    rw [← rv g hg, ← m1, ← Matrix.map_sub _ (map_sub v), ← Matrix.submatrix_one_equiv e]
    rfl
  obtain ⟨X, hX⟩ := InvariantMatrixNearIdentity.core (H ⊓ U) (h.op.inter u1) (fun g => (r g).submatrix e e)
    (by rw [show r 1 = 1 from mi (by simp only [rv 1 (one_mem _), m1, h.one]), Matrix.submatrix_one_equiv])
    (fun a ha b hb => by
      rw [Matrix.submatrix_mul_equiv, show r (a * b) = r a * r b from mi (by
        simp only [Matrix.map_mul, rv _ ha, rv _ hb, rv _ (mul_mem ha hb), h.mul a ha.1 b hb.1])])
    (fun g hg d => by
      rw [show r g = 1 from mi (by simp only [rv g hg, m1, hu g hg.1 d]), Matrix.submatrix_one_equiv])
    (fun g hg => by simpa using dv 1 g hg (by simpa using u2 g hg.1 hg.2))
    (fun k => (h.ct _ (pow_pos np k)).imp fun U' a => ⟨a.1, fun g hg hg' => dv k g hg (a.2 g hg.1 hg')⟩)
  let F : IntegersTensorAinf E →+* BmaxPlusWithCoefficients p (OE E) := (rB p _).comp (algebraMap _ _)
  have hF : ∀ g x, F (coeffTensorMap (OE E) (σA g) x) = (mσ _ g).B (F x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a b =>
      simp only [F, RingHom.comp_apply]
      rw [Mor.morphism_map_toBmax, Mor.R_tmul]; rfl
  have ij : (X.val.map F).submatrix e.symm e.symm * (X⁻¹.val.map F).submatrix e.symm e.symm = 1 := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero F) (map_one F),
      Matrix.submatrix_one_equiv]
  refine ⟨H ⊓ U, inf_le_left, h.op.inter u1, ⟨_, _, ij, mul_eq_one_comm.1 ij⟩, fun g hg => ?_⟩
  have := congrArg (fun M => (M.map F).submatrix e.symm e.symm) (hX g hg)
  simp only [Matrix.map_mul] at this
  rw [← Matrix.submatrix_mul_equiv (e₂ := e.symm)] at this
  refine Eq.trans (congrArg₂ (· * ·) (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => (hF g _).symm)) this
  rw [← rv g hg]
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact hf _

end PhiModuleTheory.X
end
section

open scoped Matrix Classical Topology
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.EmbeddingCharacters
open PadicHodge PadicHodge.G PhiModuleTheory.X.DeRhamTensorComponents
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}

theorem nonempty_embeddings (E : PadicCoeffField p) : Nonempty (Sg E) := ⟨E.val⟩

theorem finite_coeffField_embeddings (h : R.Ok) : Finite (Sg E) := by
  have := h.fd
  infer_instance

theorem card_embeddings_eq_e (h : R.Ok) : Nat.card (Sg E) = R.e := by
  have := h.fd
  rw [card_embeddings_eq_finrank, h.rank]

theorem sum_one (h : R.Ok) : (∑ᶠ _ : Sg E, (1 : ℕ)) = R.e := by
  have := finite_coeffField_embeddings h
  have := Fintype.ofFinite (Sg E)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, card_embeddings_eq_e h]

theorem assoc_ne {x : BdRPlus p} {k : ℕ} (h : Associated x (xiBdRPlus p ^ k)) : x ≠ 0 := by
  intro e
  rw [e] at h
  exact pow_ne_zero k xB_ne_zero (associated_zero_iff_eq_zero _ |>.1 h.symm)

theorem fs_ne {ks τ} (hF : R.Fsq ks τ) (σ : Sg E) : cpn σ (R.ι τ) ≠ 0 := assoc_ne (hF.div σ)

theorem sc_inj {x : DDr E} {σ : Sg E} (hx : cpn σ x ≠ 0) {a b : E} (h : a • x = b • x) : a = b := by
  have := congrArg (cpn σ) h
  rw [deRhamComponent_smul, deRhamComponent_smul] at this
  have e := mul_right_cancel₀ hx this
  exact Subtype.ext (by simpa using σ.injective ((fD p).injective e))

theorem map_mem_nonZeroDivisors_and_mem_nonZeroDivisors (h : R.Ok) {ks τ} (hF : R.Fsq ks τ) :
    R.ι τ ∈ nonZeroDivisors (DDr E) ∧ τ ∈ nonZeroDivisors B := by
  have h1 := mem_nonZeroDivisors_of_components_ne_zero (fun σ => fs_ne hF σ)
  refine ⟨h1, mem_nonZeroDivisors_iff_left.2 fun x hx => h.inj ?_⟩
  have := congrArg R.ι hx
  rw [map_mul, map_zero] at this
  rw [map_zero]
  exact mem_nonZeroDivisors_iff_left.1 h1 _ this

theorem component_t_ne_zero (h : R.Ok) (σ : Sg E) : cpn σ (R.ι R.t) ≠ 0 := by
  refine assoc_ne (k := 1) ?_
  rw [pow_one]; exact h.t_ι σ

theorem t_mem_nonZeroDivisors (h : R.Ok) : R.t ∈ nonZeroDivisors B := by
  refine mem_nonZeroDivisors_iff_left.2 fun x hx => h.inj ?_
  have := congrArg R.ι hx
  rw [map_mul, map_zero] at this
  rw [map_zero]
  exact mem_nonZeroDivisors_iff_left.1 (mem_nonZeroDivisors_of_components_ne_zero fun σ => component_t_ne_zero h σ) _ this

theorem fst (h : R.Ok) : R.Fsq (fun _ => 1) R.t := by
  have e := sum_one h
  have := finite_coeffField_embeddings h
  have hpos : 0 < ∑ᶠ _ : Sg E, (1 : ℕ) := by rw [e]; exact h.e_pos
  obtain ⟨τ, hτ⟩ := h.fs (fun _ => 1) hpos
  have d1 : R.ι τ ∣ R.ι R.t := dvd_of_deRhamComponent_dvd fun σ =>
    (((hτ.div σ).trans (by rw [pow_one]; exact (h.t_ι σ).symm)).dvd)
  have te : R.Eig (∑ᶠ _ : Sg E, (1 : ℕ)) R.t := by rw [e]; exact h.t_φ
  obtain ⟨a, ha⟩ := hτ.ker _ te d1
  have hne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    obtain ⟨σ⟩ := nonempty_embeddings E
    exact component_t_ne_zero h σ (by rw [ha]; simp)
  have hτ' : τ = a⁻¹ • R.t := by rw [ha, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have d2 : R.ι R.t ∣ R.ι τ := by
    rw [hτ', map_smul, Algebra.smul_def, mul_comm]
    exact dvd_mul_right _ _
  refine ⟨te, fun σ => by rw [pow_one]; exact h.t_ι σ, fun b => ?_, fun x hx hd => ?_⟩
  · obtain ⟨x, h1, h2⟩ := hτ.surj b
    exact ⟨x, h1, d2.trans h2⟩
  · obtain ⟨c, hc⟩ := hτ.ker x hx (d1.trans hd)
    exact ⟨c * a⁻¹, by rw [hc, hτ', smul_smul]⟩

theorem sig_dvd {x : BdRPlus p} {k : ℕ} (h : Associated x (xiBdRPlus p ^ k)) (g : Γ p) : x ∣ σDp g x := by
  obtain ⟨u, hu⟩ := h.symm
  refine h.dvd.trans ?_
  rw [← hu, map_mul, map_pow]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (σDp_xi g) k) _

theorem sc_ex (h : R.Ok) {ks τ} (hF : R.Fsq ks τ) {g : Γ p} (hg : g ∈ conjugatesFixer E) : ∃ a : E, R.s g τ = a • τ := by
  refine hF.ker _ ?_ ?_
  · show R.φ (R.s g τ) = _
    rw [h.φ_s, show R.φ τ = _ from hF.eig, map_smul]
  · rw [h.ι_s g hg]
    exact dvd_of_deRhamComponent_dvd fun σ => by rw [deRhamComponent_galoisAction]; exact sig_dvd (hF.div σ) g

theorem galois_deRhamComponent_eq_mul_of_eigenvector (h : R.Ok) {τ : B} {g : Γ p} (hg : g ∈ conjugatesFixer E) {d : E} (hd : R.s g τ = d • τ) (σ : Sg E) :
    σDp g (cpn σ (R.ι τ)) = fD p (σ d) * cpn σ (R.ι τ) := by
  rw [← deRhamComponent_galoisAction, ← h.ι_s g hg, hd, map_smul, deRhamComponent_smul]

theorem key (h : R.Ok) {ks τ} (hF : R.Fsq ks τ) (σ : Sg E) : ∃ c : ℂ_[p], c ≠ 0 ∧ ∀ g ∈ conjugatesFixer E, ∀ d : E,
    R.s g τ = d • τ → cS σ d * c = σC g c * cS σ (cyclotomicCharacterCoeffField E g) ^ ks σ := by
  have a1 : Associated (cpn σ (R.ι τ)) (cpn σ (R.ι R.t) ^ ks σ) :=
    (hF.div σ).trans ((h.t_ι σ).pow_pow).symm
  obtain ⟨u, hu⟩ := a1.symm
  refine ⟨thD p u, (G.D_unit _).1 u.isUnit, fun g hg d hd => ?_⟩
  have e1 := galois_deRhamComponent_eq_mul_of_eigenvector h hg hd σ
  have e2 := galois_deRhamComponent_eq_mul_of_eigenvector h hg (h.t_s g) σ
  rw [← hu, map_mul, map_pow, e2, mul_pow] at e1
  have e3 : fD p (σ (cyclotomicCharacterCoeffField E g)) ^ ks σ * σDp g u = fD p (σ d) * u :=
    mul_left_cancel₀ (pow_ne_zero (ks σ) (component_t_ne_zero h σ)) (by linear_combination e1)
  have e4 := congrArg (thD p) e3
  rw [map_mul, map_mul, map_pow, thetaBdR_galois] at e4
  change cS σ (cyclotomicCharacterCoeffField E g) ^ ks σ * _ = cS σ d * _ at e4
  rw [← e4, mul_comm]

theorem del (h : R.Ok) {ks τ} (hF : R.Fsq ks τ) : ∃ δ, IsDel R (conjugatesFixer E) τ δ := by
  choose! δ hδ using fun g (hg : g ∈ conjugatesFixer E) => sc_ex h hF hg
  obtain ⟨σ⟩ := nonempty_embeddings E
  have uniq : ∀ {a b : E}, a • τ = b • τ → a = b := fun {a b} e =>
    sc_inj (fs_ne hF σ) (by rw [← map_smul, ← map_smul, e])
  refine ⟨δ, ⟨hδ, ?_, ?_, ?_⟩⟩
  · exact uniq (by rw [← hδ 1 (one_mem _), h.s_one, one_smul])
  · intro a ha b hb
    exact uniq (by rw [← hδ _ (mul_mem ha hb), h.s_mul, hδ b hb, map_smul, hδ a ha, smul_smul, mul_comm])
  · obtain ⟨c, hc, hk⟩ := key h hF σ
    refine continuous_at_one_of_tendsto_embedding _ _ σ fun _ => ?_
    have t1 : Tendsto (fun g : Γ p => σC g c * cS σ (cyclotomicCharacterCoeffField E g) ^ ks σ / c - 1)
        (𝓝[(conjugatesFixer E : Set (Γ p))] 1) (𝓝 0) := by
      have := ((((cont_σC c).mono_left nhdsWithin_le_nhds).mul
        ((chi_tend σ (conjugatesFixer E : Set (Γ p))).pow (ks σ))).div_const c).sub_const 1
      simpa [hc] using this
    refine Tendsto.congr' ?_ t1
    filter_upwards [self_mem_nhdsWithin] with g hg
    rw [map_sub, map_one, ← hk g hg _ (hδ g hg), mul_div_cancel_right₀ _ hc]

theorem chi (h : R.Ok) : IsDel R ⊤ R.t (cyclotomicCharacterCoeffField E) := by
  obtain ⟨σ⟩ := nonempty_embeddings E
  refine ⟨fun g _ => h.t_s g, cyclotomicCharacterCoeffField_one E, fun a _ b _ => cyclotomicCharacterCoeffField_mul E a b, continuous_at_one_of_tendsto_embedding _ _ σ fun _ => ?_⟩
  have := (chi_tend σ ((⊤ : Subgroup (Γ p)) : Set (Γ p))).sub_const 1
  rw [sub_self] at this
  refine Tendsto.congr' ?_ this
  exact Eventually.of_forall fun g => by simp only [map_sub, map_one]

end
end PhiModuleTheory.X.EmbeddingCharacters
end
section

open scoped Matrix Classical Topology
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.MatrixMapConvergence
open PadicHodge PadicHodge.G PhiModuleTheory.X.DeRhamTensorComponents PhiModuleTheory.X.EmbeddingCharacters
noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section abstr
variable {T : Type} [CommRing T]

theorem map_mulVec_eq (f : T →+* T) (M : Matrix ι ι T) (v : ι → T) :
    (fun i => f ((M *ᵥ v) i)) = M.map f *ᵥ (fun i => f (v i)) :=
  funext fun i => by simp [Matrix.mulVec, dotProduct, map_sum]

theorem map_mul_map_inv_eq_one (f : T →+* T) (u : GL ι T) : u.val.map f * (u⁻¹).val.map f = 1 := by
  simp

theorem map_inv_mul_map_eq_one (f : T →+* T) (u : GL ι T) : (u⁻¹).val.map f * u.val.map f = 1 := by
  simp

theorem sv (f : T →+* T) (Wm : Matrix ι ι T) (u : GL ι T) (x y : ι → T) (hW : Wm * u.val.map f = u.val)
    (hx : Wm *ᵥ (fun i => f (x i)) = y) : (fun i => f (((u⁻¹).val *ᵥ x) i)) = (u⁻¹).val *ᵥ y := by
  have b : (u⁻¹).val * Wm = (u⁻¹).val.map f := by
    calc (u⁻¹).val * Wm = (u⁻¹).val * Wm * (u.val.map f * (u⁻¹).val.map f) := by rw [map_mul_map_inv_eq_one, mul_one]
      _ = (u⁻¹).val * (Wm * u.val.map f) * (u⁻¹).val.map f := by simp only [mul_assoc]
      _ = (u⁻¹).val.map f := by rw [hW, u.inv_mul, one_mul]
  rw [map_mulVec_eq, ← b, ← Matrix.mulVec_mulVec, hx]
end abstr

theorem eq_zero_of_eigen_of_cyclotomic_pow_smul (h : R.Ok) (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (u : GL ι B) (x : ι → B) (k j : ℕ)
    (ho : IsOpen (H : Set (Γ p)))
    (hW : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) (hk : 0 < k)
    (hx : ∀ i, R.Eig (k + j * R.e) (x i)) (hi : ∀ g ∈ H, R.ac W g x = cyclotomicCharacterCoeffField E g ^ j • x) : x = 0 := by
  set v : ι → B := (u⁻¹).val *ᵥ x with hv
  have h1 : ∀ i, ∀ g ∈ H, R.s g (v i) = cyclotomicCharacterCoeffField E g ^ j • v i := fun i g hg => by
    have := congrFun (sv (R.s g).toRingHom _ u x _ (hW g hg) (hi g hg)) i
    refine this.trans ?_
    rw [Matrix.mulVec_smul]; rfl
  choose y hy1 hy2 using fun i => h.π_inv H j (v i) ho (h1 i)
  have hxv : x = u.val *ᵥ v := by
    rw [hv, Matrix.mulVec_mulVec, u.mul_inv, Matrix.one_mulVec]
  have hvy : v = R.t ^ j • y := funext fun i => by simpa using hy1 i
  set w : ι → B := u.val *ᵥ y with hw
  have hxw : ∀ i, x i = R.t ^ j * w i := fun i => by
    rw [hxv, hvy, Matrix.mulVec_smul]; rfl
  have hϖ : R.ϖ ≠ 0 := by
    intro e
    have h2 := h.pw
    rw [e, zero_pow h.e_pos.ne'] at h2
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2.symm
  have hwE : ∀ i, R.Eig k (w i) := fun i => by
    have a1 : R.φ (x i) = R.ϖ ^ (k + j * R.e) • x i := hx i
    have a2 : R.φ R.t = R.ϖ ^ R.e • R.t := h.t_φ
    rw [hxw i, map_mul, map_pow, a2, smul_pow] at a1
    have hc : R.ϖ ^ (j * R.e) ≠ 0 := pow_ne_zero _ hϖ
    have e1 : (R.ϖ ^ R.e) ^ j = R.ϖ ^ (j * R.e) := by rw [← pow_mul, mul_comm]
    have e2 : R.ϖ ^ (k + j * R.e) = R.ϖ ^ (j * R.e) * R.ϖ ^ k := by rw [pow_add, mul_comm]
    rw [e1, e2, smul_mul_assoc, mul_smul] at a1
    have a3 := congrArg ((R.ϖ ^ (j * R.e))⁻¹ • ·) a1
    simp only [inv_smul_smul₀ hc] at a3
    rw [← mul_smul_comm] at a3
    have a4 := mem_nonZeroDivisors_iff_left.1 (pow_mem (t_mem_nonZeroDivisors h) j) (R.φ (w i) - R.ϖ ^ k • w i)
      (by rw [mul_sub, a3, sub_self])
    exact sub_eq_zero.1 a4
  have h0 : u.val.map (R.π).toRingHom *ᵥ y = 0 := by
    have e1 := map_mulVec_eq (R.π).toRingHom u.val y
    have e2 : (fun i => (R.π).toRingHom (y i)) = y := funext fun i => hy2 i
    rw [e2] at e1
    rw [← e1]
    exact funext fun i => h.π_eig k (w i) hk (hwE i)
  have hy0 : y = 0 := by
    have : (u⁻¹).val.map (R.π).toRingHom *ᵥ (u.val.map (R.π).toRingHom *ᵥ y) = 0 := by
      rw [h0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, map_inv_mul_map_eq_one, Matrix.one_mulVec] at this
  rw [hxv, hvy, hy0]
  simp

theorem alg_vec (M : Matrix ι ι E) (v : ι → E) (X : DDr E) :
    M.map (algebraMap E (DDr E)) *ᵥ (fun j => v j • X) = fun i => (M *ᵥ v) i • X :=
  funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def, map_sum, map_mul,
      Finset.sum_mul, mul_assoc]

theorem sig_mat {g : Γ p} (hg : g ∈ conjugatesFixer E) (M : Matrix ι ι E) :
    (M.map (algebraMap E (DDr E))).map (componentwiseGaloisAction E g) = M.map (algebraMap E (DDr E)) := by
  ext i j
  simp [sig_alg hg]

theorem deRhamTensorAction_mul {W : Γ p → Matrix ι ι E} {a b : Γ p} (hW : W (a * b) = W a * W b) (ha : a ∈ conjugatesFixer E)
    (x : ι → DDr E) : deRhamTensorAction W (a * b) x = deRhamTensorAction W a (deRhamTensorAction W b x) := by
  have e := map_mulVec_eq (componentwiseGaloisAction E a) ((W b).map (algebraMap E (DDr E))) fun i => componentwiseGaloisAction E b (x i)
  rw [sig_mat ha] at e
  unfold deRhamTensorAction
  rw [e, Matrix.mulVec_mulVec, hW, Matrix.map_mul]
  simp only [deRhamGaloisAction_mul_apply]

theorem deRhamTensorAction_sub (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → DDr E) :
    deRhamTensorAction W g x - deRhamTensorAction W g y = deRhamTensorAction W g (x - y) := by
  unfold deRhamTensorAction
  rw [← Matrix.mulVec_sub]
  congr 1
  exact funext fun i => by simp

theorem deRhamComponent_deRhamTensorAction (σ : Sg E) (W : Γ p → Matrix ι ι E) (g : Γ p) (x : ι → DDr E) (i : ι) :
    cpn σ (deRhamTensorAction W g x i) = ∑ j, fD p (σ (W g i j)) * σDp g (cpn σ (x j)) := by
  simp only [deRhamTensorAction, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, deRhamComponent_algebraMap, deRhamComponent_galoisAction]

theorem y_form (h : R.Ok) (W : Γ p → Matrix ι ι E) (σ : Sg E) {τ : B} (hX : cpn σ (R.ι τ) ≠ 0) {g : Γ p}
    (hg : g ∈ conjugatesFixer E) {d : E} (hd : R.s g τ = d • τ) (c : ι → DDr E) (i : ι) (y : E)
    (hm : y • R.ι τ = deRhamTensorAction W g (fun j => R.ι τ * c j) i - R.ι τ * c i) :
    cS σ y = cS σ d * ∑ j, cS σ (W g i j) * σC g (thD p (cpn σ (c j))) - thD p (cpn σ (c i)) := by
  have e := congrArg (cpn σ) hm
  rw [deRhamComponent_smul, map_sub, deRhamComponent_deRhamTensorAction] at e
  simp only [map_mul, galois_deRhamComponent_eq_mul_of_eigenvector h hg hd σ] at e
  have e1 : fD p (σ y) = fD p (σ d) * ∑ j, fD p (σ (W g i j)) * σDp g (cpn σ (c j)) - cpn σ (c i) := by
    refine mul_right_cancel₀ hX ?_
    rw [e, sub_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have e2 := congrArg (thD p) e1
  simp only [map_sub, map_mul, map_sum, thetaBdR_galois] at e2
  exact e2

theorem y_tend (σ : Sg E) (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (hW : IsContinuousRepOn H W) (δ : Γ p → E)
    (hd : TendsToZeroAtOneOn H fun g (_ : Unit) => δ g - 1) (cc : ι → ℂ_[p]) (i : ι) :
    Tendsto (fun g => cS σ (δ g) * ∑ j, cS σ (W g i j) * σC g (cc j) - cc i)
      (𝓝[(H : Set (Γ p))] 1) (𝓝 0) := by
  have t1 : Tendsto (fun g => cS σ (δ g)) (𝓝[(H : Set (Γ p))] 1) (𝓝 1) := by
    have := (tendsto_cS_of_Ct H _ hd σ ()).add_const 1
    rw [zero_add] at this
    refine Tendsto.congr' ?_ this
    exact Eventually.of_forall fun g => by simp only [map_sub, map_one, sub_add_cancel]
  have t2 : ∀ j, Tendsto (fun g => cS σ (W g i j)) (𝓝[(H : Set (Γ p))] 1)
      (𝓝 (cS σ ((1 : Matrix ι ι E) i j))) := fun j => by
    have := (tendsto_cS_of_Ct H _ hW.ct σ (i, j)).add_const (cS σ ((1 : Matrix ι ι E) i j))
    rw [zero_add] at this
    refine Tendsto.congr' ?_ this
    exact Eventually.of_forall fun g => by simp only [Matrix.sub_apply, map_sub, sub_add_cancel]
  have t3 : ∀ j, Tendsto (fun g : Γ p => σC g (cc j)) (𝓝[(H : Set (Γ p))] 1) (𝓝 (cc j)) := fun j =>
    (cont_σC _).mono_left nhdsWithin_le_nhds
  have t4 := (t1.mul (tendsto_finsetSum Finset.univ fun j _ => (t2 j).mul (t3 j))).sub_const (cc i)
  have e : (1 : ℂ_[p]) * ∑ j, cS σ ((1 : Matrix ι ι E) i j) * cc j - cc i = 0 := by
    simp [Matrix.one_apply, apply_ite (cS σ)]
  rwa [e] at t4

theorem conn (h : R.Ok) (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) (τ : B) (δ : Γ p → E)
    (z : Γ p → ι → B) (b : ι → DDr E) (hle : H ≤ conjugatesFixer E) (hW : IsContinuousRepOn H W) (hF : R.Fsq ks τ)
    (hd : IsDel R H τ δ) (hz : ∀ g ∈ H, ∀ i, R.Eig (∑ᶠ σ, ks σ) (z g i)) (hb : ∀ i, R.ι τ ∣ b i)
    (hc : ∀ g ∈ H, ∀ i, R.ι (z g i) = deRhamTensorAction W g b i - b i) :
    ∃ y, InY R H W τ δ y ∧ ∀ g ∈ H, ∀ i, z g i = y g i • τ := by
  obtain ⟨σ⟩ := nonempty_embeddings E
  have hX := fs_ne hF σ
  have sX : ∀ g ∈ H, componentwiseGaloisAction E g (R.ι τ) = δ g • R.ι τ := fun g hg => by
    rw [← h.ι_s g (hle hg), hd.eq g hg, map_smul]
  choose c hcc using hb
  have hbe : b = fun j => R.ι τ * c j := funext hcc
  have d1 : ∀ g ∈ H, ∀ i, R.ι τ ∣ R.ι (z g i) := fun g hg i => by
    rw [hc g hg i]
    refine dvd_sub ?_ ⟨c i, hcc i⟩
    simp only [deRhamTensorAction, Matrix.mulVec, dotProduct]
    refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    rw [hcc j, map_mul, sX g hg, Algebra.smul_def]
    exact ⟨algebraMap E _ (δ g) * componentwiseGaloisAction E g (c j), by ring⟩
  choose! y0 hy0 using fun g (hg : g ∈ H) i => hF.ker _ (hz g hg i) (d1 g hg i)
  let y : Γ p → ι → E := fun g => if g ∈ H then y0 g else 0
  have hy : ∀ g ∈ H, ∀ i, z g i = y g i • τ := fun g hg i => by
    simp only [y, if_pos hg]; exact hy0 g hg i
  have m : ∀ g ∈ H, ∀ i, y g i • R.ι τ = deRhamTensorAction W g b i - b i := fun g hg i => by
    rw [← hc g hg i, hy g hg i, map_smul]
  refine ⟨y, ⟨⟨fun g hg => if_neg hg, fun a ha a' ha' => funext fun i => ?_, continuous_at_one_of_tendsto_embedding _ _ σ fun i => ?_⟩,
    b, m⟩, hy⟩
  · refine sc_inj hX ?_
    have c1 : deRhamTensorAction W a' b - b = fun j => y a' j • R.ι τ := funext fun j => (m a' ha' j).symm
    have c2 : deRhamTensorAction W (a * a') b - deRhamTensorAction W a b = fun i => (twistAux₂ δ W a *ᵥ y a') i • R.ι τ := by
      rw [deRhamTensorAction_mul (hW.mul a ha a' ha') (hle ha), deRhamTensorAction_sub, c1]
      have e : (fun j => componentwiseGaloisAction E a (y a' j • R.ι τ)) = fun j => (δ a • y a') j • R.ι τ := funext fun j => by
        rw [sig_smul (hle ha), sX a ha, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      unfold deRhamTensorAction
      rw [e, alg_vec, twistAux₂, Matrix.smul_mulVec, Matrix.mulVec_smul]
    have c3 := congrFun c2 i
    simp only [Pi.sub_apply] at c3
    rw [m _ (mul_mem ha ha') i, Pi.add_apply, add_smul, m a ha i, ← c3]
    abel
  · refine Tendsto.congr' ?_ (y_tend σ H W hW δ hd.ct (fun j => thD p (cpn σ (c j))) i)
    filter_upwards [self_mem_nhdsWithin] with g hg
    have hm := m g hg i
    rw [hbe] at hm
    exact (y_form h W σ hX (hle hg) (hd.eq g hg) c i (y g i) hm).symm

end
end PhiModuleTheory.X.MatrixMapConvergence

namespace PhiModuleTheory.X
open PhiModuleTheory.X.DeRhamTensorComponents PhiModuleTheory.X.EmbeddingCharacters PhiModuleTheory.X.MatrixMapConvergence

theorem basAll (p : ℕ) [Fact p.Prime] : Bas p := fun E B _ _ R h =>
  { card := card_embeddings_eq_e h
    fin := finite_coeffField_embeddings h
    op := by have := h.fd; exact isOpen_fixingSubgroup_embeddings E
    chi := EmbeddingCharacters.chi h
    fst := EmbeddingCharacters.fst h
    nzd := fun _ _ hF => map_mem_nonZeroDivisors_and_mem_nonZeroDivisors h hF
    del := fun _ _ hF => EmbeddingCharacters.del h hF
    invD := fun H x ho hx => inv_bd H x ho hx
    inv0 := fun _ _ _ H W u x k j ho hW hk hx hi => MatrixMapConvergence.eq_zero_of_eigen_of_cyclotomic_pow_smul h H W u x k j ho hW hk hx hi
    conn := fun _ _ _ H W ks τ δ z b hle hW hF hd hz hb hc =>
      MatrixMapConvergence.conn h H W ks τ δ z b hle hW hF hd hz hb hc }

end PhiModuleTheory.X
end
