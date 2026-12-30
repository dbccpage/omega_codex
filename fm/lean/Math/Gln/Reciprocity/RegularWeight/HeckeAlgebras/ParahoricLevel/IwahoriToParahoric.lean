import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace SemistableCompatibility.ParahoricLifting
open ChangeOfWeight
def blockParahoric {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} (β : SymplecticTransfer.Blocks m) : Subgroup (GL (Fin m) K) := Subgroup.closure
  {g | g ∈ integralGL₂ L m ∧ ∀ a b, β.blk b < β.blk a → (g : Matrix (Fin m) (Fin m) K) a b * ((L.ϖ⁻¹ : Kˣ) : K) ∈ L.O}
namespace T
def ParahoricTorusGeneration : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (β : SymplecticTransfer.Blocks m) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) →
  IsUnit ((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), L.q ^ k : ℕ) : A) →
  ∃ N : ℕ, ∀ x : M,
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2 ∧ β.blk p.1 = β.blk p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2).prod ^ N) x ∈
    Submodule.span A {y | ∃ a ∈ Submonoid.closure {u | ∃ j ≤ m, u = iwahoriOperatorU₂ L R j ∨ u = Ring.inverse (iwahoriOperatorU₂ L R j)},
      ∃ x' : M, y = a (R.rho (fun g => open Classical in if g ∈ blockParahoric L β then 1 else 0) x')}
def IwahoriToParahoric : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A)
  (𝒦₀ : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (j : ℕ) (z : 𝔇.Tr p →+* Ql p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ blockParahoric (L v) (β v)) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → (∀ g i, ∀ x ∈ V.F i, ac g x ∈ V.F i) →
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), ω g = Pi.mulSingle v (uniformizerCocharacter (L v) m m) → ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac g x = c • x) →
  Nonempty (𝒦₀.K j V ≃ₗ[𝔇.Tr p] LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j)) →
  (∀ f : 𝔇.Tr p, (∀ x : 𝒦₀.K j V, f • x = 0) → z f = 0) →
  let u : Pl → ℕ → Ql p := fun v k => z (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k))
  let θ : Pl → ℕ → Ql p := fun v k => ((L v).q : Ql p) ^ k * u v (k + 1) / u v k
  (∀ v, ∀ k ≤ m, u v k ≠ 0) → (∀ v (a b : Fin m), a ≠ b → (β v).blk a = (β v).blk b → θ v a ≠ ((L v).q : Ql p) * θ v b) →
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' →
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) = 0
end T
end SemistableCompatibility.ParahoricLifting
end
end
section

noncomputable section
namespace SemistableCompatibility
namespace ParahoricBlockIdempotents
open EichlerShimuraIwahori EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.IwahoriKernelFiniteness EichlerShimuraIwahori.KernelConvolutionRepresentatives EichlerShimuraIwahori.ResidueClassRepresentatives EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset EichlerShimuraIwahori.IntegralParahoricChain EichlerShimuraIwahori.ParahoricCosetSets EichlerShimuraIwahori.ParahoricRowPartition
  EichlerShimuraIwahori.NestedThetaCommutatorIdentity EichlerShimuraIwahori.ParahoricIndicatorRecursion SemistableCompatibility.ParahoricLifting

variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} (β : SymplecticTransfer.Blocks m)

def bLow (L : DiscretelyValuedFieldData K) (g : Matrix (Fin m) (Fin m) K) : Prop := ∀ a b, β.blk b < β.blk a → PiD L (g a b)

theorem bLow_mul {g h : Matrix (Fin m) (Fin m) K} (hg : hasIntegralEntries₂ L m g) (hh : hasIntegralEntries₂ L m h)
    (lg : bLow β L g) (lh : bLow β L h) : bLow β L (g * h) := fun a b hab => by
  rw [Matrix.mul_apply]
  refine uniformizer_dvd_sum _ _ fun c _ => ?_
  by_cases hc : β.blk c < β.blk a
  · exact uniformizer_dvd_mul_right (hh c b) (lg a c hc)
  · exact uniformizer_dvd_mul_left (hg a c) (lh c b (lt_of_lt_of_le hab (not_lt.mp hc)))

theorem bLow_inv {g : GL (Fin m) K} (hg : g ∈ integralGL₂ L m) (lg : bLow β L (g : Matrix (Fin m) (Fin m) K)) :
    bLow β L ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  classical
  let I : Ideal L.O := Ideal.span {⟨L.ϖ, L.ϖ_mem⟩}
  have hI : ∀ x : L.O, Ideal.Quotient.mk I x = 0 ↔ PiD L (x : K) := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      exact uniformizer_dvd_mul_left a.2 uniformizer_dvd_self
    · intro h
      exact ⟨⟨_, h⟩, Subtype.ext (by simp)⟩
  let G : Matrix (Fin m) (Fin m) L.O := fun a b => ⟨_, hg.1 a b⟩
  let G' : Matrix (Fin m) (Fin m) L.O := fun a b => ⟨_, hg.2 a b⟩
  have hGG : G * G' = 1 := by
    apply Matrix.map_injective (f := L.O.subtype) Subtype.val_injective
    show (G * G').map L.O.subtype = (1 : Matrix (Fin m) (Fin m) L.O).map L.O.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    show (g : Matrix (Fin m) (Fin m) K) * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : G.map (Ideal.Quotient.mk I) * G'.map (Ideal.Quotient.mk I) = 1 := by
    rw [← Matrix.map_mul, hGG, Matrix.map_one _ (map_zero _) (map_one _)]
  let _ := invertibleOfRightInverse _ _ h2
  have hb : Matrix.BlockTriangular (G.map (Ideal.Quotient.mk I)) β.blk := fun a b hab => (hI _).2 (lg a b hab)
  have hb' := Matrix.blockTriangular_inv_of_blockTriangular hb
  rw [Matrix.inv_eq_right_inv h2] at hb'
  intro a b hab
  exact (hI (G' a b)).1 (hb' hab)

theorem mem_par {g : GL (Fin m) K} (hg : g ∈ blockParahoric L β) :
    g ∈ integralGL₂ L m ∧ bLow β L (g : Matrix (Fin m) (Fin m) K) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one =>
    refine ⟨one_mem _, fun a b hab => ?_⟩
    have : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    rw [Units.val_one, Matrix.one_apply_ne this]; exact uniformizer_dvd_zero
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [Units.val_mul]; exact bLow_mul β hx.1.1 hy.1.1 hx.2 hy.2⟩
  | inv x _ hx => exact ⟨inv_mem hx.1, bLow_inv β hx.1 hx.2⟩

theorem iwahori_par {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) : g ∈ blockParahoric L β :=
  Subgroup.subset_closure ⟨hg.1, fun a b hab => hg.2.1 a b (β.mono.reflect_lt hab)⟩

def blockIndexNat (k : ℕ) : ℕ := if h : k < m then (β.blk ⟨k, h⟩ : ℕ) else β.r

def stN (k : ℕ) : ℕ := Nat.find (⟨k, rfl⟩ : ∃ b, blockIndexNat β b = blockIndexNat β k)

theorem blockIndexNat_val (a : Fin m) : blockIndexNat β a = β.blk a := by unfold blockIndexNat; rw [dif_pos a.2]

theorem stN_le (k : ℕ) : stN β k ≤ k := Nat.find_min' _ rfl

theorem blk_lt {a b : Fin m} (h : (b : ℕ) < stN β a) : β.blk b < β.blk a := by
  have h1 : blockIndexNat β b ≠ blockIndexNat β a := Nat.find_min (⟨a, rfl⟩ : ∃ c, blockIndexNat β c = blockIndexNat β a) h
  rw [blockIndexNat_val, blockIndexNat_val] at h1
  have h2 : b ≤ a := by have := stN_le β a; rw [Fin.le_def]; omega
  exact lt_of_le_of_ne (β.mono h2) fun e => h1 (by rw [e])

theorem blk_eq {a b : Fin m} (h : stN β a ≤ (b : ℕ)) (h' : (b : ℕ) ≤ a) : β.blk b = β.blk a := by
  have hs : stN β a < m := lt_of_le_of_lt (stN_le β a) a.2
  have h1 : blockIndexNat β (stN β a) = blockIndexNat β a := Nat.find_spec (⟨a, rfl⟩ : ∃ c, blockIndexNat β c = blockIndexNat β a)
  have h3 := blockIndexNat_val β ⟨stN β a, hs⟩
  rw [blockIndexNat_val] at h1
  have h4 : β.blk ⟨stN β a, hs⟩ = β.blk a := Fin.ext (h3.symm.trans h1)
  exact le_antisymm (β.mono h') (h4 ▸ β.mono (show (⟨stN β a, hs⟩ : Fin m) ≤ b from h))

theorem simpleReflection_mem_blockParahoric {j k : ℕ} (hk : k < m) (h1 : stN β k ≤ j) (h2 : j < k) : simpleReflectionGL (K := K) m j ∈ blockParahoric L β := by
  have hj : j + 1 < m := by omega
  refine Subgroup.subset_closure ⟨⟨s_int hj, by rw [s_inv hj]; exact s_int hj⟩, fun a b hab => ?_⟩
  have e := permMatrixGL_mul_apply (K := K) (sig hj) 1 a b
  rw [mul_one, ← simpleReflectionGL_eq hj] at e
  rw [e]
  have e1 : β.blk (iF hj) = β.blk ⟨k, hk⟩ := blk_eq β (a := ⟨k, hk⟩) h1 (by simp [iF]; omega)
  have e2 : β.blk (succIndex hj) = β.blk ⟨k, hk⟩ := blk_eq β (a := ⟨k, hk⟩) (by simp [succIndex]; omega) (by simp [succIndex]; omega)
  have hs : β.blk ((sig hj)⁻¹ a) = β.blk a := by
    unfold sig
    rw [Equiv.swap_inv, Equiv.swap_apply_def]
    split_ifs with h h'
    · rw [h, e1, e2]
    · rw [h', e1, e2]
    · rfl
  have hne : (sig hj)⁻¹ a ≠ b := fun h => by rw [← hs, h] at hab; exact lt_irrefl _ hab
  rw [Matrix.one_apply_ne hne]
  exact uniformizer_dvd_zero

theorem rS_parahoric_of_lt {j k : ℕ} (hk : k < m) (h1 : stN β k ≤ j) (h2 : j < k) (c : L.rep) :
    rS (L := L) (m := m) (i := j) c ∈ blockParahoric L β :=
  mul_mem (iwahori_par β (simpleRootUnipotent_mem j (L.rep_sub _ c.2))) (simpleReflection_mem_blockParahoric β hk h1 h2)

variable (L) (A : Type) [CommRing A]

open Classical in
def parahoricIndicator : GL (Fin m) K → A := fun g => if g ∈ blockParahoric L β then 1 else 0

variable {L A}

theorem parahoricIndicator_mul {a b : GL (Fin m) K} (ha : a ∈ blockParahoric L β) (hb : b ∈ blockParahoric L β) (x : GL (Fin m) K) :
    parahoricIndicator L β A (a * x * b) = parahoricIndicator L β A x := by
  have e : a * x * b ∈ blockParahoric L β ↔ x ∈ blockParahoric L β := by
    rw [Subgroup.mul_mem_cancel_right _ hb, Subgroup.mul_mem_cancel_left _ ha]
  by_cases hx : x ∈ blockParahoric L β
  · exact (if_pos (e.2 hx)).trans (if_pos hx).symm
  · exact (if_neg fun h => hx (e.1 h)).trans (if_neg hx).symm

theorem goodK_mul_indQ {f : GL (Fin m) K → A} (hf : GoodK (iwahoriSubgroup L m) f) : GoodK (iwahoriSubgroup L m) (f * parahoricIndicator L β A) := by
  refine ⟨fun a ha b hb x => ?_, ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, hf.1 a ha b hb, parahoricIndicator_mul β (iwahori_par β ha) (iwahori_par β hb)]
  · obtain ⟨S, hS⟩ := hf.2
    exact ⟨S, fun x hx => hS x (left_ne_zero_of_mul hx)⟩

theorem conv_simpleReflection_mul_indQ {j k : ℕ} (hk : k < m) (h1 : stN β k ≤ j) (h2 : j < k) {f : GL (Fin m) K → A}
    (hf : GoodK (iwahoriSubgroup L m) f) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m j)) (f * parahoricIndicator L β A) =
      cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m j)) f * parahoricIndicator L β A := by
  funext x
  rw [Pi.mul_apply, convolution_indK_eq_sum_representatives (rsS (by omega : j + 1 < m)) _ (leftInvariant_of_good_kernel hf) x,
    convolution_indK_eq_sum_representatives (rsS (by omega : j + 1 < m)) _ (leftInvariant_of_good_kernel (goodK_mul_indQ β hf)) x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := parahoricIndicator_mul β (A := A) (inv_mem (rS_parahoric_of_lt β hk h1 h2 c)) (one_mem _) x
  rw [mul_one] at this
  rw [Pi.mul_apply, this]

theorem indX_mul_indQ_eq_zero_of_lt {j k : ℕ} (hk : k < m) (hj : j < stN β k) : parahoricCellIndicator L A k j * parahoricIndicator L β A = 0 := by
  funext g
  rw [Pi.mul_apply]
  by_cases hg : g ∈ blockParahoric L β
  · have hjm : j < m := by have := stN_le β k; omega
    rw [show parahoricCellIndicator L A k j g = 0 from if_neg fun h => (h.2 ⟨k, hk⟩ ⟨j, hjm⟩ rfl).2 rfl
      ((mem_par β (inv_mem hg)).2 _ _ (blk_lt β (a := ⟨k, hk⟩) (b := ⟨j, hjm⟩) hj)), zero_mul]; rfl
  · rw [show parahoricIndicator L β A g = 0 from if_neg hg, mul_zero]; rfl

theorem indP_one_mul_indQ : indP L A 1 * parahoricIndicator L β A = doubleCosetIndicator₃ (A := A) (iwahoriSubgroup L m) 1 := by
  rw [← parahoricIndicator_one]
  funext g
  rw [Pi.mul_apply]
  by_cases hg : g ∈ parahoricSet L m 1
  · rw [show parahoricIndicator L β A g = 1 from if_pos (iwahori_par β ((mem_parahoricSet_one_iff g).1 hg)), mul_one]
  · rw [show indP L A 1 g = 0 from if_neg hg, zero_mul]

theorem indP_top_mul_indQ : indP L A m * parahoricIndicator L β A = parahoricIndicator L β A := by
  funext g
  rw [Pi.mul_apply]
  by_cases hg : g ∈ blockParahoric L β
  · rw [show indP L A m g = 1 from if_pos ((mem_parahoricSet_top_iff g).2 (mem_par β hg).1), one_mul]
  · rw [show parahoricIndicator L β A g = 0 from if_neg hg, mul_zero]

variable (hcl : ∀ f g : GL (Fin m) K → A, GoodK (iwahoriSubgroup L m) f → GoodK (iwahoriSubgroup L m) g →
  GoodK (iwahoriSubgroup L m) (cosetKernelConvolution₂ (iwahoriSubgroup L m) f g))
variable {M : Type} [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M)

def parabolicParahoricOperator (k : ℕ) : Module.End A M := R.rho (indP L A k * parahoricIndicator L β A)

theorem eOne : parabolicParahoricOperator β R 1 = 1 := by unfold parabolicParahoricOperator; rw [indP_one_mul_indQ]; exact R.one

theorem conv_simpleReflection_indP_eq_smul (k i : ℕ) (hkm : k ≤ m) (hik : i + 1 < k) (hP : GoodK (iwahoriSubgroup L m) (indP L A k)) :
    cosetKernelConvolution₂ (iwahoriSubgroup L m) (doubleCosetIndicator₃ (iwahoriSubgroup L m) (simpleReflectionGL m i)) (indP L A k) = (L.q : A) • indP L A k := by
  funext x
  rw [convolution_indK_eq_sum_representatives (rsS (by omega : i + 1 < m)) _ (leftInvariant_of_good_kernel hP) x]
  have h1 : ∀ c : L.rep, indP L A k ((rS (L := L) (m := m) (i := i) c)⁻¹ * x) = indP L A k x := fun c => by
    have e : (rS (L := L) (m := m) (i := i) c)⁻¹ * x ∈ parahoricSet L m k ↔ x ∈ parahoricSet L m k :=
      ⟨fun h => by simpa using mul_mem_parahoricSet (rS_mem_parK (by omega) hik c) h,
        fun h => mul_mem_parahoricSet (representative_inv_mem_parahoricSet (by omega) hik c) h⟩
    unfold indP
    split_ifs with h2 h3 h3 <;> first | rfl | exact absurd (e.1 h2) h3 | exact absurd (e.2 h3) h2
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, L.rep_card, Pi.smul_apply, nsmul_eq_mul,
    smul_eq_mul]

include hcl in
theorem eInv (k i : ℕ) (hkm : k < m) (hs : stN β k ≤ i) (hik : i + 1 < k) :
    simpleReflectionHeckeOperator L R i * parabolicParahoricOperator β R k = L.q • parabolicParahoricOperator β R k := by
  have hP := goodK_parahoricIndicator hcl k (by omega) hkm.le
  unfold simpleReflectionHeckeOperator parabolicParahoricOperator
  rw [← R.mul _ _ (goodInd _ _) (goodK_mul_indQ β hP), conv_simpleReflection_mul_indQ β hkm hs (by omega) hP, conv_simpleReflection_indP_eq_smul k i hkm.le hik hP, smul_mul_assoc,
    R.smul _ _ (goodK_mul_indQ β hP), Nat.cast_smul_eq_nsmul]

include hcl in
theorem eRec (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) :
    parabolicParahoricOperator β R (k + 1) = cosetOperatorSum (fun i => simpleReflectionHeckeOperator L R (stN β k + i)) (k - stN β k) * parabolicParahoricOperator β R k := by
  classical
  have hP := goodK_parahoricIndicator hcl k hk1 (by omega)
  have hs := stN_le β k
  have hX : ∀ j, j ≤ k → GoodK (iwahoriSubgroup L m) (parahoricCellIndicator L A k j) := fun j hj => by
    have := goodK_parahoricCellIndicator hcl hkm hP (k - j) (by omega)
    rwa [show k - (k - j) = j by omega] at this
  have e0 : indP L A (k + 1) = ∑ j ∈ Finset.range (k + 1), parahoricCellIndicator L A k j :=
    funext fun g => by rw [parahoricIndicator_succ_eq_sum hkm g, Finset.sum_apply]
  have e : indP L A (k + 1) * parahoricIndicator L β A =
      ∑ j ∈ Finset.range (k - stN β k + 1), parahoricCellIndicator L A k (stN β k + j) * parahoricIndicator L β A := by
    rw [e0, Finset.sum_mul, show k + 1 = stN β k + (k - stN β k + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => indX_mul_indQ_eq_zero_of_lt β hkm (Finset.mem_range.mp hj), zero_add]
  unfold parabolicParahoricOperator
  rw [e, rhoSum R _ _ fun j hj => goodK_mul_indQ β (hX _ (by have := Finset.mem_range.mp hj; omega)), ← parahoricCellIndicator_top hkm]
  have hc := cosetOperatorSum_mul_eq_sum (fun i => simpleReflectionHeckeOperator L R (stN β k + i))
    (fun j => R.rho (parahoricCellIndicator L A k (stN β k + j) * parahoricIndicator L β A)) (k - stN β k) fun j hj => by
      have hg := hX (stN β k + j + 1) (by omega)
      show _ = simpleReflectionHeckeOperator L R (stN β k + j) * R.rho (parahoricCellIndicator L A k (stN β k + j + 1) * parahoricIndicator L β A)
      unfold simpleReflectionHeckeOperator
      rw [← R.mul _ _ (goodInd _ _) (goodK_mul_indQ β hg), conv_simpleReflection_mul_indQ β hkm (by omega) (by omega) hg, reflection_conv_indicator_succ (by omega) hkm hg]
  rw [← hc, show stN β k + (k - stN β k) = k by omega]

end ParahoricBlockIdempotents
end SemistableCompatibility

end
end
