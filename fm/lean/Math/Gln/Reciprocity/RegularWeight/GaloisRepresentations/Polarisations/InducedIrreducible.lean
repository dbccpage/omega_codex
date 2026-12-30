import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Induction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AbelianDescent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem ne_tr (B : Basic) (H : Hodge) {p m : ℕ} [Fact p.Prime] (k : Kind) (F KF : Fld) (h : AbsGaloisRat) (hfd : IsFiniteOverRat F)
    (hfdKF : IsFiniteOverRat KF) (hFKF : F ≤ KF) (hmv : Moves h F F) (σ : Rep p m) (ν : HTw p) (hσ : IsRep F σ)
    (hirr : Irr KF σ) (hg : Geo k F ν σ) (hm : 0 < m) (hreg : ∀ j, (ν j + ν (j.comp (h : Qb →+* Qb))).Nodup)
    (htr : ∀ g ∈ Gal KF, trc σ g = trc (conjugateRep h σ) g) : False := by
  have hσK : IsRep KF σ := ((B.ops p m F σ hfd hσ).2.2.2.2.2 KF hfdKF hFKF).1
  have hc : IsRep F (conjugateRep h σ) := ((B.ops p m F σ hfd hσ).2.2.2.1 h F hmv).1
  have hcK : IsRep KF (conjugateRep h σ) := ((B.ops p m F _ hfd hc).2.2.2.2.2 KF hfdKF hFKF).1
  have hiso : Iso KF σ (conjugateRep h σ) := (B.bn p m KF σ hfdKF hσK).2.1 _ hcK hirr htr
  have g1 : Geo k KF ν (conjugateRep h σ) := H.iso p m k KF ν σ _ hfdKF hiso (H.res p m k F KF ν σ hfdKF hFKF hg)
  have g2 := H.res p m k F KF _ _ hfdKF hFKF (H.conj p m k F F h ν σ hfd hfd hmv hg)
  have hu := (H.uniq p m k k KF _ _ _ hfdKF g1 g2).1
  let j : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have h1 := hreg j
  have h2 : ν (j.comp (h : Qb →+* Qb)) = ν j := (congrFun hu j).symm
  rw [h2] at h1
  have hcard := hg.card j
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < (ν j).card)
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h1).2.2 hx hx

theorem induced_irreducible_on_finite_ext (B : Basic) (H : Hodge) {p m n : ℕ} [Fact p.Prime] (k : Kind) (F F0 : Fld) (h : AbsGaloisRat) (hS : IsTotallyRealSubfieldData p F F0 h)
    (hF : IsCMNumberField₂ F) (σ : Rep p m) (X : Rep p n) (ν : HTw p) (hσ : IsRep F σ) (hσi : IrrInf F σ)
    (hg : Geo k F ν σ) (hX : IsRep F0 X) (hind : IsInd F0 F ![1, h] σ X)
    (hreg : ∀ j, (ν j + ν (j.comp (h : Qb →+* Qb))).Nodup) (hm : 0 < m) (K : Fld) (hfdK : IsFiniteOverRat K) (hle0 : F0 ≤ K)
    (hK : ∀ g ∈ Gal F0, eps p g = 1 → g ∈ Gal K) : Irr K X := by
  obtain ⟨hR, hle, hG0, he, hh0, hhF, hreps, hst, hch⟩ := hS
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  have hfd0 : IsFiniteOverRat F0 := by obtain ⟨_, _⟩ := hR; infer_instance
  have hKF : K ≤ K ⊔ F := le_sup_left
  have hFKF : F ≤ K ⊔ F := le_sup_right
  have hfdKF : IsFiniteOverRat (K ⊔ F) := (B.gal.1 K F).2.2.1 hfdK hfd
  have hgKF : Gal (K ⊔ F) = Gal K ⊓ Gal F := (B.gal.1 K F).2.1
  have hgalLeGal : Gal F ≤ Gal F0 := (B.gal.1 F0 F).1.2 hle
  have hKle : Gal K ≤ Gal F0 := (B.gal.1 F0 K).1.2 hle0
  have hhK : h ∈ Gal K := hK h hh0 he
  have hind2 := (B.ind p m F0 F (Fin 2) ![1, h] σ hfd hle hσ).2 n X hX hind
  have hindK : IsInd K (K ⊔ F) ![1, h] σ X := hind2.2.2.2.2.2.2 K ![1, h] hle0 (fun i => by
    fin_cases i <;> simp [hhK, one_mem])
  have hXK : IsRep K X := ((B.ops p n F0 X hfd0 hX).2.2.2.2.2 K hfdK hle0).1
  have hσKF : IsRep (K ⊔ F) σ := ((B.ops p m F σ hfd hσ).2.2.2.2.2 _ hfdKF hFKF).1
  have hirr : Irr (K ⊔ F) σ := by
    intro V hV
    exact hσi V fun g hg he1 v hv => hV g (by rw [hgKF]; exact ⟨hK g (hgalLeGal hg) he1, hg⟩) v hv
  have hmv : ∀ s ∈ Gal F0, Moves s F F := (((B.gal.1 F0 F).2.2.2 hfd hle).2.2.1).1 hst
  have hstK : Stable (Gal K) (K ⊔ F) := by
    refine (((B.gal.1 K (K ⊔ F)).2.2.2 hfdKF hKF).2.2.1).2 fun s hs g => ?_
    rw [hgKF]
    have h1 := hmv s (hKle hs) g
    simp only [Subgroup.mem_inf]
    rw [h1, conj_iff (Gal K) s g hs]
  have hcrit := ((B.ind p m K (K ⊔ F) (Fin 2) ![1, h] σ hfdKF hKF hσKF).2 n X hXK hindK).2.2.2.2.2.1 hm hstK hirr
  refine hcrit.2 fun i i' ht => ?_
  have hmvh : Moves h F F := hmv h hh0
  have hc1 : conjugateRep 1 σ = σ := funext fun g => by simp [conjugateRep]
  fin_cases i <;> fin_cases i'
  · rfl
  · exfalso
    exact ne_tr B H k F _ h hfd hfdKF hFKF hmvh σ ν hσ hirr hg hm hreg fun g hg => by simpa [hc1] using ht g hg
  · exfalso
    exact ne_tr B H k F _ h hfd hfdKF hFKF hmvh σ ν hσ hirr hg hm hreg fun g hg => by simpa [hc1] using (ht g hg).symm
  · rfl

theorem irrInf_of_ind (B : Basic) {p n m d : ℕ} [Fact p.Prime] (F0 K : Fld) (hle : F0 ≤ K)
    (x : Fin d → AbsGaloisRat) (σ : Rep p m) (X : Rep p n) (hm : 0 < m)
    (hσi : IrrInf K σ) (hind : IsInd F0 K x σ X) (hirr : Irr K X) : IrrInf F0 X := by
  have hKle : Gal K ≤ Gal F0 := (B.gal.1 F0 K).1.2 hle
  obtain ⟨⟨hx, hu⟩, e, he⟩ := hind
  obtain ⟨i0, hi0, huq⟩ := hu 1 (one_mem _)
  have hx0 : x i0 ∈ Gal K := by simpa using hi0
  have huq' : ∀ i, x i ∈ Gal K → i = i0 := fun i hi => huq i (by simpa using hi)
  let w0 : Fin m → Ql p := Pi.single ⟨0, hm⟩ 1
  have hw0 : w0 ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hm⟩
    simp [w0] at this
  have hall : ∀ i, i = i0 := by
    by_contra hne
    obtain ⟨i1, hi1⟩ := not_forall.1 hne
    let V : Submodule (Ql p) (Fin n → Ql p) :=
      { carrier := {v | ∀ i, i ≠ i0 → e v i = 0}
        add_mem' := fun {a b} ha hb i hi => by simp [map_add, ha i hi, hb i hi]
        zero_mem' := fun i hi => by simp
        smul_mem' := fun c v hv i hi => by simp [map_smul, hv i hi] }
    have hst : Stab K X V := by
      intro g hg v hv i hi
      have hg0 : g ∈ Gal F0 := hKle hg
      obtain ⟨i', hi', -⟩ := hu (g⁻¹ * x i) (mul_mem (inv_mem hg0) (hx i))
      have hmem : (x i)⁻¹ * g * x i' ∈ Gal K := by
        have := inv_mem hi'
        simpa [mul_inv_rev, mul_assoc] using this
      show e ((X g).val *ᵥ v) i = 0
      rw [he g hg0 v i i' hmem]
      by_cases h' : i' = i0
      · exfalso
        apply hi
        apply huq' i
        rw [h'] at hmem
        have : x i = g * x i0 * ((x i)⁻¹ * g * x i0)⁻¹ := by group
        rw [this]
        exact mul_mem (mul_mem hg hx0) (inv_mem hmem)
      · simp [hv i' h']
    rcases hirr V hst with hV | hV
    · have hv : e.symm (fun i => if i = i0 then w0 else 0) ∈ V := fun i hi => by simp [hi]
      rw [hV, Submodule.mem_bot] at hv
      have := congrFun (e.symm.injective (hv.trans (map_zero e.symm).symm)) i0
      simp at this
      exact hw0 this
    · have hv : e.symm (fun i => if i = i1 then w0 else 0) ∈ V := hV ▸ Submodule.mem_top
      have := hv i1 hi1
      simp at this
      exact hw0 this
  have hmul := fun a b => ((B.ab.2 p).2.2.2.1 a b).1
  have hne1 := ((B.ab.2 p).2.2.2.1 1 1).2
  have hone : eps p 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    exact (mul_eq_left₀ hne1).1 h.symm
  intro V hV
  let π0 : (Fin n → Ql p) →ₗ[Ql p] (Fin m → Ql p) := (LinearMap.proj i0).comp e.toLinearMap
  have hinj : ∀ u v, e u i0 = e v i0 → u = v := fun u v h =>
    e.injective (funext fun i => by rw [hall i]; exact h)
  have hstab : ∀ g' ∈ Gal K, eps p g' = 1 → ∀ w ∈ V.map π0, (σ g').val *ᵥ w ∈ V.map π0 := by
    intro g' hg' he' w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    have hgK : x i0 * g' * (x i0)⁻¹ ∈ Gal K := mul_mem (mul_mem hx0 hg') (inv_mem hx0)
    have heg : eps p (x i0 * g' * (x i0)⁻¹) = 1 := by
      have hinv : eps p (x i0)⁻¹ * eps p (x i0) = 1 := by rw [← hmul, inv_mul_cancel, hone]
      rw [hmul, hmul, he', mul_one, mul_comm, hinv]
    have hmem : (x i0)⁻¹ * (x i0 * g' * (x i0)⁻¹) * x i0 ∈ Gal K := by
      simpa [mul_assoc] using hg'
    refine Submodule.mem_map.2 ⟨(X (x i0 * g' * (x i0)⁻¹)).val *ᵥ v, hV _ (hKle hgK) heg v hv, ?_⟩
    simp only [π0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [he _ (hKle hgK) v i0 i0 hmem]
    have hgg : (x i0)⁻¹ * (x i0 * g' * (x i0)⁻¹) * x i0 = g' := by group
    rw [hgg]
  rcases hσi (V.map π0) hstab with hW | hW
  · left
    rw [eq_bot_iff]
    intro v hv
    have : π0 v ∈ V.map π0 := Submodule.mem_map_of_mem hv
    rw [hW, Submodule.mem_bot] at this
    have h0 : e v i0 = e 0 i0 := by simpa [π0] using this
    exact (Submodule.mem_bot _).2 (hinj _ _ h0)
  · right
    rw [eq_top_iff]
    intro u _
    have : π0 u ∈ V.map π0 := hW ▸ Submodule.mem_top
    obtain ⟨v, hv, hvu⟩ := Submodule.mem_map.1 this
    rwa [← hinj v u (by simpa [π0] using hvu)]

theorem induced_irreducible_cyclotomic_of_isInd (B : Basic) (H : Hodge) {p m n : ℕ} [Fact p.Prime] (k : Kind) (F F0 : Fld) (h : AbsGaloisRat) (hS : IsTotallyRealSubfieldData p F F0 h)
    (hF : IsCMNumberField₂ F) (σ : Rep p m) (X : Rep p n) (ν : HTw p) (hσ : IsRep F σ) (hσi : IrrInf F σ)
    (hg : Geo k F ν σ) (hX : IsRep F0 X) (hind : IsInd F0 F ![1, h] σ X)
    (hreg : ∀ j, (ν j + ν (j.comp (h : Qb →+* Qb))).Nodup) (hm : 0 < m) : IrrInf F0 X := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  have hfd0 : IsFiniteOverRat F0 := by obtain ⟨⟨_, _⟩, _⟩ := hS; infer_instance
  have hle : F0 ≤ F := hS.2.1
  have hn : n = 2 * m := by
    have := ((B.ind p m F0 F (Fin 2) ![1, h] σ hfd hle hσ).2 n X hX hind).1
    simpa using this
  have hirr0 : Irr F0 X := induced_irreducible_on_finite_ext B H k F F0 h hS hF σ X ν hσ hσi hg hX hind hreg hm F0 hfd0 le_rfl fun g hg _ => hg
  obtain ⟨K, m', d, x, σ', hfdK, hleK, hK, hm', hσ'r, hσ'i, hind'⟩ := B.cliff p n F0 X hfd0 (by omega) hX hirr0
  exact irrInf_of_ind B F0 K hleK x σ' X hm' hσ'i hind'
    (induced_irreducible_on_finite_ext B H k F F0 h hS hF σ X ν hσ hσi hg hX hind hreg hm K hfdK hleK hK)

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility
open World

theorem irr_of_inf' {p n : ℕ} [Fact p.Prime] (F : Fld) (ρ : Rep p n) (h : IrrInf F ρ) : Irr F ρ := by
  intro V hV
  exact h V fun g hg _ v hv => hV g hg v hv

theorem induced_irreducible_cyclotomic_tower (B : Basic) (H : Hodge) {p m n : ℕ} [Fact p.Prime] (k : Kind) (F F0 : Fld) (h : AbsGaloisRat) (hS : IsTotallyRealSubfieldData p F F0 h)
    (hF : IsCMNumberField₂ F) (σ : Rep p m) (X : Rep p n) (ν : HTw p) (hσ : IsRep F σ) (hσi : IrrInf F σ)
    (hg : Geo k F ν σ) (hX : IsRep F0 X) (hind : IsInd F0 F ![1, h] σ X)
    (hreg : ∀ j, (ν j + ν (j.comp (h : Qb →+* Qb))).Nodup) (hm : 0 < m) : IrrInf F0 X :=
  induced_irreducible_cyclotomic_of_isInd B H k F F0 h hS hF σ X ν hσ hσi hg hX hind hreg hm

theorem wtBound (H : Hodge) {p n : ℕ} [Fact p.Prime] (k : Kind) (F : Fld) (hF : IsCMNumberField₂ F) (μ : HTw p) (ρ : Rep p n)
    (hg : Geo k F μ ρ) : ∃ M : ℤ, ∀ j, ∀ x ∈ μ j, |x| ≤ M := by
  obtain ⟨_, _⟩ := hF
  have hfd : IsFiniteOverRat F := inferInstance
  let res : (Qb →+* Ql p) → (F →+* Ql p) := fun j => j.comp (algebraMap F Qb)
  let g : (F →+* Ql p) → ℤ := fun e => if h : ∃ j, res j = e then ((μ h.choose).map abs).sum else 0
  have hg0 : ∀ e, 0 ≤ g e := by
    intro e; simp only [g]; split_ifs
    · exact Multiset.sum_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg y
    · exact le_rfl
  refine ⟨∑ e, g e, fun j x hx => ?_⟩
  have hex : ∃ j', res j' = res j := ⟨j, rfl⟩
  have hμ : μ j = μ hex.choose := by
    refine (H.uniq p n k k F μ μ ρ hfd hg hg).2 j hex.choose fun y hy => ?_
    have := congrArg (fun e : F →+* Ql p => e ⟨y, hy⟩) hex.choose_spec
    exact this.symm
  calc |x| ≤ ((μ j).map abs).sum :=
        Multiset.single_le_sum (fun y hy => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy; exact abs_nonneg z) _
          (Multiset.mem_map_of_mem _ hx)
    _ = g (res j) := by simp only [g, dif_pos hex, hμ]
    _ ≤ ∑ e, g e := Finset.single_le_sum (fun e _ => hg0 e) (Finset.mem_univ _)

theorem exists_automorphic_induced_and_uninduced (u : Prop) (W : World) (B : Basic) (H : Hodge) (R : W.Red) (k : Kind) (hG : W.GaloisRepOfForms False) (hy : Hyp u W k)
    {p n : ℕ} [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (hF : IsCMNumberField₂ F) (hn : 0 < n)
    (hg : RegGeom k F μ ρ) (hi : IrrInf F ρ) (hp : u → IsPureWeight ι μ) (hr : RealCyc p F) (M : ℤ)
    (hM : ∀ j, ∀ x ∈ μ j, |x| ≤ M) (A : ℤ) (hA : M < A) (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ)
    (hθ : Geo .pcr F (fun j => {a j}) (chRep θ)) (ha : ∀ j, a j = A ∨ a j = -A)
    (hc : ∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) :
    ∃ F0 h, IsTotallyRealSubfieldData p F F0 h ∧ ∃ (π : W.C F0) (w : ℤ) (s : W.C F), WtI (W := W) ι ({π} : W.I F0) w (indWt μ a h) ∧
      FrobeniusSatakeMatch (W := W) ι ({s} : W.I F) w (twRep θ ρ) ∧
      ∀ j : Qb →+* ℂ, ∑ i, W.inf s (j.comp ((![1, h] : Fin 2 → AbsGaloisRat) i : Qb →+* Qb)) = W.inf π j := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  obtain ⟨F0, h, hS⟩ := exists_isTotallyRealSubfieldData B p F hF hr
  obtain ⟨hR, hle, hG0, he, hh0, hhF, hreps, hst, hch⟩ := hS
  have hfd0 : IsFiniteOverRat F0 := by obtain ⟨_, _⟩ := hR; infer_instance
  have hN0 : Nice F0 := by obtain ⟨a, b⟩ := hR; exact ⟨a, Or.inl b⟩
  have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
  have hops := (B.ops p n F ρ hfd hg.rep).2.2.1 θ hθ.rep
  set σ := twRep θ ρ with hσdef
  have hσ : IsRep F σ := hops.1
  have hσi : IrrInf F σ := hops.2.2.2.2.1 hi
  have hσu : IsUnramifiedAlmostEverywhere F σ := hops.2.2.2.2.2.2 hg.unr hθ.unr
  have hgσ : Geo k F (fun j => (μ j).map (· + a j)) σ := (H.twist p).1 n k F μ a θ ρ hfd hθ (regGeom_iff.1 hg).1
  obtain ⟨X, hX, hind⟩ := (B.ind p n F0 F (Fin 2) ![1, h] σ hfd hle hσ).1 hreps
  have hIX := (B.ind p n F0 F (Fin 2) ![1, h] σ hfd hle hσ).2 _ X hX hind
  have hmv : ∀ i, Moves ((![1, h] : Fin 2 → AbsGaloisRat) i) F F := fun i =>
    (((B.gal.1 F0 F).2.2.2 hfd hle).2.2.1).1 hst _ (hreps.1 i)
  have hgX := geoInd B H F0 F hfd hle ![1, h] hmv σ X hσ hX hind k _ hgσ
  have hwt : (fun j => ∑ i, (fun j => (μ j).map (· + a j)) (j.comp ((![1, h] : Fin 2 → AbsGaloisRat) i : Qb →+* Qb))) =
      indWt μ a h := by
    have hone : ∀ j : Qb →+* Ql p, j.comp ((1 : AbsGaloisRat) : Qb →+* Qb) = j := fun j => by ext x; rfl
    funext j; simp [indWt, Fin.sum_univ_two, hone]
  rw [hwt] at hgX
  have hnod : ∀ j, (indWt μ a h j).Nodup := by
    intro j
    obtain ⟨c, hcc⟩ := B.cm.1
    have e2 := theta_h H F hfd θ a hθ c h (hch c hcc).1 (hc c hcc) j
    have n1 := ((regGeom_iff.1 hg).2 j)
    have n2 := ((regGeom_iff.1 hg).2 (j.comp (h : Qb →+* Qb)))
    simp only [indWt, e2]
    rcases ha j with h1 | h1
    · rw [h1]; exact cluster_nodup _ _ A M n1 n2 (hM j) (hM _) hA
    · rw [h1, neg_neg, add_comm]; exact cluster_nodup _ _ A M n2 n1 (hM _) (hM j) hA
  have hirr : IrrInf F0 X := induced_irreducible_cyclotomic_tower B H k F F0 h ⟨hR, hle, hG0, he, hh0, hhF, hreps, hst, hch⟩ hF σ X _ hσ hσi hgσ hX hind
    (fun j => by simpa [indWt] using hnod j) hn
  have hpX : u → IsPureWeight ι (indWt μ a h) := fun hu =>
    pure_ind B H F hfd ι θ a hθ hc h (fun c hcc => (hch c hcc).1) μ (hp hu)
  have haut := automorphic_over_totallyReal_subfield u W k hy F0 ι (indWt μ a h) X hR (by simp; omega) (regGeom_iff.2 ⟨hgX, hnod⟩) hirr hpX
  have hXu : IsUnramifiedAlmostEverywhere F0 X := hIX.2.2.2.1.1 hσu
  obtain ⟨π, w, s, h1, h2, h3⟩ := exists_form_of_induced_automorphic W R hG F0 F ι ![1, h] σ X _ hN0 hN hle hst hσ (irr_of_inf' F σ hσi) hX hXu
    hind hnod haut
  exact ⟨F0, h, ⟨hR, hle, hG0, he, hh0, hhF, hreps, hst, hch⟩, π, w, s, h1, h2, h3⟩

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility
open World

def GoodM (w c D : ℤ) (S : Multiset ℂ) : Prop := ∀ z ∈ S, ∃ r : ℤ, z = (w : ℂ) / 2 - r ∧ |r - c| ≤ D

theorem goodM_sumset (w1 c1 D1 w2 c2 D2 : ℤ) (S T : Multiset ℂ) (hS : GoodM w1 c1 D1 S) (hT : GoodM w2 c2 D2 T) :
    GoodM (w1 + w2) (c1 + c2) (D1 + D2) (pairwiseSums S T) := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨r1, rfl, h1⟩ := hS x hx
  obtain ⟨r2, rfl, h2⟩ := hT y hy
  refine ⟨r1 + r2, by push_cast; ring, ?_⟩
  have := abs_add_le (r1 - c1) (r2 - c2)
  rw [show r1 + r2 - (c1 + c2) = (r1 - c1) + (r2 - c2) by ring]
  exact this.trans (add_le_add h1 h2)

theorem goodM_of_le (w c D : ℤ) (S T : Multiset ℂ) (hST : S ≤ T) (hT : GoodM w c D T) : GoodM w c D S :=
  fun z hz => hT z (Multiset.mem_of_le hST hz)

theorem split_two (X Y S1 S2 : Multiset ℂ) (h : X + Y = S1 + S2) (hX : ∀ x ∈ X, x ∉ S2) (hY : ∀ y ∈ Y, y ∉ S1)
    (hS : ∀ z ∈ S1, z ∉ S2) : X = S1 := by
  have h2 := congrArg (Multiset.filter (· ∉ S2)) h
  have hY2 : Multiset.filter (· ∉ S2) Y = 0 := Multiset.filter_eq_nil.2 fun y hy => by
    have : y ∈ S1 + S2 := h ▸ Multiset.mem_add.2 (Or.inr hy)
    rcases Multiset.mem_add.1 this with h3 | h3
    · exact absurd h3 (hY y hy)
    · simp [h3]
  have hS22 : Multiset.filter (· ∉ S2) S2 = 0 := Multiset.filter_eq_nil.2 fun z hz => by simp [hz]
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hX, Multiset.filter_eq_self.2 hS, hY2, hS22] at h2
  simpa using h2

theorem infinityType_singleton₃ (W : World) {k : Fld} (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType (W := W) ({π} : W.I k) j = W.inf π j := by
  simp [World.isobaricInfinityType]

theorem isDual_chRep_inv {p : ℕ} [Fact p.Prime] (F : Fld) (θ : AbsGaloisRat → (Ql p)ˣ) : IsDual (Gal F) (chRep θ) (chRep θ⁻¹) := by
  intro g hg
  simp [chRep, Matrix.GeneralLinearGroup.scalar]

theorem thetaF (B : Basic) (H : Hodge) (p : ℕ) [Fact p.Prime] (F E : Fld) (hF : IsCMNumberField₂ F) (hE : ImSplit p E) (hEF : E ≤ F)
    (A : ℤ) : ∃ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ), Geo .pcr F (fun j => {a j}) (chRep θ) ∧
      (∀ j, a j = A ∨ a j = -A) ∧
      (∀ c, IsComplexConjugationElement c → (∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) ∧ ∀ g ∈ Gal F, θ g * θ (c * g * c) = 1) ∧
      IsRep F (chRep θ) ∧ IsUnramifiedAlmostEverywhere F (chRep θ) ∧ Geo .dR F (fun j => {-a j}) (chRep θ⁻¹) ∧ IsRep F (chRep θ⁻¹) ∧
      IsUnramifiedAlmostEverywhere F (chRep θ⁻¹) := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  obtain ⟨θ, a, hgE, ha, hc⟩ := H.thW p E A hE
  have hgF := H.res p 1 .pcr E F _ _ hfd hEF hgE
  have hle : Gal F ≤ Gal E := (B.gal.1 E F).1.2 hEF
  have hd := H.dual p 1 .dR F _ _ _ hfd (isDual_chRep_inv F θ) ((H.kind p 1 .dR F _ _ hfd).1 hgF)
  simp only [Multiset.map_singleton] at hd
  exact ⟨θ, a, hgF, ha, fun c h => ⟨(hc c h).1, fun g hg => (hc c h).2 g (hle hg)⟩, hgF.rep, hgF.unr, hd, hd.rep, hd.unr⟩

theorem runEq (W : World) (H : Hodge) (B : Basic) {p : ℕ} [Fact p.Prime] (F F0 : Fld) (hfd : IsFiniteOverRat F) (h : AbsGaloisRat)
    (hS : IsTotallyRealSubfieldData p F F0 h) (ι : Ql p ≃+* ℂ) (μ : HTw p) (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ)
    (hθ : Geo .pcr F (fun j => {a j}) (chRep θ))
    (hc : ∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) (π : W.C F0) (w : ℤ) (s : W.C F)
    (hW : WtI (W := W) ι ({π} : W.I F0) w (indWt μ a h))
    (hsum : ∀ j : Qb →+* ℂ, ∑ i, W.inf s (j.comp ((![1, h] : Fin 2 → AbsGaloisRat) i : Qb →+* Qb)) = W.inf π j)
    (j : Qb →+* Ql p) :
    W.inf s (ι.toRingHom.comp j) + W.inf s (ι.toRingHom.comp (j.comp (h : Qb →+* Qb))) =
      (μ j).map (fun m : ℤ => (w : ℂ) / 2 - ((m + a j : ℤ) : ℂ)) +
      (μ (j.comp (h : Qb →+* Qb))).map (fun m : ℤ => (w : ℂ) / 2 - ((m - a j : ℤ) : ℂ)) := by
  obtain ⟨c, hcc⟩ := B.cm.1
  have e2 := theta_h H F hfd θ a hθ c h (hS.2.2.2.2.2.2.2.2 c hcc).1 (hc c hcc) j
  have h1 := hsum (ι.toRingHom.comp j)
  have h2 := hW j
  rw [infinityType_singleton₃] at h2
  have hone : (ι.toRingHom.comp j).comp ((1 : AbsGaloisRat) : Qb →+* Qb) = ι.toRingHom.comp j := by ext x; rfl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hone] at h1
  rw [← RingHom.comp_assoc, h1, h2]
  simp only [indWt, e2, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1

theorem goodM_add_shifted_weights (w : ℤ) (μ1 μ2 : Multiset ℤ) (b M0 : ℤ) (h1 : ∀ x ∈ μ1, |x| ≤ M0) (h2 : ∀ x ∈ μ2, |x| ≤ M0) :
    GoodM w 0 (M0 + |b|) (μ1.map (fun m : ℤ => (w : ℂ) / 2 - ((m + b : ℤ) : ℂ)) +
      μ2.map (fun m : ℤ => (w : ℂ) / 2 - ((m - b : ℤ) : ℂ))) := by
  intro z hz
  rcases Multiset.mem_add.1 hz with hz | hz
  · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨m + b, rfl, ?_⟩
    have := h1 m hm
    rw [sub_zero]; exact (abs_add_le m b).trans (by omega)
  · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨m - b, rfl, ?_⟩
    have := h2 m hm
    rw [sub_zero]; exact (abs_sub m b).trans (by omega)

theorem algebraic_of_hasWeight (W : World) {k : Fld} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) (μ : HTw p)
    (h : WtI ι A w μ) : Alg A w := by
  intro e z hz
  have he : e = ι.toRingHom.comp ((ι.symm.toRingHom).comp e) := by ext x; simp
  rw [he, h] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem alg_of_good (W : World) {k : Fld} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ)
    (h : ∀ j : Qb →+* Ql p, ∃ c D, GoodM w c D (isobaricInfinityType A (ι.toRingHom.comp j))) : Alg A w := by
  intro e z hz
  have he : e = ι.toRingHom.comp ((ι.symm.toRingHom).comp e) := by ext x; simp
  rw [he] at hz
  obtain ⟨c, D, hg⟩ := h _
  obtain ⟨r, rfl, -⟩ := hg z hz
  exact ⟨r, rfl⟩

theorem eq_of_half (w r r' : ℤ) (h : (w : ℂ) / 2 - r = (w : ℂ) / 2 - r') : r = r' := by
  have : (r : ℂ) = r' := by linear_combination -h
  exact_mod_cast this

theorem runAut9 (u : Prop) (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind)
    (hG : W.GaloisRepOfForms False) (hy : Hyp u W k) (p n : ℕ) [Fact p.Prime] (F E : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
    (ρ : Rep p n) (hF : IsCMNumberField₂ F) (hE : ImSplit p E) (hEF : E ≤ F) (hn : 0 < n) (hg : RegGeom k F μ ρ) (hi : IrrInf F ρ)
    (hp : u → IsPureWeight ι μ) (hr : RealCyc p F) : ∃ A0 : ℤ, ∀ A : ℤ, A0 < A → ∀ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ),
      Geo .pcr F (fun j => {a j}) (chRep θ) → (∀ j, a j = A ∨ a j = -A) →
      (∀ c, IsComplexConjugationElement c → (∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) ∧ ∀ g ∈ Gal F, θ g * θ (c * g * c) = 1) →
      W.Aut F ι (fun j => (μ j).map (· + a j)) (twRep θ ρ) := by
  have hfd : IsFiniteOverRat F := finiteDimensional_field_of_niceC F hF
  have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
  have hρr : IsRep F ρ := hg.rep
  have hρu : IsUnramifiedAlmostEverywhere F ρ := hg.unr
  obtain ⟨M, hM⟩ := wtBound H k F hF μ ρ (regGeom_iff.1 hg).1
  have hM' : ∀ j, ∀ x ∈ μ j, |x| ≤ max M 0 := fun j x hx => (hM j x hx).trans (le_max_left _ _)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  set M0 := max M 0
  have htempered : ∀ (A : W.I F) (w : ℤ), Alg A w → IsTemperedAlmostEverywhere₂ A := fun A w hA => (((K.a F hN).1 A).2.2.2.2.2.1 w hA).1
  obtain ⟨θ1, a1, g1, ha1, hc1, hr1, hu1, gd1, hri1, hui1⟩ := thetaF B H p F E hF hE hEF (M0 + 1)
  obtain ⟨F01, h1, hS1, π1, w1, s1, hW1, hMt1, hsum1⟩ := exists_automorphic_induced_and_uninduced u W B H R k hG hy F ι μ ρ hF hn hg hi hp hr M0 hM'
    (M0 + 1) (by omega) θ1 a1 g1 ha1 (fun c hc => (hc1 c hc).1)
  obtain ⟨t1, wt1, hMtt1, hWt1⟩ := L.char F hN p ι _ _ gd1
  have hops1 := (B.ops p n F ρ hfd hρr).2.2.1 θ1 hr1
  obtain ⟨T0, hT0⟩ := L.ten F hN {t1} {s1} (htempered _ _ (algebraic_of_hasWeight W ι _ _ _ hWt1))
  have hT0' : IsSatakeTensor₂ {s1} {t1} T0 := ((K.a F hN).2.1 {t1} {s1} T0 {t1} hT0).2.1
  have hMT0 : FrobeniusSatakeMatch ι T0 (w1 + wt1) ρ := by
    have := (((K.m F hN p ι n {s1} w1 (twRep θ1 ρ) hops1.1 (hops1.2.2.2.2.2.2 hρu hu1)).2 hMt1).2.2.2.2.2.1
      {t1} T0 wt1 θ1⁻¹ hri1 hui1 hMtt1).1 hT0'
    rwa [twRep_inv] at this
  have hG1 : ∀ j : Qb →+* Ql p, GoodM w1 0 (M0 + (M0 + 1)) (W.inf s1 (ι.toRingHom.comp j)) := by
    intro j
    have e := runEq W H B F F01 hfd h1 hS1 ι μ θ1 a1 g1 (fun c hc => (hc1 c hc).1) π1 w1 s1 hW1 hsum1 j
    have hb : |a1 j| = M0 + 1 := by
      rcases ha1 j with h | h
      · rw [h]; exact abs_of_nonneg (by omega)
      · rw [h, abs_neg]; exact abs_of_nonneg (by omega)
    refine goodM_of_le _ _ _ _ _ (e ▸ Multiset.le_add_right _ _) ?_
    rw [← hb]
    exact goodM_add_shifted_weights w1 _ _ (a1 j) M0 (hM' j) (hM' _)
  refine ⟨2 * M0 + 1, fun A hA θ a hθ ha hc => ?_⟩
  have hca : ∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j := fun c hc' => (hc c hc').1
  obtain ⟨F0, h, hS, π, w, s, hW, hMt, hsum⟩ := exists_automorphic_induced_and_uninduced u W B H R k hG hy F ι μ ρ hF hn hg hi hp hr M0 hM' A (by omega)
    θ a hθ ha hca
  obtain ⟨t, wt, hMtt, hWt⟩ := L.char F hN p ι _ _ ((H.kind p 1 .dR F _ _ hfd).1 hθ)
  have hops := (B.ops p n F ρ hfd hρr).2.2.1 θ hθ.rep
  obtain ⟨T', hT'⟩ := L.ten F hN {t} T0 (htempered _ _ (algebraic_of_hasWeight W ι _ _ _ hWt))
  have hT'' : IsSatakeTensor₂ T0 {t} T' := ((K.a F hN).2.1 {t} T0 T' {t} hT').2.1
  have hMT' : FrobeniusSatakeMatch ι T' (w1 + wt1 + wt) (twRep θ ρ) :=
    (((K.m F hN p ι n T0 (w1 + wt1) ρ hρr hρu).2 hMT0).2.2.2.2.2.1 {t} T' wt θ hθ.rep hθ.unr hMtt).1 hT''
  have hGT : ∀ j : Qb →+* Ql p, GoodM (w1 + wt1 + wt) (0 + -a1 j + a j) (M0 + (M0 + 1) + 0 + 0)
      (isobaricInfinityType T' (ι.toRingHom.comp j)) := by
    intro j
    rw [L.tensorInfinityType₂ F hN T0 {t} T' hT'', L.tensorInfinityType₂ F hN {s1} {t1} T0 hT0']
    refine goodM_sumset _ _ _ _ _ _ _ _ (goodM_sumset _ _ _ _ _ _ _ _ ?_ ?_) ?_
    · rw [infinityType_singleton₃]; exact hG1 j
    · rw [hWt1 j]
      intro z hz
      simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
      exact ⟨-a1 j, hz, by simp⟩
    · rw [hWt j]
      intro z hz
      simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
      exact ⟨a j, hz, by simp⟩
  have hGs : ∀ j : Qb →+* Ql p, GoodM w 0 (M0 + A) (W.inf s (ι.toRingHom.comp j)) := by
    intro j
    have e := runEq W H B F F0 hfd h hS ι μ θ a hθ hca π w s hW hsum j
    have hb : |a j| = A := by
      rcases ha j with h' | h'
      · rw [h']; exact abs_of_nonneg (by omega)
      · rw [h', abs_neg]; exact abs_of_nonneg (by omega)
    refine goodM_of_le _ _ _ _ _ (e ▸ Multiset.le_add_right _ _) ?_
    rw [← hb]
    exact goodM_add_shifted_weights w _ _ (a j) M0 (hM' j) (hM' _)
  have hAs : Alg ({s} : W.I F) w := alg_of_good W ι _ w fun j => ⟨0, M0 + A, by rw [infinityType_singleton₃]; exact hGs j⟩
  have hAT : Alg T' (w1 + wt1 + wt) := alg_of_good W ι _ _ fun j => ⟨_, _, hGT j⟩
  have hU := ((K.m F hN p ι n {s} w (twRep θ ρ) hops.1 (hops.2.2.2.2.2.2 hρu hθ.unr)).2 hMt).2.2.1 T' _ hMT'
  have hw : w = w1 + wt1 + wt := hU.2 hn (htempered _ _ hAs) (htempered _ _ hAT)
  have hsT : ({s} : W.I F) = T' := hU.1 hw
  have hGs2 : ∀ j : Qb →+* Ql p, GoodM w (0 + -a1 j + a j) (M0 + (M0 + 1) + 0 + 0) (W.inf s (ι.toRingHom.comp j)) := by
    intro j
    have := hGT j
    rwa [← hsT, infinityType_singleton₃, ← hw] at this
  obtain ⟨c, hcc⟩ := B.cm.1
  have hah : ∀ j : Qb →+* Ql p, a (j.comp (h : Qb →+* Qb)) = -a j := fun j =>
    theta_h H F hfd θ a hθ c h (hS.2.2.2.2.2.2.2.2 c hcc).1 (hca c hcc) j
  refine ⟨s, w, hMt, fun j => ?_⟩
  rw [infinityType_singleton₃]
  have e := runEq W H B F F0 hfd h hS ι μ θ a hθ hca π w s hW hsum j
  have hX := split_two _ _ _ _ e ?_ ?_ ?_
  · rw [hX]
    simp only [Multiset.map_map, Function.comp_def]
  · intro x hx hx2
    obtain ⟨r, rfl, hr⟩ := hGs2 j x hx
    obtain ⟨m, hm, hm2⟩ := Multiset.mem_map.1 hx2
    have e1 := eq_of_half _ _ _ hm2
    have h1 := abs_le.1 hr
    have h2 := abs_le.1 (hM' _ m hm)
    rcases ha j with h3 | h3 <;> rcases ha1 j with h4 | h4 <;> omega
  · intro y hy hy1
    obtain ⟨r, rfl, hr⟩ := hGs2 (j.comp (h : Qb →+* Qb)) y hy
    obtain ⟨m, hm, hm2⟩ := Multiset.mem_map.1 hy1
    have e1 := eq_of_half _ _ _ hm2
    have h1 := abs_le.1 hr
    have h2 := abs_le.1 (hM' _ m hm)
    rw [hah j] at h1
    rcases ha j with h3 | h3 <;> rcases ha1 (j.comp (h : Qb →+* Qb)) with h4 | h4 <;> omega
  · intro z hz hz2
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨m', hm', hm2⟩ := Multiset.mem_map.1 hz2
    have e1 := eq_of_half _ _ _ hm2
    have h1 := abs_le.1 (hM' _ m hm)
    have h2 := abs_le.1 (hM' _ m' hm')
    rcases ha j with h3 | h3 <;> omega

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace InducedIrreducibility

theorem runAut (u : Prop) (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind)
    (hG : W.GaloisRepOfForms False) (hy : Hyp u W k) (p n : ℕ) [Fact p.Prime] (F E : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
    (ρ : Rep p n) (hF : IsCMNumberField₂ F) (hE : ImSplit p E) (hEF : E ≤ F) (hn : 0 < n) (hg : RegGeom k F μ ρ) (hi : IrrInf F ρ)
    (hp : u → IsPureWeight ι μ) (hr : RealCyc p F) : ∃ A0 : ℤ, ∀ A : ℤ, A0 < A → ∀ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ),
      Geo .pcr F (fun j => {a j}) (chRep θ) → (∀ j, a j = A ∨ a j = -A) →
      (∀ c, IsComplexConjugationElement c → (∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = -a j) ∧ ∀ g ∈ Gal F, θ g * θ (c * g * c) = 1) →
      W.Aut F ι (fun j => (μ j).map (· + a j)) (twRep θ ρ) :=
  runAut9 u W B H L K R k hG hy p n F E ι μ ρ hF hE hEF hn hg hi hp hr

theorem twCore (u : Prop) (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind)
    (hG : W.GaloisRepOfForms False) (hy : Hyp u W k) (p n : ℕ) [Fact p.Prime] (F E : Fld) (ι : Ql p ≃+* ℂ) (μ : HTw p)
    (ρ : Rep p n) (hF : IsCMNumberField₂ F) (hE : ImSplit p E) (hEF : E ≤ F) (hn : 0 < n) (hg : RegGeom k F μ ρ) (hi : IrrInf F ρ)
    (hp : u → IsPureWeight ι μ) (hr : RealCyc p F) : TwAut W p n F ι μ ρ := by
  obtain ⟨A0, hA⟩ := runAut u W B H L K R k hG hy p n F E ι μ ρ hF hE hEF hn hg hi hp hr
  obtain ⟨θ, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := thetaF B H p F E hF hE hEF (A0 + 1)
  exact ⟨θ, a, h4, h5, h6, h7, h8, hA (A0 + 1) (by omega) θ a h1 h2 h3⟩

theorem enlGoal (u : Prop) (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind)
    (hG : W.GaloisRepOfForms False) (hy : Hyp u W k) : CmAutomorphyOverEnlargedField u W k := by
  intro p n _ F E ι μ ρ hF hE hEF hn hg hi hp hr
  have hN : Nice F := by obtain ⟨a, b⟩ := hF; exact ⟨a, Or.inr b⟩
  exact automorphic_of_twist W B K p n F ι μ ρ hN hg.rep hg.unr (twCore u W B H L K R k hG hy p n F E ι μ ρ hF hE hEF hn hg hi hp hr)

theorem cmGoal (u : Prop) (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind)
    (hG : W.GaloisRepOfForms False) (hy : Hyp u W k) : CmGoal u W k :=
  cm_automorphy_of_enlargedField u W B H R k hG (enlGoal u W B H L K R k hG hy)

end InducedIrreducibility
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

theorem World.redInd (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind) :
    W.RedInd k :=
  InducedIrreducibility.ofCm W k fun hG hy => InducedIrreducibility.cmGoal True W B H L K R k hG hy

theorem World.redInd0 (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (k : Kind) :
    W.RedInd0 k := by
  intro hG hy0 p n _ F ι μ ρ hN hn hg ⟨hi, hr⟩
  have hy : InducedIrreducibility.Hyp False W k := fun p n _ F ι μ ρ hN hn hg ⟨hi, _, hm⟩ => hy0 p n F ι μ ρ hN hn hg ⟨hi, hm⟩
  obtain ⟨hK, hF⟩ := hN
  rcases hF with hF | hF
  · exact InducedIrreducibility.trCase False W k hy p n F ι μ ρ hF ⟨hK, Or.inl hF⟩ hn hg hi False.elim
  · exact InducedIrreducibility.cmGoal False W B H L K R k hG hy p n F ι μ ρ ⟨hK, hF⟩ hn hg hi False.elim hr

end RegularReciprocity

end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.QuadraticBaseChangeMembers
open St
open World
open RegularReciprocity.AlmostEverywhereDual
variable {W : World}

theorem irr_of_trace (B : Basic) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : IsFiniteOverRat F) {n m : ℕ} (hnm : m = n) (ρ : Rep p n)
    (σ : Rep p m) (hρ : IsRep F ρ) (hσ : IsRep F σ) (hirr : Irr F σ) (htr : ∀ g ∈ Gal F, trc ρ g = trc σ g) : Irr F ρ := by
  subst hnm
  have hiso := (B.bn p m F σ hF hσ).2.1 ρ hρ hirr fun g hg => (htr g hg).symm
  exact ((B.ops p m F σ hF hσ).2.2.2.2.1 ρ hiso).2.2.1 hirr

theorem weight_eq (B : Basic) (L : W.Laws) (K : W.Calc) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ)
    {n r : ℕ} {d : Fin r → ℕ} {ρ : Rep p n} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal F) ρ σ) (hrep : IsRep F ρ)
    (hσ : ∀ i, 0 < d i ∧ IsRep F (σ i)) {π : W.C F} {w : ℤ} (ha : Alg {π} w) (hmt : FrobeniusSatakeMatch ι {π} w ρ)
    {πs : Fin r → W.C F} {ws : Fin r → ℤ} (hmts : ∀ i, FrobeniusSatakeMatch ι {πs i} (ws i) (σ i)) (has : ∀ i, Alg {πs i} (ws i)) (i : Fin r) :
    ws i = w := by
  have hFd := isFiniteOverRat_of_nice hF
  have temperedAtOfKFiniteVector_holds := (((K.a F hF).1 {π}).2.2.2.2.2.1 w ha).1
  have temperedFromInduction_of_halfIntegral := (((K.a F hF).1 {πs i}).2.2.2.2.2.1 (ws i) (has i)).1
  have crd := ((K.a F hF).1 {πs i}).1
  obtain ⟨P, hP, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩⟩ := exists_maximal_of_almostEvery B hFd
    (almostEvery_and₂ (almostEvery_and₂ (almostEvery_and₂ hmt (hmts i)) (almostEvery_and₂ temperedAtOfKFiniteVector_holds temperedFromInduction_of_halfIntegral)) crd)
  have hfr := (B.frob F hFd).1 P hP
  obtain ⟨f, hf⟩ := hfr.2.2.2.1
  have hq1 : 1 < qN F P := by
    rw [hfr.2.1]; exact Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hfr.2.2.1) hfr.1
  have hprod := ((B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) d σ hsum).2.2.1 f⁻¹ (inv_mem hf.1)
  have hdvd : (σ i f⁻¹).val.charpoly ∣ (ρ f⁻¹).val.charpoly := by
    rw [hprod.2]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hne : satI ({πs i} : W.I F) P ≠ 0 := by
    intro h0; have := h5.2.1; rw [h0, rank_single] at this; simp at this
    exact absurd this.symm (ne_of_gt ((L.bas F hF (πs i)).1))
  obtain ⟨z', hz'⟩ := Multiset.exists_mem_of_ne_zero hne
  set c : ℂ := (Real.sqrt (qN F P) : ℂ)
  have root : ∀ (s : Multiset ℂ) (u : ℂ) (x : ℂ), ((s.map fun z => X - Polynomial.C (u * z)).prod).eval x = 0 ↔ ∃ z ∈ s, x = u * z := by
    intro s u x
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have e1 : ((((satI ({πs i} : W.I F) P).map fun z => X - Polynomial.C (c ^ ws i * z)).prod).map ι.symm.toRingHom).eval
      (ι.symm (c ^ ws i * z')) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ ι.symm.toRingHom (ι.symm.toRingHom (c ^ ws i * z')) _ = 0
    rw [Polynomial.eval₂_at_apply, (root _ _ _).2 ⟨z', hz', rfl⟩, map_zero]
  rw [← h2 f hf] at e1
  have e2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd e1
  rw [h1 f hf, Polynomial.eval_map] at e2
  change Polynomial.eval₂ ι.symm.toRingHom (ι.symm.toRingHom (c ^ ws i * z')) _ = 0 at e2
  rw [Polynomial.eval₂_at_apply] at e2
  have e3 := (map_eq_zero_iff _ ι.symm.injective).1 e2
  obtain ⟨z, hz, hx⟩ := (root _ _ _).1 e3
  have n1 := h3 z hz
  have n2 := h4 z' hz'
  have hn := congrArg norm hx
  rw [norm_mul, norm_mul, n1, n2, mul_one, mul_one, norm_zpow, norm_zpow] at hn
  have hc : ‖c‖ = Real.sqrt (qN F P) := by simp [c, Real.sqrt_nonneg]
  rw [hc] at hn
  have hs1 : 1 < Real.sqrt (qN F P) := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < qN F P)
  exact zpow_right_injective₀ (by linarith) (ne_of_gt hs1) hn

theorem alg_of_wt {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {F : Fld} {A : W.I F} {w : ℤ} {μ : HTw p}
    (h : WtI ι A w μ) : Alg A w := by
  intro j z hz
  have e : j = ι.toRingHom.comp (ι.symm.toRingHom.comp j) := by ext x; simp
  rw [e, h] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem irrOf_aux (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) : W.IrrOf k := by
  intro hP hFM p _ F ι π w n μ ρ hF ha hss hrg hmt
  have hFd := isFiniteOverRat_of_nice hF
  have hrep := hrg.rep
  have hunr := hrg.unr
  have hgeo := regGeom_iff.1 hrg
  obtain ⟨r, d, σ, hsum, hσ⟩ := (B.bn p n F ρ hFd hrep).2.2.2.1 hss
  obtain ⟨ν, hν⟩ := hP p n F (Fin r) d μ ρ σ hFd hsum hgeo.1
  have hμ : μ = fun j => ∑ i, ν i j := (H.uniq p n k k F μ _ ρ hFd hgeo.1 (H.sum p n k F (Fin r) d ν ρ σ hFd hsum hν)).1
  have hreg : ∀ i, RegGeom k F (ν i) (σ i) := fun i => regGeom_iff.2 ⟨hν i, fun j => by
    have h1 := hgeo.2 j
    rw [hμ] at h1
    exact Multiset.nodup_of_le (Finset.single_le_sum (f := fun i => ν i j) (fun i _ => zero_le) (Finset.mem_univ i)) h1⟩
  have haut : ∀ i, W.Aut F ι (ν i) (σ i) := fun i => hFM p (d i) F ι (ν i) (σ i) hF (hσ i).1 (hreg i) (hσ i).2.2
  choose πs ws hmts hwts using haut
  have hw : ∀ i, ws i = w := weight_eq B L K hF ι hsum hrep (fun i => ⟨(hσ i).1, (hσ i).2.1⟩) ha hmt hmts
    (fun i => alg_of_wt ι (hwts i))
  have hsumI := (B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) d σ hsum
  have hmtS : FrobeniusSatakeMatch ι (∑ i, ({πs i} : W.I F)) w ρ := by
    refine (K.s F hF p ι n w ρ (Fin r) d σ (fun i => {πs i}) hrep hunr fun i => ⟨(hσ i).2.1, (hν i).unr, ?_⟩).2
      fun g hg => (hsumI.2.2.1 g hg).1
    rw [← hw i]; exact hmts i
  have hπ : ({π} : W.I F) = ∑ i, ({πs i} : W.I F) := ((((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.1 _ w hmtS).1 rfl)
  have hr : r = 1 := by
    have := congrArg Multiset.card hπ
    rw [map_sum_card] at this; simpa using this.symm
  subst hr
  have hπ0 : π = πs 0 := by simpa using hπ
  subst hπ0
  have hn : d 0 = n := by rw [hsumI.2.1]; simp
  refine ⟨irr_of_trace B hFd hn ρ (σ 0) hrep (hσ 0).2.1 (hσ 0).2.2 fun g hg => by simpa using (hsumI.2.2.1 g hg).1, ?_⟩
  have hμ0 : μ = ν 0 := by rw [hμ]; simp
  rw [hμ0, ← hw 0]; exact hwts 0

end RegularReciprocity.QuadraticBaseChangeMembers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.QuadraticBaseChangeMembers
open St
open World
open RegularReciprocity.AlmostEverywhereDual
variable {W : World} {k : Fld}

def quadraticCharacterOfField (E : Fld) (g : AbsGaloisRat) : ℂˣ := if g ∈ Gal E then 1 else -1

def IsQuadraticCharacterForm (W : World) (k E : Fld) (χ : W.C k) : Prop := W.rk χ = 1 ∧ (∀ j, W.inf χ j = {0}) ∧
  ∀ P, P.IsMaximal → (∀ g ∈ Ine P ⊓ Gal k, quadraticCharacterOfField E g = 1) → W.sph χ P ∧ ∀ f, IsFrob k P f → W.sat χ P = {(quadraticCharacterOfField E f⁻¹ : ℂ)}

def IsIndexAtMostTwo (E : Fld) : Prop := ∀ a b : AbsGaloisRat, a ∉ Gal E → b ∉ Gal E → a * b ∈ Gal E

theorem quadraticCharacter_map_mul {E : Fld} (hq : IsIndexAtMostTwo E) (a b : AbsGaloisRat) : quadraticCharacterOfField E (a * b) = quadraticCharacterOfField E a * quadraticCharacterOfField E b := by
  unfold quadraticCharacterOfField
  by_cases ha : a ∈ Gal E <;> by_cases hb : b ∈ Gal E
  · simp [ha, hb, mul_mem ha hb]
  · have : a * b ∉ Gal E := fun h => hb (by simpa using mul_mem (inv_mem ha) h)
    simp [ha, hb, this]
  · have : a * b ∉ Gal E := fun h => ha (by simpa using mul_mem h (inv_mem hb))
    simp [ha, hb, this]
  · simp [ha, hb, hq a b ha hb]

theorem finiteDimensional_of_imSplit {q : ℕ} {E : Fld} (hE : ImSplit q E) : IsFiniteOverRat E :=
  Module.finite_of_finrank_pos (by rw [hE.2.1]; norm_num)

theorem nice_sup (B : Basic) (hk : Nice k) {q : ℕ} {E : Fld} (hE : ImSplit q E) (hq : IsIndexAtMostTwo E) :
    Nice (k ⊔ E) ∧ IsCMNumberField₂ (k ⊔ E) := by
  have hcm := B.cm.2.2.2.2
  have hkf := isFiniteOverRat_of_nice hk
  have hEf := finiteDimensional_of_imSplit hE
  have Kf := (B.gal.1 k E).2.2.1 hkf hEf
  have hgal := (B.gal.1 k E).2.1
  have hEn := (hcm E hEf).2.2.1.1 hE.1
  have hN : Nice (k ⊔ E) := (hcm _ Kf).1.2 fun c c' hc hc' => by
    rw [hgal]; exact Subgroup.mem_inf.2 ⟨(hcm k hkf).1.1 hk c c' hc hc', (hcm E hEf).1.1 hEn.1 c c' hc hc'⟩
  refine ⟨hN, (hcm _ Kf).2.2.1.2 ⟨hN, fun c hc h => hEn.2 c hc ?_⟩⟩
  rw [hgal] at h; exact (Subgroup.mem_inf.1 h).2

theorem chi_ex (B : Basic) (L : W.Laws) (hk : Nice k) {q : ℕ} {E : Fld} (hE : ImSplit q E) (hq : IsIndexAtMostTwo E) :
    ∃ χ : W.C k, IsQuadraticCharacterForm W k E χ := by
  have Kf := (B.gal.1 k E).2.2.1 (isFiniteOverRat_of_nice hk) (finiteDimensional_of_imSplit hE)
  have hgal := (B.gal.1 k E).2.1
  exact L.fin k hk (quadraticCharacterOfField E) (k ⊔ E) Kf le_sup_left (fun a _ b _ => quadraticCharacter_map_mul hq a b) fun g hg => by
    rw [hgal] at hg; simp [quadraticCharacterOfField, (Subgroup.mem_inf.1 hg).2]

theorem index_two (B : Basic) {E : Fld} (hq : IsIndexAtMostTwo E) {s : AbsGaloisRat} (hs : s ∈ Gal k) (hsE : s ∉ Gal E) :
    (Gal (k ⊔ E)).relIndex (Gal k) = 2 := by
  have hgal := (B.gal.1 k E).2.1
  have hs' : s⁻¹ ∉ Gal E := fun h => hsE (by simpa using inv_mem h)
  refine reps_index (x := ![1, s]) ⟨fun i => by fin_cases i <;> simp [hs, one_mem], fun g hg => ?_⟩
  rw [hgal]
  by_cases hgE : g ∈ Gal E
  · refine ⟨0, by simp [Subgroup.mem_inf, hg, hgE], fun i hi => ?_⟩
    fin_cases i
    · rfl
    · exfalso
      have h2 := (Subgroup.mem_inf.1 hi).2
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
      exact hs' (by simpa using mul_mem h2 (inv_mem hgE))
  · refine ⟨1, ?_, fun i hi => ?_⟩
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hs) hg, hq _ _ hs' hgE⟩
    · fin_cases i
      · exfalso; have h2 := (Subgroup.mem_inf.1 hi).2; simp at h2; exact hgE h2
      · rfl

theorem pow_mem_iff {E : Fld} (hq : IsIndexAtMostTwo E) {f : AbsGaloisRat} (hf : f ∉ Gal E) (n : ℕ) : f ^ n ∈ Gal E ↔ Even n := by
  induction n with
  | zero => simp [one_mem]
  | succ n ih =>
    rw [pow_succ, Nat.even_add_one, ← ih]
    constructor
    · intro h h'; exact hf (by simpa using mul_mem (inv_mem h') h)
    · intro h; exact hq _ _ h hf

theorem innerProduct_singleton_eq_count₃ (a : W.C k) (X : W.I k) : ip ({a} : W.I k) X = X.count a := by simp [ip]

theorem rank_add (A C : W.I k) : rank (A + C) = rank A + rank C := by simp [rank]

theorem isBaseChange_quadratic_twist (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {q : ℕ} {E : Fld} (hE : ImSplit q E) (hq : IsIndexAtMostTwo E)
    {χ : W.C k} (hχ : IsQuadraticCharacterForm W k E χ) {π : W.C k} {T : W.I k} (hT : IsSatakeTensor₂ {χ} {π} T) {A' : W.I (k ⊔ E)}
    (hA : IsBC {π} A') : IsBC T A' := by
  have hkf := isFiniteOverRat_of_nice hk
  have Kf := (B.gal.1 k E).2.2.1 hkf (finiteDimensional_of_imSplit hE)
  have hgal := (B.gal.1 k E).2.1
  have hfK := (B.frob (k ⊔ E) Kf).2.1
  refine almostAll_mono (almostEvery_and₂ (almostEvery_and₂ hA hT) hfK) fun P hP h => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hc : ∀ g ∈ Ine P ⊓ Gal k, quadraticCharacterOfField E g = 1 := fun g hg => by
    have := h3.1 (Subgroup.mem_inf.1 hg).1
    rw [hgal] at this; simp [quadraticCharacterOfField, (Subgroup.mem_inf.1 this).2]
  have hfr := (B.frob k hkf).1 P hP
  obtain ⟨f, hf⟩ := hfr.2.2.2.1
  obtain ⟨f', hf'⟩ := ((B.frob (k ⊔ E) Kf).1 P hP).2.2.2.1
  have hrel := (hfr.2.2.2.2.1 (k ⊔ E) Kf le_sup_left).2 f f' hf hf'
  have hfe : f ^ (resDeg (k ⊔ E) P / resDeg k P) ∈ Gal E := by
    have : f ^ (resDeg (k ⊔ E) P / resDeg k P) ∈ Gal (k ⊔ E) := by simpa using mul_mem hf'.1 (h3.1 hrel)
    rw [hgal] at this; exact (Subgroup.mem_inf.1 this).2
  have hsat := (hχ.2.2 P hP hc).2 f hf
  rw [h1, h2, isobaricSatake_singleton, isobaricSatake_singleton, hsat, mulM_single, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [mul_pow]
  suffices hh : (quadraticCharacterOfField E f⁻¹ : ℂ) ^ (resDeg (k ⊔ E) P / resDeg k P) = 1 by rw [hh, one_mul]
  by_cases hm : f⁻¹ ∈ Gal E
  · simp [quadraticCharacterOfField, hm]
  · have hnf : f ∉ Gal E := fun h => hm (inv_mem h)
    have hev := (pow_mem_iff hq hnf _).1 hfe
    simp [quadraticCharacterOfField, hm, hev.neg_one_pow]

theorem eta_mem (B : Basic) (L : W.Laws) (K : W.Calc) (hk : Nice k) {q : ℕ} {E : Fld} (hE : ImSplit q E) (hq : IsIndexAtMostTwo E)
    {s : AbsGaloisRat} (hs : s ∈ Gal k) (hsE : s ∉ Gal E) {π : W.C k} {w : ℤ} (ha : Alg {π} w) {Bd T' : W.I k}
    (hd : IsSatakeDual {π} Bd) (hT' : IsSatakeTensor₂ {π} Bd T') {χ : W.C k} (hχ : IsQuadraticCharacterForm W k E χ)
    (hno : ∀ π' : W.C (k ⊔ E), ¬ IsBC (W := W) {π} {π'}) : χ ∈ T' := by
  have hN := (nice_sup B hk hE hq).1
  have hkK : k ≤ k ⊔ E := le_sup_left
  obtain ⟨A', hA'⟩ := L.bc k (k ⊔ E) hk hN hkK {π}
  obtain ⟨AI, hAI⟩ := L.ai k (k ⊔ E) hk hN hkK A'
  have hcal := (K.a k hk).2.2 (k ⊔ E) hN hkK
  have hr1 : rank A' = W.rk π := by rw [(hcal.1 {π} A' hA').1, rank_single]
  have hr2 : rank AI = W.rk π * 2 := by rw [hcal.2 A' AI hAI, hr1, index_two B hq hs hsE]
  have hpos : ∀ a : W.C k, 0 < W.rk a := fun a => (L.bas k hk a).1
  have hip : ip A' A' = AI.count π := by rw [L.px2 k (k ⊔ E) hk hN hkK {π} AI A' A' hA' hAI, innerProduct_singleton_eq_count₃]
  have hA0 : A' ≠ 0 := by
    intro h; rw [h] at hr1; simp [rank] at hr1; have := hpos π; omega
  have hm1 : 1 ≤ ip A' A' := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA0
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem ha
    rw [hrest, ip_cons_eq_count_add]; simp only [Multiset.count_cons_self]; omega
  have hm2 : 2 ≤ AI.count π := by
    rw [← hip]
    by_contra hlt
    obtain ⟨π', h'⟩ := eq_singleton_of_multiplicityInner_eq_one hA0 (by omega)
    exact hno π' (h' ▸ hA')
  have hAIeq : AI = π ::ₘ π ::ₘ 0 := by
    have hle : π ::ₘ π ::ₘ (0 : W.I k) ≤ AI := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx : x = π
      · subst hx; simpa using hm2
      · simp [hx]
    obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.1 hle
    have hrD : rank D = 0 := by
      have e : rank (π ::ₘ π ::ₘ (0 : W.I k)) = W.rk π * 2 := by simp [rank]; ring
      have := hr2; rw [hD, rank_add, e] at this; omega
    have : D = 0 := by
      by_contra hD0
      obtain ⟨d, hd'⟩ := Multiset.exists_mem_of_ne_zero hD0
      have : W.rk d ≤ rank D := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hd')
      have := hpos d; omega
    rw [hD, this, add_zero]
  have htχ : IsTemperedAlmostEverywhere₂ ({χ} : W.I k) := (((K.a k hk).1 {χ}).2.2.2.2.2.1 0 fun j z hz => ⟨0, by
    rw [isobaricInfinityType_singleton, hχ.2.1 j] at hz; simp at hz; simp [hz]⟩).1
  obtain ⟨T, hT⟩ := L.ten k hk {χ} {π} htχ
  have hbcT := isBaseChange_quadratic_twist B L K hk hE hq hχ hT hA'
  have hip2 : ip A' A' = ip T AI := L.px2 k (k ⊔ E) hk hN hkK T AI A' A' hbcT hAI
  rw [hAIeq, multiplicityInner_comm T, ip_cons_eq_count_add, ip_cons_eq_count_add] at hip2
  have h0 : ip (0 : W.I k) T = 0 := by simp [ip]
  rw [h0] at hip2
  have hπT : 1 ≤ T.count π := by omega
  have hadj := ((K.a k hk).2.1 {χ} {π} T {π} hT).2.2 Bd T' hd hT'
  rw [multiplicityInner_comm, innerProduct_singleton_eq_count₃, innerProduct_singleton_eq_count₃] at hadj
  exact Multiset.count_pos.1 (by omega)

theorem chi_ne (B : Basic) (L : W.Laws) (hk : Nice k) {q q' : ℕ} {E E' : Fld} (hE : ImSplit q E) (hE' : ImSplit q' E')
    (hq : IsIndexAtMostTwo E) (hq' : IsIndexAtMostTwo E') {χ χ' : W.C k} (hχ : IsQuadraticCharacterForm W k E χ) (hχ' : IsQuadraticCharacterForm W k E' χ') {g : AbsGaloisRat}
    (hg : g ∈ Gal k) (hgE : g ∈ Gal E) (hgE' : g ∉ Gal E') : χ ≠ χ' := by
  rintro rfl
  have hkf := isFiniteOverRat_of_nice hk
  have aux : ∀ (F : Fld) (q₀ : ℕ), ImSplit q₀ F → AEv fun P => ∀ g ∈ Ine P ⊓ Gal k, quadraticCharacterOfField F g = 1 := by
    intro F q₀ hF
    have Kf := (B.gal.1 k F).2.2.1 hkf (finiteDimensional_of_imSplit hF)
    have hgal := (B.gal.1 k F).2.1
    refine almostAll_mono (B.frob (k ⊔ F) Kf).2.1 fun P hP h g hg => ?_
    have := h.1 (Subgroup.mem_inf.1 hg).1
    rw [hgal] at this; simp [quadraticCharacterOfField, (Subgroup.mem_inf.1 this).2]
  have hA : AEv fun P => ∀ f, IsFrob k P f → (quadraticCharacterOfField E f⁻¹ : ℂ) = quadraticCharacterOfField E' f⁻¹ := by
    refine almostAll_mono (almostEvery_and₂ (aux E q hE) (aux E' q' hE')) fun P hP h f hf => ?_
    have e1 := (hχ.2.2 P hP h.1).2 f hf
    have e2 := (hχ'.2.2 P hP h.2).2 f hf
    rw [e1] at e2; exact Multiset.singleton_inj.1 e2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cont : ∀ F : Fld, IsFiniteOverRat F → Continuous fun g : AbsGaloisRat => if g ∈ Gal F then (1 : Ql 2) else -1 := by
    intro F hF
    have ho := (B.gal.2.1 F hF).1
    have hc : IsClopen (Gal F : Set AbsGaloisRat) := ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩
    refine Continuous.if (fun a ha => ?_) continuous_const continuous_const
    exfalso
    have hfr : frontier {x : AbsGaloisRat | x ∈ Gal F} = ∅ := hc.frontier_eq
    rw [hfr] at ha; exact ha
  have key := B.dense 2 k _ _ hkf (cont E (finiteDimensional_of_imSplit hE)).continuousOn (cont E' (finiteDimensional_of_imSplit hE')).continuousOn
    (almostAll_mono hA fun P _ h f hf => by
      have h' := h f hf
      unfold quadraticCharacterOfField at h'
      by_cases h1 : f⁻¹ ∈ Gal E <;> by_cases h2 : f⁻¹ ∈ Gal E' <;> simp [h1, h2] at h' ⊢ <;> norm_num at h') g hg
  simp only [hgE, hgE', if_true, if_false] at key
  have h2 : (2 : Ql 2) = 0 := by linear_combination key
  norm_num at h2

end RegularReciprocity.QuadraticBaseChangeMembers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.QuadraticBaseChangeMembers
open St
open World
open RegularReciprocity.AlmostEverywhereDual
variable {W : World} {k : Fld}

theorem pigeon (B : Basic) (L : W.Laws) (hk : Nice k) {q : ℕ} (hqp : q.Prime) {X : Fld} (hX : IsFiniteOverRat X) (T' : W.I k)
    (hmem : ∀ E, ImSplit q E → IsIndexAtMostTwo E → ∀ g ∈ Gal X ⊓ Gal k, g ∉ Gal E → ∀ χ, IsQuadraticCharacterForm W k E χ → χ ∈ T') : False := by
  have claim : ∀ m : ℕ, ∃ (S : Finset (W.C k)) (Y : Fld), IsFiniteOverRat Y ∧ Gal Y ≤ Gal X ⊓ Gal k ∧ S.card = m ∧
      ∀ χ ∈ S, χ ∈ T' ∧ ∃ (E : Fld) (q' : ℕ), ImSplit q' E ∧ IsIndexAtMostTwo E ∧ Gal Y ≤ Gal E ∧ IsQuadraticCharacterForm W k E χ := by
    intro m
    induction m with
    | zero =>
      have hkf := isFiniteOverRat_of_nice hk
      refine ⟨∅, X ⊔ k, (B.gal.1 X k).2.2.1 hX hkf, ?_, rfl, by simp⟩
      rw [(B.gal.1 X k).2.1]
    | succ m ih =>
      obtain ⟨S, Y, hY, hYle, hcard, hS⟩ := ih
      obtain ⟨E, hE, hq, g, hgY, hgE⟩ := B.quad q Y hqp hY
      obtain ⟨χ, hχ⟩ := chi_ex B L hk hE hq
      have hgXk := hYle hgY
      have hχT : χ ∈ T' := hmem E hE hq g hgXk hgE χ hχ
      have hχS : χ ∉ S := by
        intro h
        obtain ⟨-, E0, q0, hE0, hq0, hY0, hχ0⟩ := hS χ h
        exact chi_ne B L hk hE0 hE hq0 hq hχ0 hχ hgXk.2 (hY0 hgY) hgE rfl
      have hEf := finiteDimensional_of_imSplit hE
      have hgal := (B.gal.1 Y E).2.1
      refine ⟨insert χ S, Y ⊔ E, (B.gal.1 Y E).2.2.1 hY hEf, ?_, ?_, ?_⟩
      · rw [hgal]; exact le_trans inf_le_left hYle
      · rw [Finset.card_insert_of_notMem hχS, hcard]
      · intro χ' h'
        rcases Finset.mem_insert.1 h' with rfl | h'
        · exact ⟨hχT, E, q, hE, hq, by rw [hgal]; exact inf_le_right, hχ⟩
        · obtain ⟨h1, E0, q0, hE0, hq0, hY0, hχ0⟩ := hS χ' h'
          exact ⟨h1, E0, q0, hE0, hq0, by rw [hgal]; exact le_trans inf_le_left hY0, hχ0⟩
  obtain ⟨S, Y, -, -, hcard, hS⟩ := claim (Multiset.card T' + 1)
  have hsub : S ⊆ T'.toFinset := fun χ h => Multiset.mem_toFinset.2 (hS χ h).1
  have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le T')
  omega

theorem quadBC_aux (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) : W.QuadBC := by
  intro k hk π w q X ha hqp hX
  obtain ⟨Bd, hd, -⟩ := ((K.a k hk).1 {π}).2.2.2.2.1
  have htempered : IsTemperedAlmostEverywhere₂ ({π} : W.I k) := (((K.a k hk).1 {π}).2.2.2.2.2.1 w ha).1
  obtain ⟨T', hT'⟩ := L.ten k hk {π} Bd htempered
  by_contra hcon
  refine pigeon B L hk hqp hX T' fun E hE hq g hg hgE χ hχ => ?_
  refine eta_mem B L K hk hE hq hg.2 hgE ha hd hT' hχ fun π' hbc => hcon ?_
  exact ⟨E, π', hE, ⟨g, hg.1, hgE⟩, (nice_sup B hk hE hq).2, hbc⟩

end RegularReciprocity.QuadraticBaseChangeMembers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.QuadraticBaseChangeMembers
open St
open World
open RegularReciprocity.AlmostEverywhereDual

theorem geoAll_aux (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) : W.GeoAll k := by
  intro hgal hgeoC p _ F ι π w n ρ hF ha hreg hrep hss hmt
  have hFd := isFiniteOverRat_of_nice hF
  have crd := ((K.a F hF).1 {π}).1
  obtain ⟨P, hP, h1, h2⟩ := exists_maximal_of_almostEvery B hFd (almostEvery_and₂ hmt crd)
  obtain ⟨f, hf⟩ := ((B.frob F hFd).1 P hP).2.2.2.1
  have hn : W.rk π = n := by
    have e := congrArg Polynomial.natDegree (h1 f hf)
    have em : ((satI ({π} : W.I F) P).map fun z => X - Polynomial.C ((Real.sqrt (qN F P) : ℂ) ^ w * z)) =
        ((satI ({π} : W.I F) P).map (((Real.sqrt (qN F P) : ℂ) ^ w) * ·)).map fun a => X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_map_eq_of_injective ι.symm.injective, em,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, h2.2.1, rank_single] at e
    simpa using e.symm
  obtain ⟨ρ', hrep', hss', hunr', hmt'⟩ := hgal F hF p ι π w n hn ha hreg (fun h => h.elim)
  have cont : ∀ τ : Rep p n, IsRep F τ → ContinuousOn (trc τ) (Gal F) := fun τ hτ =>
    (continuous_id.matrix_trace).comp_continuousOn hτ.2
  have hnpos : 0 < n := hn ▸ (L.bas F hF π).1
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have htr : ∀ g ∈ Gal F, trc ρ' g = trc ρ g := by
    refine B.dense p F (trc ρ') (trc ρ) hFd (cont ρ' hrep') (cont ρ hrep) ?_
    refine almostAll_mono (almostEvery_and₂ hmt hmt') fun P _ h f hf => ?_
    unfold trc
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h.1 f hf, h.2 f hf]
  have hiso := (B.bn p n F ρ' hFd hrep').1 ρ hrep hss' hss htr
  have hunr := ((B.ops p n F ρ' hFd hrep').2.2.2.2.1 ρ hiso).2.2.2.2.2.1 hunr'
  obtain ⟨E, π', hE, -, hC, hbc⟩ := quadBC_aux W B L K F hF π w 2 F ha Nat.prime_two hFd
  have Kf := (B.gal.1 F E).2.2.1 hFd (finiteDimensional_of_imSplit hE)
  have hN : Nice (F ⊔ E) := ((B.cm.2.2.2.2 _ Kf).2.2.1.1 hC).1
  have hle : F ≤ F ⊔ E := le_sup_left
  have hmt2 : FrobeniusSatakeMatch ι {π'} w ρ := (((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} hN hle).1 hbc
  have hinf := L.baseChangeInput F (F ⊔ E) hF hN hle {π} {π'} hbc
  have ha2 : Alg ({π'} : W.I (F ⊔ E)) w := fun j z hz => ha j z (by rwa [hinf j] at hz)
  have hreg2 : Reg ({π'} : W.I (F ⊔ E)) := fun j => by rw [hinf j]; exact hreg j
  have hrk2 : W.rk π' = n := by
    rw [← rank_single, (((K.a F hF).2.2 (F ⊔ E) hN hle).1 {π} {π'} hbc).1, rank_single, hn]
  have hops := (B.ops p n F ρ hFd hrep).2.2.2.2.2 (F ⊔ E) Kf hle
  obtain ⟨μ, hμ, -⟩ := hgeoC p (F ⊔ E) ι π' w n ρ hC hrk2 ha2 hreg2 (fun h => h.elim) hops.1
    ((B.bn p n F ρ hFd hrep).2.2.1 (F ⊔ E) Kf hle hss) (hops.2.2.2.1 hunr) hmt2
  exact ⟨μ, regGeom_iff.2 ⟨H.desc p n k F (F ⊔ E) μ ρ Kf hle hrep (regGeom_iff.1 hμ).1, (regGeom_iff.1 hμ).2⟩⟩

end RegularReciprocity.QuadraticBaseChangeMembers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

theorem World.quadBC (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.QuadBC :=
  QuadraticBaseChangeMembers.quadBC_aux W B L K

theorem World.irrOf (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) : W.IrrOf k :=
  QuadraticBaseChangeMembers.irrOf_aux W B H L K k

theorem World.geoAll (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) : W.GeoAll k :=
  QuadraticBaseChangeMembers.geoAll_aux W B H L K k

end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GaloisAlmostEverywhereTransfer
open St World
theorem almostEverywhere_and₂ {q r : Ideal Zb → Prop} (h : AEv q) (h' : AEv r) : AEv fun P => q P ∧ r P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  exact ⟨B ∪ B', fun P hP hO => ⟨hB P hP fun p hp => hO p (Finset.mem_union_left _ hp),
    hB' P hP fun p hp => hO p (Finset.mem_union_right _ hp)⟩⟩
theorem exists_off (B : Finset ℕ) : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P := by
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  have hpr : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    hpr.isMaximal (by simp [hq.ne_zero])
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)}) (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := (algebraMap ℤ Zb).injective_int (by simpa using hx)
    simp [this])
  refine ⟨P, hP, fun p hp hpr' hpP => ?_⟩
  have h1 : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [← hPq, Ideal.mem_comap]; simpa using hpP
  rw [Ideal.mem_span_singleton] at h1
  have h2 := (Nat.prime_dvd_prime_iff_eq hq hpr').1 (Int.natCast_dvd_natCast.1 h1)
  have h3 : p ≤ B.sup id := Finset.le_sup (f := id) hp
  omega
theorem exists_place_asIdeal_eq_under (F : Fld) [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ v : RamanujanSelberg.Pl F, v.asIdeal = P.under (𝓞 F) := by
  have : (P.under (𝓞 F)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 F), this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩, rfl⟩
theorem place_norm_eq_qN {F : Fld} [NumberField F] {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (h : v.asIdeal = P.under (𝓞 F)) :
    RamanujanSelberg.q v = (qN F P : ℝ) := by
  simp only [RamanujanSelberg.q, qN, ← h, Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem satake_singleton₂ {W : World} {k : Fld} (π : W.C k) (P : Ideal Zb) : satI (W := W) {π} P = W.sat π P := by
  simp [satI]
theorem infinityType_singleton_eq {W : World} {k : Fld} (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType (W := W) {π} j = W.inf π j := by
  simp [isobaricInfinityType]
theorem deg_prod (c : ℂ) (s : Multiset ℂ) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) :
    (((s.map fun z => X - Polynomial.C (c * z)).prod).map ι.symm.toRingHom).natDegree = s.card := by
  rw [Polynomial.natDegree_map, show (s.map fun z => X - Polynomial.C (c * z)) = (s.map (c * ·)).map (fun a => X - Polynomial.C a) by
    rw [Multiset.map_map]; rfl, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
theorem rank_eq_of_matches {W : World} (B : Basic) (L : W.Laws) {F : Fld} (hF : Nice F) {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
    {π : W.C F} {w : ℤ} {ρ : Rep p n} (h : FrobeniusSatakeMatch ι {π} w ρ) : W.rk π = n := by
  obtain ⟨_, _⟩ := id hF
  obtain ⟨B1, hB1⟩ := almostEverywhere_and₂ h (L.bas F hF π).2.1
  obtain ⟨P, hP, hO⟩ := exists_off B1
  obtain ⟨f, hf⟩ := ((B.frob F inferInstance).1 P hP).2.2.2.1
  have e1 := congrArg Polynomial.natDegree ((hB1 P hP hO).1 f hf)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, deg_prod, satake_singleton₂] at e1
  rw [← ((L.bas F hF π).2.2.1 P hP (hB1 P hP hO).2).1, e1]
theorem comparison_aut (W : World) (B : Basic) (L : W.Laws) : W.AutomorphyComparison := by
  intro p n _ F _ ι μ ρ hF hn
  have hN : Nice F := ⟨inferInstance, hF⟩
  constructor
  · rintro ⟨π, w, hm, hw⟩
    have hr := rank_eq_of_matches B L hN hm
    obtain ⟨φ, hc, hs, hi⟩ := L.up F n π hF hr
    refine ⟨φ, (n : ℤ) - 1 - w, hc, fun j => ?_, ?_⟩
    · have e := hi (ι.toRingHom.comp j)
      rw [← infinityType_singleton_eq, hw j] at e
      have e2 : ((μ j).map fun m : ℤ => ((n : ℂ) - 1 - (((n : ℤ) - 1 - w : ℤ) : ℂ)) / 2 - m) =
          (μ j).map fun m : ℤ => (w : ℂ) / 2 - m := by
        congr 1
        funext m
        push_cast
        ring
      rw [e2]
      exact e
    · obtain ⟨B1, hB1⟩ := almostEverywhere_and₂ hm (L.bas F hN π).2.1
      refine ⟨B1, fun P v hP hO hv => ⟨W.sat π P, hs P v hP hv (hB1 P hP hO).2, fun f hf => ?_⟩⟩
      rw [(hB1 P hP hO).1 f hf, satake_singleton₂]
      simp only [heckePoly, place_norm_eq_qN hv, show (n : ℤ) - 1 - ((n : ℤ) - 1 - w) = w by ring]
  · rintro ⟨φ, e, hc, hw, ⟨B1, hB1⟩⟩
    obtain ⟨π, hr, hs, hi⟩ := L.down F n φ hF hn hc
    refine ⟨π, (n : ℤ) - 1 - e, ⟨B1, fun P hP hO f hf => ?_⟩, fun j => ?_⟩
    · obtain ⟨v, hv⟩ := exists_place_asIdeal_eq_under F hP
      obtain ⟨a, ha, hm⟩ := hB1 P v hP hO hv
      rw [hm f hf, satake_singleton₂, (hs P v a hP hv ha).2]
      simp only [heckePoly, place_norm_eq_qN hv]
    · rw [infinityType_singleton_eq, hi (ι.toRingHom.comp j) _ (hw j)]
      congr 1
      funext m
      push_cast
      ring
end RegularReciprocity.GaloisAlmostEverywhereTransfer
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GaloisAlmostEverywhereTransfer
open St World
theorem exists_prime_mem {P : Ideal Zb} (hP : P.IsPrime) : ∀ m : ℕ, m ≠ 0 → (m : Zb) ∈ P →
    ∃ q ∈ m.primeFactors, (q : Zb) ∈ P := by
  intro m
  induction m using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ h => absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) hP.ne_top
  | prime q hq => exact fun _ h => ⟨q, by simp [hq], h⟩
  | mul a b ha hb =>
    intro h0 h
    rw [Nat.primeFactors_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    rcases hP.mem_or_mem (by simpa using h : (a : Zb) * b ∈ P) with h | h
    · obtain ⟨q, x, y⟩ := ha (left_ne_zero_of_mul h0) h
      exact ⟨q, Finset.mem_union_left _ x, y⟩
    · obtain ⟨q, x, y⟩ := hb (right_ne_zero_of_mul h0) h
      exact ⟨q, Finset.mem_union_right _ x, y⟩
theorem good_set {F : Fld} [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : HasSatakeAlmostEverywhere φ) : ∃ B : Finset ℕ, ∀ (P : Ideal Zb)
    (v : RamanujanSelberg.Pl F), P.IsMaximal → Off B P → v.asIdeal = P.under (𝓞 F) → ∃ a, RamanujanSelberg.Sat v φ a := by
  classical
  have hf : {v : RamanujanSelberg.Pl F | ¬ ∃ a, RamanujanSelberg.Sat v φ a}.Finite := h
  refine ⟨hf.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun P v hP hB hv => ?_⟩
  by_contra hn
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ P.under (𝓞 F) := hv ▸ Ideal.absNorm_mem _
  obtain ⟨q, x, y⟩ := exists_prime_mem hP.isPrime (Ideal.absNorm v.asIdeal)
    (fun h0 => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
    (by simpa [Ideal.mem_comap] using h1)
  exact hB q (Finset.mem_biUnion.2 ⟨v, hf.mem_toFinset.2 hn, x⟩) (Nat.prime_of_mem_primeFactors x) y
theorem comparison_ra1 (W : World) (L : W.Laws) (F : Fld) [NumberField F] (hF : IsTotallyRealOrCM F) (f : RamanujanSelberg.Form F) (e : ℤ)
    (hr : UnitaryTraceFormula.RegAlgTw f e) (hs : HasSatakeAlmostEverywhere f.φ) : ∃ π : W.C F, W.rk π = f.n ∧
    Alg {π} ((f.n : ℤ) - 1 - e) ∧ Reg {π} ∧ ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ),
      (∀ ρ : Rep p f.n, AttachedAlmostEverywhere ι f.φ e ρ ↔ FrobeniusSatakeMatch ι {π} ((f.n : ℤ) - 1 - e) ρ) ∧
      ∀ μ, Wt ι f.φ e μ ↔ WtI ι {π} ((f.n : ℤ) - 1 - e) μ := by
  obtain ⟨π, hrk, hsa, hin⟩ := L.down F f.n f.φ hF f.pos f.cusp
  obtain ⟨B2, hB2⟩ := good_set hs
  refine ⟨π, hrk, fun j z hz => ?_, fun j => ?_, fun p _ ι => ⟨fun ρ => ⟨?_, ?_⟩, fun μ => ⟨?_, ?_⟩⟩⟩
  · rw [infinityType_singleton_eq] at hz
    obtain ⟨l, hl, -, hm⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl] at hz
    obtain ⟨m, hm⟩ := hm z hz
    exact ⟨-m, by push_cast; linear_combination hm⟩
  · rw [infinityType_singleton_eq]
    obtain ⟨l, hl, hnd, -⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl]
    exact hnd
  · rintro ⟨B1, hB1⟩
    refine ⟨B1, fun P hP hO f' hf => ?_⟩
    obtain ⟨v, hv⟩ := exists_place_asIdeal_eq_under F hP
    obtain ⟨a, ha, hm⟩ := hB1 P v hP hO hv
    rw [hm f' hf, satake_singleton₂, (hsa P v a hP hv ha).2]
    simp only [heckePoly, place_norm_eq_qN hv]
  · rintro ⟨B1, hB1⟩
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ?_⟩
    obtain ⟨a, ha⟩ := hB2 P v hP (fun q hq => hO q (Finset.mem_union_right _ hq)) hv
    refine ⟨a, ha, fun f' hf => ?_⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f' hf, satake_singleton₂, (hsa P v a hP hv ha).2]
    simp only [heckePoly, place_norm_eq_qN hv]
  · intro hw j
    rw [infinityType_singleton_eq, hin _ _ (hw j)]
    congr 1
    funext m
    push_cast
    ring
  · intro hw j
    obtain ⟨l, hl, -, -⟩ := hr ((ι.toRingHom.comp j).comp (algebraMap F Qb))
    have h2 := hw j
    rw [infinityType_singleton_eq, hin _ l hl] at h2
    rw [h2] at hl
    have e2 : ((μ j).map fun m : ℤ => (((f.n : ℤ) - 1 - e : ℤ) : ℂ) / 2 - m) =
        (μ j).map fun m : ℤ => ((f.n : ℂ) - 1 - e) / 2 - m := by
      congr 1
      funext m
      push_cast
      ring
    rw [e2] at hl
    exact hl
end RegularReciprocity.GaloisAlmostEverywhereTransfer
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.GaloisAlmostEverywhereTransfer
open St World
theorem ext_emb (F : Fld) (τ : F →+* ℂ) : ∃ j : Qb →+* ℂ, j.comp (algebraMap F Qb) = τ := by
  letI : Algebra F ℂ := τ.toAlgebra
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let g : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.comp_algebraMap⟩
theorem satake_almostEverywhere_of_spherical {W : World} {F : Fld} [NumberField F] {n : ℕ} {π : W.C F} {φ : RamanujanSelberg.G F n → ℂ}
    (hsph : AEv (W.sph π)) (hs : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → v.asIdeal = P.under (𝓞 F) → W.sph π P →
      RamanujanSelberg.Sat v φ (W.sat π P)) : HasSatakeAlmostEverywhere φ := by
  classical
  obtain ⟨B, hB⟩ := hsph
  refine Filter.eventually_cofinite.2 (Set.Finite.subset ((B.filter Nat.Prime).finite_toSet.biUnion
    fun q _ => Ideal.finite_factors (I := Ideal.span {((q : ℕ) : 𝓞 F)}) ?_) ?_)
  · intro h0
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h0
    have hq : q.Prime := (Finset.mem_filter.1 ‹_›).2
    exact hq.ne_zero (by exact_mod_cast h0)
  · intro v hv
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) Zb) (by simpa using hx)
      simp [this])
    by_cases hO : Off B P
    · exact absurd ⟨_, hs P v hP hPv.symm (hB P hP hO)⟩ hv
    · simp only [Off, not_forall] at hO
      obtain ⟨q, hqB, hq, hqP⟩ := hO
      refine Set.mem_biUnion (x := q) (Finset.mem_filter.2 ⟨hqB, hq⟩) ?_
      show v.asIdeal ∣ _
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff, ← hPv, SetLike.mem_coe, Ideal.mem_comap]
      simpa using hqP
theorem l3_to_gal (W : World) (L : W.Laws) (h : GaloisRepExistsAlmostEverywhere) : W.GaloisRepOfForms False := by
  intro k hk p _ ι π w n hrk ha hreg _
  obtain ⟨_, hkF⟩ := id hk
  have hpos : 0 < n := hrk ▸ (L.bas k hk π).1
  obtain ⟨φ, hc, hs, hi⟩ := L.up k n π hkF hrk
  let f : RamanujanSelberg.Form k := ⟨n, hpos, φ, hc⟩
  have hsat : HasSatakeAlmostEverywhere φ := satake_almostEverywhere_of_spherical (L.bas k hk π).2.1 hs
  have hreg' : UnitaryTraceFormula.RegAlgTw f ((n : ℤ) - 1 - w) := by
    intro τ
    obtain ⟨j, rfl⟩ := ext_emb k τ
    refine ⟨W.inf π j, hi j, ?_, fun z hz => ?_⟩
    · have := hreg j
      rwa [infinityType_singleton_eq] at this
    · obtain ⟨m, hm⟩ := ha j z (by rwa [infinityType_singleton_eq])
      exact ⟨-m, by rw [hm]; push_cast; ring⟩
  obtain ⟨ρ, h1, h2, h3, ⟨B1, hB1⟩⟩ := h p k ι f ((n : ℤ) - 1 - w) hkF hreg' hsat
  obtain ⟨π', -, hs', -⟩ := L.down k n φ hkF hpos hc
  obtain ⟨B2, hB2⟩ := (L.bas k hk π).2.1
  refine ⟨ρ, h1, h2, h3, B1 ∪ B2, fun P hP hO f' hf => ?_⟩
  obtain ⟨v, hv⟩ := exists_place_asIdeal_eq_under k hP
  obtain ⟨a, ha', hm⟩ := hB1 P v hP (fun q hq => hO q (Finset.mem_union_left _ hq)) hv
  have hsp := hB2 P hP (fun q hq => hO q (Finset.mem_union_right _ hq))
  have e1 := (hs' P v a hP hv ha').2
  have e2 := (hs' P v _ hP hv (hs P v hP hv hsp)).2
  rw [hm f' hf, satake_singleton₂, ← e2, e1]
  simp only [heckePoly, place_norm_eq_qN hv, f, show (n : ℤ) - 1 - ((n : ℤ) - 1 - w) = w by ring]
theorem gal_to_l3 (W : World) (L : W.Laws) (h : W.GaloisRepOfForms False) : GaloisRepExistsAlmostEverywhere := by
  intro p _ F _ ι f e hF hr hs
  obtain ⟨π, hrk, ha, hreg, hx⟩ := comparison_ra1 W L F hF f e hr hs
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h F ⟨inferInstance, hF⟩ p ι π _ f.n hrk ha hreg (fun x => x.elim)
  exact ⟨ρ, h1, h2, h3, ((hx p ι).1 ρ).2 h4⟩
theorem regularAlgebraicComparison_of_laws (W : World) (L : W.Laws) : W.RegularAlgebraicComparison := fun F _ hF =>
  ⟨fun f e hr hs => comparison_ra1 W L F hF f e hr hs, ⟨l3_to_gal W L, gal_to_l3 W L⟩⟩
end RegularReciprocity.GaloisAlmostEverywhereTransfer
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.World
theorem brAut (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.AutomorphyComparison := RegularReciprocity.GaloisAlmostEverywhereTransfer.comparison_aut W B L
theorem regularAlgebraicComparison_of_laws_calc (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.RegularAlgebraicComparison := RegularReciprocity.GaloisAlmostEverywhereTransfer.regularAlgebraicComparison_of_laws W L
end RegularReciprocity.World
end
end
section
namespace RegularReciprocity.World
variable {W : World}
theorem calcOf (B : Basic) (L : W.Laws) : W.Calc :=
  have a := rankFunctorialityLaw_of_laws W B L
  have m := matchingUnderOperations_of_rankFunctoriality W B L a
  ⟨a, m, calS_of_rankFunctoriality W B L a, mackeyLaw_of_rankFunctoriality W B L a, twistPreservesAutomorphy_of W B L a m⟩
theorem redOf (B : Basic) (H : Hodge) (L : W.Laws) : W.Red :=
  have K := calcOf B L
  have c := cusp W B H L K
  have pn := pin W B H L K
  have y := cycStep W B H L K pn
  have t := twoStep W B H L K c pn
  ⟨c, pn, y, abDesc W B H L K y, t, desc W B H L K t, indUp W B H L K, uninducingProperty_of W B H L K c, unTen W B L K c⟩
theorem skelOf (B : Basic) (H : Hodge) (L : W.Laws) (U : Uniq) : W.Skel :=
  have K := calcOf B L
  have R := redOf B H L
  have u := clsUp B
  ⟨redInf W B H L K R u, redOdd W B H L K R u, redCls W B H L K R u, redAll W B H L K R u, redInd W B H L K R,
    irrOf W B H L K, geoAll W B H L K, u, brAut W B H L K, regularAlgebraicComparison_of_laws_calc W B H L K, U⟩
end RegularReciprocity.World
end
section
open scoped NumberField Classical Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open St World

def RankTwoDeterminantInput (W : World) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ),
  IsTotallyReal F → W.rk π = 2 → Alg {π} w → Reg {π} → ∃ ν : AbsGaloisRat → Ql p, ContinuousOn ν (Gal F) ∧
    (AEv fun P => ∀ f, IsFrob F P f → ι (ν f⁻¹) = (satI {π} P).prod) ∧ ∀ c, IsComplexConjugationElement c → ν c = (-1) ^ (w + 1)

theorem eps_inv' {p : ℕ} [Fact p.Prime] (a : AbsGaloisRat) : eps p a⁻¹ = (eps p a)⁻¹ := by
  have h1 : eps p 1 = 1 := by
    have := QuadraticExtensionGalois.eps_mul' p 1 1
    rw [mul_one] at this
    exact (mul_eq_left₀ (QuadraticExtensionGalois.eps_ne p 1)).1 this.symm
  have := QuadraticExtensionGalois.eps_mul' p a⁻¹ a
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem det_eq_of_charpoly_eq {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Matrix (Fin 2) (Fin 2) (Ql p)) (s : Multiset ℂ) (t : ℂ)
    (h : M.charpoly = ((s.map fun z => X - Polynomial.C (t * z)).prod).map ι.symm.toRingHom) :
    ι M.det = t ^ 2 * s.prod := by
  have e1 : (s.map fun z => X - Polynomial.C (t * z)) = (s.map (t * ·)).map fun a => X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [e1] at h
  have hc : (s.map (t * ·)).card = 2 := by
    have := M.charpoly_natDegree_eq_dim
    rw [h, natDegree_map, natDegree_multiset_prod_X_sub_C_eq_card] at this
    simpa using this
  have hs : s.card = 2 := by simpa using hc
  rw [Matrix.det_eq_sign_charpoly_coeff, h, coeff_map, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub]
  rw [Multiset.prod_map_neg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
  simp [hs]

theorem sq_zpow (q : ℕ) (w : ℤ) : ((Real.sqrt q : ℂ) ^ w) ^ 2 = (q : ℂ) ^ w := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  congr 1
  rw [zpow_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp

theorem autDet_of {W : World} (B : Basic) (L : W.Laws) (K : W.Calc) (hD : RankTwoDeterminantInput W) : AutDet := by
  intro k p _ F _ ι μ ρ φ e hT hG hc hw ha
  have nF : Nice F := ⟨inferInstance, Or.inl hT⟩
  obtain ⟨π, w, hmt, hwt⟩ := (GaloisAlmostEverywhereTransfer.comparison_aut W B L p 2 F ι μ ρ (Or.inl hT) two_pos).2 ⟨φ, e, hc, hw, ha⟩
  have hrk : W.rk π = 2 := by
    have := ((K.m F nF p ι 2 {π} w ρ hG.rep hG.unr).2 hmt).1
    rwa [AlmostEverywhereDual.rank_single] at this
  have hj : ∀ j : Qb →+* ℂ, ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := fun j => by
    ext x; simp
  have hal : Alg {π} w := fun j z hz => by
    have h1 := hwt (ι.symm.toRingHom.comp j)
    rw [hj] at h1
    rw [h1] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, rfl⟩
  have hre : Reg {π} := fun j => by
    have h1 := hwt (ι.symm.toRingHom.comp j)
    rw [hj] at h1
    rw [h1]
    refine Multiset.Nodup.map (fun a b hab => ?_) (hG.reg _).1
    have : (a : ℂ) = b := by linear_combination -hab
    exact_mod_cast this
  obtain ⟨ν, hνc, hνf, hνcc⟩ := hD p F ι π w hT hrk hal hre
  refine ⟨fun g => ν g * eps p g ^ (-w), hνc.mul (((QuadraticExtensionGalois.eps_cont p).zpow₀ (-w)
    fun g => Or.inl (QuadraticExtensionGalois.eps_ne p g)).continuousOn), ?_, fun c hc => ?_⟩
  · obtain ⟨B1, h1⟩ := hmt
    obtain ⟨B2, h2⟩ := hνf
    refine ⟨B1 ∪ B2 ∪ {p}, fun P hP hO f hf => ?_⟩
    have hp : (p : Zb) ∉ P := hO p (by simp) Fact.out
    have m1 := h1 P hP (fun q hq => hO q (by simp [hq])) f hf
    have m2 := h2 P hP (fun q hq => hO q (by simp [hq])) f hf
    refine ι.injective ?_
    rw [det_eq_of_charpoly_eq ι _ _ _ m1, map_mul, m2, map_zpow₀, eps_inv', map_inv₀,
      AlmostEverywherePowerSumMatching.eps_frob B inferInstance hP hp hf, map_natCast, sq_zpow, inv_zpow', neg_neg, mul_comm]
  · show ν c * eps p c ^ (-w) = -1
    rw [QuadraticExtensionGalois.eps_cc p hc, hνcc c hc, ← zpow_add₀ (by norm_num)]
    simp

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped Matrix
open DworkFamily.St
noncomputable section
namespace RegularReciprocity.PolarisationSign
open RegularReciprocity.St

variable {p n : ℕ} [Fact p.Prime]

theorem untwist {F1 : Fld} {ρ : Rep p n} {θ : AbsGaloisRat → (Ql p)ˣ} {χ0 e : AbsGaloisRat → Ql p} {c : AbsGaloisRat} (X' : GL (Fin n) (Ql p))
    (hX' : ∀ g ∈ Gal F1, (twRep θ ρ g).valᵀ * X'.val * (twRep θ ρ (c * g * c)).val = e g • X'.val)
    (hθ : ∀ g ∈ Gal F1, (θ g : Ql p) * θ (c * g * c) * χ0 g = e g) :
    ∀ g ∈ Gal F1, (ρ g).valᵀ * X'.val * (ρ (c * g * c)).val = χ0 g • X'.val := by
  intro g hg
  have h := hX' g hg
  rw [CyclotomicIrreducibleReduction.tw_val, CyclotomicIrreducibleReduction.tw_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← hθ g hg, mul_smul] at h
  have hne : (θ g : Ql p) * θ (c * g * c) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  apply smul_right_injective _ hne
  simp only [mul_smul] at h ⊢
  exact h

theorem sign_final {F F1 : Fld} {ρ : Rep p n} {θ : AbsGaloisRat → (Ql p)ˣ} {χ0 : AbsGaloisRat → Ql p} {c : AbsGaloisRat} (hn : 0 < n)
    (hG : Gal F1 ≤ Gal F) (hi : Irr F1 ρ) (hc : ∀ g ∈ Gal F1, c * g * c ∈ Gal F1) (hcc : c * c = 1) (hC : IsComplexConjugationElement c)
    (X : GL (Fin n) (Ql p)) (hX : ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ0 g • X.val)
    (hP : IsSymmetricPairingPolarised F1 (twRep θ ρ))
    (hθ : ∀ g ∈ Gal F1, (θ g : Ql p) * θ (c * g * c) * χ0 g = (eps p g)⁻¹ ^ (n - 1)) : X.valᵀ = X.val := by
  obtain ⟨X', hs, hX'⟩ := hP c hC
  exact sym_of_pair hn hi hc hcc X X' (fun g hg => hX g (hG hg)) (untwist X' hX' hθ) hs

end RegularReciprocity.PolarisationSign
end
end
