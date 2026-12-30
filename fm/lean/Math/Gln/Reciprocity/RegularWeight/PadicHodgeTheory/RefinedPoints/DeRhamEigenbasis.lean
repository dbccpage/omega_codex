import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.LinearFormsSeparate
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
section

open scoped Matrix
open PadicHodge Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgeTwistEigenbasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev deRhamEmbeddingInvTwist (δ : Γ p) : Qp p →+* BdRPlus p := (G.fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom

theorem zpowSum {ι G : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]

theorem wedge_twist_eigenbasis (hC : CompoundMatrixLaws) {E : PadicCoeffField p} {m : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ)
    (δ : Γ p) (w : Fin m → ℤ) (e : ℤ) (h1 : PhiModuleTheory.T.DBs (toL ρ) δ w) (h2 : PhiModuleTheory.T.DBs (chL η) δ ![e]) :
    ∃ (U : Subgroup (Γ p)) (M : GL (Sub m i) (BdRPlus p)), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U,
      (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map
        (fun x => G.fD p (δ⁻¹ x)) * M.val.map (σDp g) *
        diagonal (fun s : Sub m i => G.fD p ((epsL g ^ (∑ l ∈ s.1, w l - e) : (Qp p)ˣ) : Qp p)) = M.val := by
  obtain ⟨U1, M1, hU1, hM1⟩ := h1
  obtain ⟨U2, M2, hU2, hM2⟩ := h2
  set κ := deRhamEmbeddingInvTwist (p := p) δ
  set m2 := M2.val 0 0
  set m2' := M2⁻¹.val 0 0
  have hm : m2 * m2' = 1 := by
    have := congrFun (congrFun M2.mul_inv 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at this
    exact this
  let M : GL (Sub m i) (BdRPlus p) := ⟨m2' • cmp i M1.val, m2 • cmp i M1⁻¹.val, by
      rw [smul_mul_smul_comm, ← hC.mul, M1.mul_inv, hC.one, mul_comm, hm, one_smul], by
      rw [smul_mul_smul_comm, ← hC.mul, M1.inv_mul, hC.one, hm, one_smul]⟩
  refine ⟨U1 ⊓ U2, M, hU1.inter hU2, fun g hg => ?_⟩
  set σ := σDp (p := p) g
  set r : (Qp p)ˣ := Units.map (OE E).val.toMonoidHom (η g)
  have h2g : κ (r : Qp p) * σ m2 * G.fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) = m2 := by
    have := congrFun (congrFun (hM2 g hg.2) 0) 0
    simpa [Matrix.mul_apply, chL, dgL, κ, r, m2] using this
  have h1g : (cmp i (toL ρ g).val).map κ * (cmp i M1.val).map σ *
      diagonal (fun s : Sub m i => G.fD p ((epsL g ^ (∑ l ∈ s.1, w l) : (Qp p)ˣ) : Qp p)) = cmp i M1.val := by
    have h0 := hM1 g hg.1
    rw [show ((toL ρ g).val.map fun x => G.fD p (δ⁻¹ x)) = (toL ρ g).val.map κ from rfl] at h0
    have := congrArg (cmp i) h0
    rw [hC.mul, hC.mul, hC.diag, hC.map _ _ κ, hC.map _ _ σ] at this
    convert this using 3
    funext s
    rw [zpowSum, Units.coe_prod, map_prod]
  set a := κ ((r⁻¹ : (Qp p)ˣ) : Qp p)
  set d := G.fD p ((epsL g ^ (-e) : (Qp p)ˣ) : Qp p)
  have hW : (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map
      (fun x => G.fD p (δ⁻¹ x)) = a • (cmp i (toL ρ g).val).map κ := by
    ext s u
    simp only [twistedExteriorPower₂, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact map_mul κ _ _
  have hMσ : M.val.map σ = σ m2' • (cmp i M1.val).map σ := by
    ext s u
    simp only [M, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact map_mul σ _ _
  have hD : diagonal (fun s : Sub m i => G.fD p ((epsL g ^ (∑ l ∈ s.1, w l - e) : (Qp p)ˣ) : Qp p)) =
      d • diagonal (fun s : Sub m i => G.fD p ((epsL g ^ (∑ l ∈ s.1, w l) : (Qp p)ˣ) : Qp p)) := by
    rw [← diagonal_smul]
    congr 1
    funext s
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← Units.val_mul, ← _root_.zpow_add, sub_eq_add_neg, add_comm]
  have hc : a * σ m2' * d = m2' := by
    have e1 : a * κ (r : Qp p) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have e2 : σ m2 * σ m2' = 1 := by rw [← map_mul, hm, map_one]
    have e3 : d * G.fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
    calc a * σ m2' * d = a * σ m2' * d * (m2 * m2') := by rw [hm, mul_one]
      _ = a * σ m2' * d * ((κ (r : Qp p) * σ m2 * G.fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p)) * m2') := by rw [h2g]
      _ = (a * κ (r : Qp p)) * (σ m2 * σ m2') * (d * G.fD p ((epsL g ^ e : (Qp p)ˣ) : Qp p)) * m2' := by ring
      _ = m2' := by rw [e1, e2, e3, one_mul, one_mul, one_mul]
  rw [hW, hMσ, hD]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h1g]
  change _ = m2' • cmp i M1.val
  congr 1
  linear_combination hc

end
end WedgeTwistEigenbasis
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace InitialSegmentCompound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def initialSegment (m i : ℕ) (hi : i ≤ m) : Sub m i :=
  ⟨Finset.univ.filter fun l : Fin m => l.val < i, by
    rw [Fin.card_filter_val_lt]; omega⟩

theorem mem_initialSegment_iff₂ {m i : ℕ} (hi : i ≤ m) (l : Fin m) : l ∈ (initialSegment m i hi).1 ↔ l.val < i := by
  simp [initialSegment]

abbrev frobeniusPowAlgHom (f : ℕ) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) (φB (p := p)) ^ f

theorem coe_frobeniusPowAlgHom (f : ℕ) : ⇑(frobeniusPowAlgHom (p := p) f) = (⇑(coeffTensorMap (Qp p) (φB (p := p))))^[f] :=
  AlgHom.coe_pow _ _

theorem exists_character_period {E : PadicCoeffField p} (H : Subgroup (Γ p)) (f : ℕ) (η : Γ p → (OE E)ˣ) (c : Qp p)
    (hη : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1) c)) : ∃ e e' : EichlerShimuraIwahori.BQ p, e * e' = 1 ∧
    (∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((Units.map (OE E).val.toMonoidHom (η g) : (Qp p)ˣ) : Qp p) *
      algClosureTensorMap (σB g) e = e) ∧ frobeniusPowAlgHom f e = e * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c := by
  obtain ⟨W, hW, hφ⟩ := hη
  refine ⟨W.val 0 0, W⁻¹.val 0 0, ?_, fun g hg => ?_, ?_⟩
  · have := congrFun (congrFun W.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  · have := congrFun (congrFun (hW g hg) 0) 0
    simpa [act, chL, dgL, Matrix.mul_apply] using this
  · have := congrFun (congrFun hφ 0) 0
    rw [coe_frobeniusPowAlgHom]
    simpa [Matrix.mul_apply] using this

theorem compound_initialSegment_of_blockTriangular (hC : CompoundMatrixLaws) {m i : ℕ} (hi : i ≤ m) (A₀ : Matrix (Fin m) (Fin m) (Qp p))
    (hT : A₀.BlockTriangular id) (s : Sub m i) :
    cmp i A₀ s (initialSegment m i hi) = if s = initialSegment m i hi then ∏ l : Fin m, (if l.val < i then A₀ l l else 1) else 0 := by
  rw [hC.tri _ _ _ _ _ _ hT fun a ha b hb => by rw [mem_initialSegment_iff₂] at ha ⊢; omega]
  congr 1
  rw [← Finset.prod_filter]
  rfl

theorem cmp_inv (hC : CompoundMatrixLaws) {R : Type} [CommRing R] {m : ℕ} (i : ℕ) (W : GL (Fin m) R) :
    cmp i W⁻¹.val * cmp i W.val = 1 := by
  rw [← hC.mul, W.inv_mul, hC.one]

theorem cmp_mapA (hC : CompoundMatrixLaws) {m : ℕ} (i : ℕ) (g : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (M : Matrix (Fin m) (Fin m) (EichlerShimuraIwahori.BQ p)) :
    cmp i (M.map g) = (cmp i M).map g :=
  hC.map _ _ (g : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p) m i M

theorem exists_invariant_frobenius_fixed_wedge_vector (hC : CompoundMatrixLaws) {E : PadicCoeffField p} (H : Subgroup (Γ p)) {m f i : ℕ} (ρ : Γ p → GL (Fin m) (OE E))
    (η : Γ p → (OE E)ˣ) (A₀ : Matrix (Fin m) (Fin m) (Qp p)) (hT : A₀.BlockTriangular id) (hi : i ≤ m)
    (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀)
    (hη : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then A₀ l l else 1))) :
    ∃ v : Sub m i → EichlerShimuraIwahori.BQ p, v ≠ 0 ∧
      (∀ g ∈ H, (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map
        (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (fun s => algClosureTensorMap (σB g) (v s)) = v) ∧
      (fun s => (coeffTensorMap (Qp p) (φB (p := p)))^[f] (v s)) = v := by
  obtain ⟨e, e', he, hηg, hηφ⟩ := exists_character_period H f η _ hη
  obtain ⟨W, hW, hφ⟩ := hF
  set c := ∏ l : Fin m, (if l.val < i then A₀ l l else 1)
  set u := initialSegment m i hi
  set C := cmp i W.val
  have hφC : C.map (frobeniusPowAlgHom f) = C * (cmp i A₀).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
    rw [← cmp_mapA hC, coe_frobeniusPowAlgHom, hφ, hC.mul, hC.map _ _ (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))]
  have hcol : ∀ s, frobeniusPowAlgHom f (C s u) = C s u * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c := by
    intro s
    have := congrFun (congrFun hφC s) u
    rw [Matrix.map_apply] at this
    rw [this, Matrix.mul_apply, Finset.sum_eq_single u]
    · simp [compound_initialSegment_of_blockTriangular hC hi A₀ hT, u, c]
    · intro b _ hb; simp [compound_initialSegment_of_blockTriangular hC hi A₀ hT, u, hb]
    · simp
  have he'φ : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * frobeniusPowAlgHom f e' = e' := by
    have h1 : frobeniusPowAlgHom f e * frobeniusPowAlgHom f e' = 1 := by rw [← map_mul, he, map_one]
    rw [hηφ] at h1
    calc algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * frobeniusPowAlgHom f e' = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * frobeniusPowAlgHom f e' * (e * e') := by
          rw [he, mul_one]
      _ = (e * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * frobeniusPowAlgHom f e') * e' := by ring
      _ = e' := by rw [h1, one_mul]
  refine ⟨fun s => C s u * e', ?_, ?_, ?_⟩
  · intro h0
    have hz : ∀ s, C s u = 0 := fun s => by
      have := congrFun h0 s
      simp only [Pi.zero_apply] at this
      calc C s u = C s u * e' * e := by rw [mul_assoc, mul_comm e' e, he, mul_one]
        _ = 0 := by rw [this, zero_mul]
    have h1 := congrFun (congrFun (cmp_inv hC i W) u) u
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have := PadicHodge.V.nontrivial_tens (p := p).1
    have h2 : ∑ j, cmp i W⁻¹.val u j * cmp i W.val j u = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [show cmp i W.val j u = 0 from hz j, mul_zero]
    rw [h2] at h1
    exact zero_ne_one h1
  · intro g hg
    set a := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    set σ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := algClosureTensorMap (σB g)
    set r : (Qp p)ˣ := Units.map (OE E).val.toMonoidHom (η g)
    have hI : (cmp i (toL ρ g).val).map a * C.map σ = C := by
      have := hW g hg
      unfold act at this
      rw [← hC.map _ _ a, ← cmp_mapA hC i σ, ← hC.mul, this]
    have hr : a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = e' := by
      have h1 : σ e * σ e' = 1 := by rw [← map_mul, he, map_one]
      have h2 : a ((r⁻¹ : (Qp p)ˣ) : Qp p) * a (r : Qp p) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
      have h3 := hηg g hg
      calc a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * (e * e') := by rw [he, mul_one]
        _ = a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * ((a (r : Qp p) * σ e) * e') := by rw [h3]
        _ = (a ((r⁻¹ : (Qp p)ˣ) : Qp p) * a (r : Qp p)) * (σ e * σ e') * e' := by ring
        _ = e' := by rw [h1, h2, one_mul, one_mul]
    funext s
    have hs := congrFun (congrFun hI s) u
    rw [Matrix.mul_apply] at hs
    simp only [Matrix.map_apply] at hs
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul, map_mul]
    calc ∑ x, a ((r⁻¹ : (Qp p)ˣ) : Qp p) * a (cmp i (toL ρ g).val s x) * (σ (C x u) * σ e')
        = a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * ∑ x, a (cmp i (toL ρ g).val s x) * σ (C x u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = C s u * e' := by rw [hs, hr, mul_comm]
  · funext s
    rw [← coe_frobeniusPowAlgHom, map_mul, hcol, mul_assoc, he'φ]

end
end InitialSegmentCompound
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace WedgeTwistCrystalline
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem integralCharacterRep_val {E : PadicCoeffField p} (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (chL η g).val 0 0 = ((η g : OE E) : Qp p) := by
  simp [chL, dgL]

theorem crystalline_character_mul₂ {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} (h : Crys H (chL η)) :
    ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b := by
  intro a ha b hb
  have e := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (h.1.2.1 a ha b hb)
  simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, integralCharacterRep_val] at e
  ext
  simpa using e

theorem crystalline_character_one {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} (h : Crys H (chL η)) : η 1 = 1 := by
  have e := crystalline_character_mul₂ h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem crystalline_character_padic_continuous {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} (h : Crys H (chL η)) (k : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → (p : OE E) ^ k ∣ ((η g : OE E) - 1) := by
  have hc : ContinuousOn (fun g => ((η g : OE E) : Qp p)) H := by
    have e : (fun g => ((η g : OE E) : Qp p)) = fun g => (chL η g).val 0 0 := by
      funext g; rw [integralCharacterRep_val]
    rw [e]
    exact (continuous_id.matrix_elem 0 0).comp_continuousOn h.1.2.2
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : (0 : ℝ) < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  have ha := hc.continuousAt (h.1.1.mem_nhds H.one_mem)
  have hs : (fun g => ((η g : OE E) : Qp p)) ⁻¹' Metric.ball 1 (‖(p : Qp p)‖ ^ k) ∈ nhds (1 : Γ p) := by
    apply ha.preimage_mem_nhds
    rw [crystalline_character_one h]
    simpa using Metric.ball_mem_nhds (1 : Qp p) hr
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hs
  refine ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen, fun g hg _ => ?_⟩
  have hd := hFs hg
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hd
  set d : OE E := (η g : OE E) - 1 with hd0
  have hdq : ((d : OE E) : Qp p) = ((η g : OE E) : Qp p) - 1 := by simp [d]
  have hpE : (p : Qp p) ^ k ∈ E := pow_mem (natCast_mem E p) k
  have hpk : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ hp
  refine ⟨⟨(d : Qp p) / (p : Qp p) ^ k, show _ ∈ E ∧ _ from ⟨div_mem d.2.1 hpE, ?_⟩⟩, ?_⟩
  · rw [norm_div, norm_pow, hdq]
    exact ((div_lt_one hr).2 hd).le
  · apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    field_simp
    norm_cast

theorem crystalline_character_continuousOn {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (OE E)ˣ} (h : Crys H (chL η)) :
    ContinuousOn (fun g => ((η g : OE E) : Qp p)) H := by
  have e : (fun g => ((η g : OE E) : Qp p)) = fun g => (chL η g).val 0 0 := by
    funext g; rw [integralCharacterRep_val]
  rw [e]
  exact (continuous_id.matrix_elem 0 0).comp_continuousOn h.1.2.2

theorem isContinuousRep_wedgeTwist_of_crystalline {E : PadicCoeffField p} {H : Subgroup (Γ p)} {m : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E))
    (η : Γ p → (OE E)ˣ) (hρ : Rp H (fun h => (ρ h).val)) (hη : Crys H (chL η)) :
    Rp H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) where
  op := hρ.op
  one := WedgeDualCongruence.wedgeTwist_one i _ η hρ.one (crystalline_character_one hη)
  mul := WedgeDualCongruence.wdg_map_mul_on_subgroup H i _ η hρ.mul (crystalline_character_mul₂ hη)
  cts k := by
    obtain ⟨U1, hU1, h1⟩ := hρ.cts k
    obtain ⟨U2, hU2, h2⟩ := crystalline_character_padic_continuous hη k
    refine ⟨U1 ⊓ U2, hU1.inter hU2, fun g hg gH a b => ?_⟩
    have hg' := Subgroup.mem_inf.1 hg
    exact Ideal.mem_span_singleton.1 (WedgeDualCongruence.wdg_sub_one_mem_ideal (Ideal.span {(p : OE E) ^ k}) i _ η g
      (fun a b => Ideal.mem_span_singleton.2 (h1 g hg'.1 gH a b)) (Ideal.mem_span_singleton.2 (h2 g hg'.2 gH)) a b)

theorem isContinuousRep_reindex {A : Type} [CommRing A] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} (e : ι ≃ κ) (h : Rp H V) :
    Rp H (fun g => Matrix.reindex e e (V g)) where
  op := h.op
  one := by rw [h.one]; simp
  mul a ha b hb := by
    simp only [Matrix.reindex_apply]
    rw [h.mul a ha b hb, Matrix.submatrix_mul_equiv]
  cts k := (h.cts k).imp fun U hU => ⟨hU.1, fun g hg gH a b => by
    have := hU.2 g hg gH (e.symm a) (e.symm b)
    simpa [Matrix.reindex_apply, Matrix.sub_apply, Matrix.one_apply] using this⟩

theorem reindex_map_mul_reindex_map {R S T : Type} [CommRing S] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (X : Matrix ι ι R) (Y : Matrix ι ι T) (f : R → S) (g : T → S) :
    (Matrix.reindex e e X).map f * (Matrix.reindex e e Y).map g = Matrix.reindex e e (X.map f * Y.map g) := by
  simp only [Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv]

variable {E : PadicCoeffField p} {m : ℕ}

def wedgeTwistUnit (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (Matrix (Sub m i) (Sub m i) (OE E))ˣ where
  val := twistedExteriorPower₂ i (fun h => (ρ h).val) η g
  inv := ((η g : (OE E)ˣ) : OE E) • cmp i (ρ g)⁻¹.val
  val_inv := by
    simp only [twistedExteriorPower₂]
    rw [smul_mul_smul_comm, ← compound_laws.mul, Units.mul_inv, compound_laws.one, Units.inv_mul, one_smul]
  inv_val := by
    simp only [twistedExteriorPower₂]
    rw [smul_mul_smul_comm, ← compound_laws.mul, Units.inv_mul, compound_laws.one, Units.mul_inv, one_smul]

def compoundDivPeriodUnit {R : Type} [CommRing R] (i : ℕ) (W : GL (Fin m) R) (e e' : R) (he : e * e' = 1) :
    (Matrix (Sub m i) (Sub m i) R)ˣ where
  val := e' • cmp i W.val
  inv := e • cmp i W⁻¹.val
  val_inv := by
    rw [smul_mul_smul_comm, ← compound_laws.mul, Units.mul_inv, compound_laws.one, mul_comm, he, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, ← compound_laws.mul, Units.inv_mul, compound_laws.one, he, one_smul]

abbrev nSub (m i : ℕ) : ℕ := Fintype.card (Sub m i)
def eqSub (m i : ℕ) : Sub m i ≃ Fin (nSub m i) := Fintype.equivFin _

def wedgeTwistRep (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) : GL (Fin (nSub m i)) (OE E) :=
  Units.map (Matrix.reindexAlgEquiv (OE E) (OE E) (eqSub m i)).toRingEquiv.toMonoidHom (wedgeTwistUnit i ρ η g)

theorem wedgeTwistRep_val (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (wedgeTwistRep i ρ η g).val = Matrix.reindex (eqSub m i) (eqSub m i) (twistedExteriorPower₂ i (fun h => (ρ h).val) η g) := rfl

theorem coe_wedgeTwistRep_val (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (toL (wedgeTwistRep i ρ η) g).val = Matrix.reindex (eqSub m i) (eqSub m i)
      (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g) := by
  change ((wedgeTwistRep i ρ η g).val).map (OE E).val.toRingHom = _
  rw [wedgeTwistRep_val, Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, WedgeDualCongruence.wedgeTwist_map_ringHom]
  rfl

theorem act_cmp (i : ℕ) {H : Subgroup (Γ p)} (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ)
    (W : GL (Fin m) (EichlerShimuraIwahori.BQ p)) (hW : ∀ g ∈ H, act σB (toL ρ) g W.val = W.val) (e e' : EichlerShimuraIwahori.BQ p) (he : e * e' = 1)
    (hηg : ∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((Units.map (OE E).val.toMonoidHom (η g) : (Qp p)ˣ) : Qp p) *
      algClosureTensorMap (σB g) e = e) (g : Γ p) (hg : g ∈ H) :
    (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map
      (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * (e' • cmp i W.val).map (algClosureTensorMap (σB g)) = e' • cmp i W.val := by
  set a := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
  set σ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := algClosureTensorMap (σB g)
  set r : (Qp p)ˣ := Units.map (OE E).val.toMonoidHom (η g)
  have hI : (cmp i (toL ρ g).val).map a * (cmp i W.val).map σ = cmp i W.val := by
    have := hW g hg
    unfold act at this
    rw [← compound_laws.map _ _ a, ← InitialSegmentCompound.cmp_mapA compound_laws i σ, ← compound_laws.mul, this]
  have hr : a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = e' := by
    have h1 : σ e * σ e' = 1 := by rw [← map_mul, he, map_one]
    have h2 : a ((r⁻¹ : (Qp p)ˣ) : Qp p) * a (r : Qp p) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h3 := hηg g hg
    calc a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' = a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * (e * e') := by rw [he, mul_one]
      _ = a ((r⁻¹ : (Qp p)ˣ) : Qp p) * σ e' * ((a (r : Qp p) * σ e) * e') := by rw [h3]
      _ = (a ((r⁻¹ : (Qp p)ˣ) : Qp p) * a (r : Qp p)) * (σ e * σ e') * e' := by ring
      _ = e' := by rw [h1, h2, one_mul, one_mul]
  have h1 : (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map a =
      a ((r⁻¹ : (Qp p)ˣ) : Qp p) • (cmp i (toL ρ g).val).map a := Matrix.map_smul' _ _ _ (map_mul a)
  have h2 : (e' • cmp i W.val).map σ = σ e' • (cmp i W.val).map σ := Matrix.map_smul' _ _ _ (map_mul σ)
  rw [h1, h2, smul_mul_smul_comm, hI, hr]

theorem crystalline_wedgeTwistRep (i : ℕ) {H : Subgroup (Γ p)} {f : ℕ} (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ)
    (c : Qp p) (hρ : Rp H (fun h => (ρ h).val)) (hc : Crys H (toL ρ)) (hη : Crys H (chL η))
    (A₀ : Matrix (Fin m) (Fin m) (Qp p)) (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀)
    (hηF : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1) c)) : Crys H (toL (wedgeTwistRep i ρ η)) := by
  refine ⟨⟨hρ.op, fun a ha b hb => ?_, ?_⟩, ?_⟩
  · have e : wedgeTwistRep i ρ η (a * b) = wedgeTwistRep i ρ η a * wedgeTwistRep i ρ η b :=
      Units.ext ((isContinuousRep_reindex (eqSub m i) (isContinuousRep_wedgeTwist_of_crystalline i ρ η hρ hη)).mul a ha b hb)
    simp only [toL, e, map_mul]
  · have e : (fun g => (toL (wedgeTwistRep i ρ η) g).val) = fun g => Matrix.reindex (eqSub m i) (eqSub m i)
        ((((η g : OE E) : Qp p))⁻¹ • cmp i (toL ρ g).val) := by
      funext g
      rw [coe_wedgeTwistRep_val]
      congr 1
      simp only [twistedExteriorPower₂]
      congr 1
      rw [Units.val_inv_eq_inv_val, Units.coe_map]
      rfl
    rw [e]
    have h1 : ContinuousOn (fun g => (((η g : OE E) : Qp p))⁻¹) H :=
      (crystalline_character_continuousOn hη).inv₀ fun g _ => (Units.map (OE E).val.toMonoidHom (η g)).ne_zero
    have hcmp : Continuous (fun M : Matrix (Fin m) (Fin m) (Qp p) => cmp i M) :=
      continuous_pi fun s => continuous_pi fun u => (continuous_id.matrix_submatrix _ _).matrix_det
    exact (continuous_id.matrix_reindex (eqSub m i) (eqSub m i)).comp_continuousOn
      (h1.smul (hcmp.comp_continuousOn hc.1.2.2))
  · obtain ⟨e, e', he, hηg, -⟩ := InitialSegmentCompound.exists_character_period H f η c hηF
    obtain ⟨W, hW, -⟩ := hF
    refine ⟨Units.map (Matrix.reindexAlgEquiv (Qp p) (EichlerShimuraIwahori.BQ p) (eqSub m i)).toRingEquiv.toMonoidHom
      (compoundDivPeriodUnit i W e e' he), fun g hg => ?_⟩
    unfold act
    rw [coe_wedgeTwistRep_val]
    change _ * (Matrix.reindex (eqSub m i) (eqSub m i) (e' • cmp i W.val)).map _ =
      Matrix.reindex (eqSub m i) (eqSub m i) (e' • cmp i W.val)
    rw [reindex_map_mul_reindex_map, act_cmp i ρ η W hW e e' he hηg g hg]

end
end WedgeTwistCrystalline
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgeTwistInvariantVector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}

theorem exists_frobenius_fixed_invariant_vector (i : ℕ) {H : Subgroup (Γ p)} {f : ℕ} (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ)
    (A₀ : Matrix (Fin m) (Fin m) (Qp p)) (hT : A₀.BlockTriangular id) (hi : i ≤ m) (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H (toL ρ) f A₀)
    (hη : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1) (∏ l : Fin m, if l.val < i then A₀ l l else 1))) :
    ∃ v : Fin (WedgeTwistCrystalline.nSub m i) → EichlerShimuraIwahori.BQ p, v ≠ 0 ∧
      (∀ h ∈ H, (toL (WedgeTwistCrystalline.wedgeTwistRep i ρ η) h).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun l => algClosureTensorMap (σB h) (v l)) = v) ∧
      EichlerShimuraIwahori.phi f v = v := by
  obtain ⟨v, hv0, hvH, hvφ⟩ := InitialSegmentCompound.exists_invariant_frobenius_fixed_wedge_vector compound_laws H ρ η A₀ hT hi hF hη
  refine ⟨v ∘ (WedgeTwistCrystalline.eqSub m i).symm, fun h0 => hv0 ?_, fun h hh => ?_, ?_⟩
  · funext s; simpa using congrFun h0 (WedgeTwistCrystalline.eqSub m i s)
  · rw [WedgeTwistCrystalline.coe_wedgeTwistRep_val, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv]
    funext l
    simp only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact congrFun (hvH h hh) _
  · funext l
    exact congrFun hvφ _

theorem isTwistedInvariant_of_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {H : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι (OE E)} (e : ι ≃ κ) {N : ℕ} {y : κ → BmaxPlusWithCoefficients p (OE E)}
    (h : IsTwistedInvariant H (fun g => Matrix.reindex e e (V g)) N y) : IsTwistedInvariant H V N (y ∘ e) := by
  intro g hg
  have h1 := h g hg
  dsimp only at h1
  rw [Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv] at h1
  funext s
  have h2 := congrFun h1 (e s)
  simpa [Function.comp_def] using h2

theorem eq_zero_of_t_pow_mul_eq_zero₃ [FiniteDimensional ℚ_[p] E] (j : ℕ) (y : BmaxPlusWithCoefficients p (OE E)) (h : tB p (OE E) ^ j * y = 0) : y = 0 := by
  induction j generalizing y with
  | zero => simpa using h
  | succ j ih => exact eq_zero_of_t_mul_eq_zero₂ (integers_isCoefficientRing E) y (ih _ (by rw [← mul_assoc, ← pow_succ, h]))

theorem raiseN [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    {V : Γ p → Matrix ι ι (OE E)} {N : ℕ} {x : ι → BmaxPlusWithCoefficients p (OE E)} (j : ℕ)
    (h0 : x ≠ 0) (hI : IsTwistedInvariant H V N x) (hφ : ∀ l, BreuilKisin.fB (p := p) (OE E) (x l) = (p : BmaxPlusWithCoefficients p (OE E)) ^ N * x l) :
    (fun l => tB p (OE E) ^ j * x l) ≠ 0 ∧ IsTwistedInvariant H V (N + j) (fun l => tB p (OE E) ^ j * x l) ∧
      ∀ l, BreuilKisin.fB (p := p) (OE E) (tB p (OE E) ^ j * x l) =
        (p : BmaxPlusWithCoefficients p (OE E)) ^ (N + j) * (tB p (OE E) ^ j * x l) := by
  refine ⟨fun h => h0 (funext fun l => eq_zero_of_t_pow_mul_eq_zero₃ j _ (congrFun h l)), fun g hg => ?_, fun l => ?_⟩
  · have e1 : (fun i => BreuilKisin.gB (OE E) g (tB p (OE E) ^ j * x i)) =
        (PadicHodge.W.zB p (OE E) (chi g) * tB p (OE E)) ^ j • fun i => BreuilKisin.gB (OE E) g (x i) := by
      funext i
      rw [map_mul, map_pow, PadicHodge.W.σ_t, Pi.smul_apply, smul_eq_mul]
    rw [e1, Matrix.mulVec_smul, hI g hg]
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [map_mul, map_pow, t_phi, hφ]
    ring

theorem initialSum_le_sum_of_card_eq (w : Fin m → ℤ) (hw : Monotone w) (i : ℕ) (s : Finset (Fin m)) (hs : s.card = i) :
    partialWeightSum w i ≤ ∑ l ∈ s, w l := by
  set T := Finset.univ.filter fun l : Fin m => l.val < i with hT0
  have hT : partialWeightSum w i = ∑ l ∈ T, w l := by rw [partialWeightSum, Finset.sum_filter]
  have hi : i ≤ m := hs ▸ (Finset.card_le_univ s).trans (by simp)
  have hTc : T.card = i := by rw [hT0, Fin.card_filter_val_lt]; omega
  have hc : (T \ s).card = (s \ T).card := by
    have a1 := Finset.card_sdiff_add_card_inter T s
    have a2 := Finset.card_sdiff_add_card_inter s T
    rw [Finset.inter_comm] at a2
    omega
  have hle : ∀ x ∈ s \ T, ∀ b ∈ T \ s, w b ≤ w x := by
    intro x hx b hb
    have hb' := (Finset.mem_sdiff.1 hb).1
    have hx' := (Finset.mem_sdiff.1 hx).2
    simp only [hT0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb' hx'
    exact hw (Fin.le_def.2 (by omega))
  have key : ∑ l ∈ T \ s, w l ≤ ∑ l ∈ s \ T, w l := by
    rcases (T \ s).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty] at hc
      rw [h, Finset.card_eq_zero.1 hc.symm]
    · have h1 := Finset.sum_le_card_nsmul (T \ s) w ((T \ s).sup' h w) fun x hx => Finset.le_sup' w hx
      have h2 := Finset.card_nsmul_le_sum (s \ T) w ((T \ s).sup' h w) fun x hx =>
        Finset.sup'_le h w fun b hb => hle x hx b hb
      rw [hc] at h1
      exact h1.trans h2
  rw [hT, ← Finset.sum_inter_add_sum_sdiff T s w, ← Finset.sum_inter_add_sum_sdiff s T w, Finset.inter_comm]
  linarith

theorem bdRPlusEigenbasis_wedge_twist (hC : CompoundMatrixLaws) (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (δ : Γ p) (w : Fin m → ℤ)
    (e : ℤ) (h1 : PhiModuleTheory.T.DBs (toL ρ) δ w) (h2 : PhiModuleTheory.T.DBs (chL η) δ ![e]) :
    HasBdRPlusEigenbasis (twistedExteriorPower₂ i (fun h => (ρ h).val) η) δ (fun s : Sub m i => ∑ l ∈ s.1, w l - e) := by
  obtain ⟨U, M, hU, hM⟩ := WedgeTwistEigenbasis.wedge_twist_eigenbasis hC i ρ η δ w e h1 h2
  refine ⟨U, M, hU, fun g hg => ?_⟩
  have hV : (twistedExteriorPower₂ i (fun h => (ρ h).val) η g).map (fun x => G.fD p (δ⁻¹ ((x : OE E) : Qp p))) =
      (twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g).map
        (fun x => G.fD p (δ⁻¹ x)) := by
    rw [show twistedExteriorPower₂ i (fun h => (toL ρ h).val) (fun h => Units.map (OE E).val.toMonoidHom (η h)) g =
      (twistedExteriorPower₂ i (fun h => (ρ h).val) η g).map (OE E).val.toRingHom from by rw [WedgeDualCongruence.wedgeTwist_map_ringHom]; rfl, Matrix.map_map]
    rfl
  rw [hV]
  exact hM g hg

end
end WedgeTwistInvariantVector

theorem wCris_of (p : ℕ) [Fact p.Prime] (h1 : PerTr p) (h2 : FrobeniusPowerDescent p) (h3 : InvariantGivesPeriod p) (h4 : CompoundMatrixLaws) : RefinedCrystallinePoint p := by
  intro E _ H m g f ρ η A₀ wt ew k hB hρ hc hRD hF hT hη hwt hew hle hk i hi1 him
  obtain ⟨v, hv0, hvH, hvφ⟩ := WedgeTwistInvariantVector.exists_frobenius_fixed_invariant_vector i ρ (η i) A₀ hT him hF (hη i).2
  have hRp := WedgeTwistCrystalline.isContinuousRep_wedgeTwist_of_crystalline i ρ (η i) hρ (hη i).1
  obtain ⟨N, y, hy0, hyI, hyφ⟩ := h1 E H (WedgeTwistCrystalline.nSub m i) f (WedgeTwistCrystalline.wedgeTwistRep i ρ (η i)) hB
    (WedgeTwistCrystalline.isContinuousRep_reindex (WedgeTwistCrystalline.eqSub m i) hRp)
    (WedgeTwistCrystalline.crystalline_wedgeTwistRep i ρ (η i) _ hρ hc (hη i).1 A₀ hF (hη i).2) hRD ⟨v, hv0, hvH, hvφ⟩
  have hyI' := WedgeTwistInvariantVector.isTwistedInvariant_of_reindex (V := twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (WedgeTwistCrystalline.eqSub m i) hyI
  have hy0' : y ∘ WedgeTwistCrystalline.eqSub m i ≠ 0 := fun h =>
    hy0 (funext fun l => by simpa using congrFun h ((WedgeTwistCrystalline.eqSub m i).symm l))
  obtain ⟨x, hx0, hxI, hxφ⟩ := h2 E (Sub m i) H _ f N (y ∘ WedgeTwistCrystalline.eqSub m i) hB hRp hRD hy0' hyI'
    (fun s => hyφ (WedgeTwistCrystalline.eqSub m i s))
  obtain ⟨hx0', hxI', hxφ'⟩ := WedgeTwistInvariantVector.raiseN g hx0 hxI hxφ
  refine h3 E (Sub m i) H _ g (N + g) (k i) (fun δ s => ∑ l ∈ s.1, wt δ l - ew i δ) _ hB hRp
    (fun δ => WedgeTwistInvariantVector.bdRPlusEigenbasis_wedge_twist h4 i ρ (η i) δ (wt δ) (ew i δ) (hwt δ).2 (hew i δ)) (fun δ s => ?_)
    (fun δ σ s hσ => ?_) (by omega) hx0' hxI' hxφ'
  · have a1 := WedgeTwistInvariantVector.initialSum_le_sum_of_card_eq (wt δ) (hwt δ).1 i s.1 s.2
    have a2 := hle i δ hi1 him
    omega
  · have a1 := WedgeTwistInvariantVector.initialSum_le_sum_of_card_eq (wt δ) (hwt δ).1 i s.1 s.2
    have a2 := hk i δ σ hi1 him hσ
    omega

end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace FrobeniusDiagonalization
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem diagonalisable_of_distinct_roots (A : Matrix (Fin m) (Fin m) (Qp p)) (a : Fin m → Qp p)
    (hcp : A.charpoly = ∏ l, (Polynomial.X - Polynomial.C (a l))) (ha : Function.Injective a) :
    ∃ X : GL (Fin m) (Qp p), A * X.val = X.val * Matrix.diagonal a := by
  have hv : ∀ l, ∃ v : Fin m → Qp p, Module.End.HasEigenvector (Matrix.toLin' A) (a l) v := fun l =>
    Module.End.HasEigenvalue.exists_hasEigenvector
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
        rw [Matrix.charpoly_toLin', hcp, Polynomial.IsRoot, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)))
  choose v hv using hv
  have hli := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) a ha v hv
  set X : Matrix (Fin m) (Fin m) (Qp p) := Matrix.of fun r c => v c r with hX
  have hcol : X.col = v := by funext c r; rfl
  have hu : IsUnit X := Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hcol]; exact hli)
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  ext r c
  have h1 := congrFun (Module.End.mem_eigenspace_iff.1 (hv c).1) r
  rw [Matrix.toLin'_apply] at h1
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa [hX, Matrix.mulVec, dotProduct, mul_comm] using h1

theorem matrix_map_mul_algHom₃ {n : ℕ} (φ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (M N : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) :
    (M * N).map φ = M.map φ * N.map φ := Matrix.map_mul (f := φ.toRingHom)

theorem matrix_map_algebraMap_map_algHom {n : ℕ} (φ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) (X : Matrix (Fin n) (Fin n) (Qp p)) :
    (X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).map φ = X.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
  ext r c
  simp only [Matrix.map_apply]
  exact φ.commutes _

theorem frobeniusMatrix_change_basis {H : Subgroup (Γ p)} {f n : ℕ} {ρ : LRep p n} {A D : Matrix (Fin n) (Fin n) (Qp p)}
    (X : GL (Fin n) (Qp p)) (hX : A * X.val = X.val * D) (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f D := by
  obtain ⟨W, hW, hφ⟩ := hF
  refine ⟨W * Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) X, fun g hg => ?_, ?_⟩
  · have e := hW g hg
    unfold act at e ⊢
    change _ * (W.val * X.val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).map (algClosureTensorMap (σB g)) =
      W.val * X.val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))
    rw [matrix_map_mul_algHom₃, matrix_map_algebraMap_map_algHom, ← Matrix.mul_assoc, e]
  · change (W.val * X.val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).map _ =
      (W.val * X.val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) * D.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))
    rw [← InitialSegmentCompound.coe_frobeniusPowAlgHom] at hφ ⊢
    rw [matrix_map_mul_algHom₃, matrix_map_algebraMap_map_algHom, hφ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hX]

end
end FrobeniusDiagonalization

theorem wCrisK_of (p : ℕ) [Fact p.Prime] (h : RefinedCrystallinePoint p) : WCrisK p := by
  intro E _ H m g f ρ η A₀ a wt ew k hB hρ hc hRD hF hcp ha hη hwt hew hle hk
  obtain ⟨X, hX⟩ := FrobeniusDiagonalization.diagonalisable_of_distinct_roots A₀ a hcp ha
  refine h E H m g f ρ η (Matrix.diagonal a) wt ew k hB hρ hc hRD (FrobeniusDiagonalization.frobeniusMatrix_change_basis X hX hF)
    (Matrix.blockTriangular_diagonal a) (fun i => ?_) hwt hew hle hk
  simpa only [Matrix.diagonal_apply_eq] using hη i
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule

theorem wCrisK1_of (p : ℕ) [Fact p.Prime] (h1 : PerTr p) (h2 : FrobeniusPowerDescent p) (h3 : InvariantGivesPeriod p) : WCrisK1 p := by
  intro E _ H m g f i ρ η A₀ a wt ew k hB hρ hc hRD hF hcp ha hi1 him hηc hηF hwt hew hle hk
  obtain ⟨X, hX⟩ := FrobeniusDiagonalization.diagonalisable_of_distinct_roots A₀ a hcp ha
  have hF' := FrobeniusDiagonalization.frobeniusMatrix_change_basis X hX hF
  have hT : (Matrix.diagonal a).BlockTriangular id := Matrix.blockTriangular_diagonal a
  have hηF' : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL η) f (Matrix.scalar (Fin 1)
      (∏ l : Fin m, if l.val < i then (Matrix.diagonal a) l l else 1)) := by
    simpa only [Matrix.diagonal_apply_eq] using hηF
  obtain ⟨v, hv0, hvH, hvφ⟩ := WedgeTwistInvariantVector.exists_frobenius_fixed_invariant_vector i ρ η _ hT him hF' hηF'
  have hRp := WedgeTwistCrystalline.isContinuousRep_wedgeTwist_of_crystalline i ρ η hρ hηc
  obtain ⟨N, y, hy0, hyI, hyφ⟩ := h1 E H (WedgeTwistCrystalline.nSub m i) f (WedgeTwistCrystalline.wedgeTwistRep i ρ η) hB
    (WedgeTwistCrystalline.isContinuousRep_reindex (WedgeTwistCrystalline.eqSub m i) hRp)
    (WedgeTwistCrystalline.crystalline_wedgeTwistRep i ρ η _ hρ hc hηc _ hF' hηF') hRD ⟨v, hv0, hvH, hvφ⟩
  have hyI' := WedgeTwistInvariantVector.isTwistedInvariant_of_reindex (V := twistedExteriorPower₂ i (fun h => (ρ h).val) η) (WedgeTwistCrystalline.eqSub m i) hyI
  have hy0' : y ∘ WedgeTwistCrystalline.eqSub m i ≠ 0 := fun h =>
    hy0 (funext fun l => by simpa using congrFun h ((WedgeTwistCrystalline.eqSub m i).symm l))
  obtain ⟨x, hx0, hxI, hxφ⟩ := h2 E (Sub m i) H _ f N (y ∘ WedgeTwistCrystalline.eqSub m i) hB hRp hRD hy0' hyI'
    (fun s => hyφ (WedgeTwistCrystalline.eqSub m i s))
  obtain ⟨hx0', hxI', hxφ'⟩ := WedgeTwistInvariantVector.raiseN g hx0 hxI hxφ
  refine h3 E (Sub m i) H _ g (N + g) k (fun δ s => ∑ l ∈ s.1, wt δ l - ew δ) _ hB hRp
    (fun δ => WedgeTwistInvariantVector.bdRPlusEigenbasis_wedge_twist compound_laws i ρ η δ (wt δ) (ew δ) (hwt δ).2 (hew δ)) (fun δ s => ?_)
    (fun δ σ s hσ => ?_) (by omega) hx0' hxI' hxφ'
  · have a1 := WedgeTwistInvariantVector.initialSum_le_sum_of_card_eq (wt δ) (hwt δ).1 i s.1 s.2
    have a2 := hle δ
    omega
  · have a1 := WedgeTwistInvariantVector.initialSum_le_sum_of_card_eq (wt δ) (hwt δ).1 i s.1 s.2
    have a2 := hk δ σ hσ
    omega

end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge Polynomial

namespace PeriodModule
namespace SemistableToCrystallineMap
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev cIncl : Bcris p →ₐ[ℤ_[p]] Bst p := IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)
abbrev evZero : Bst p →ₐ[ℤ_[p]] Bcris p := (Polynomial.aeval (R := Bcris p) (0 : Bcris p)).restrictScalars ℤ_[p]
abbrev inCris : EichlerShimuraIwahori.BQ p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := coeffTensorMap (Qp p) cIncl
abbrev bstToBcris : Qp p ⊗[ℤ_[p]] Bst p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) evZero

theorem cC_eq (b : Bcris p) : cIncl b = C b := rfl

theorem evZero_cIncl (b : Bcris p) : evZero (cIncl b) = b := by simp [cC_eq]

theorem bstToBcris_inCris (x : EichlerShimuraIwahori.BQ p) : bstToBcris (inCris x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap]
  | add a b h h' => simp only [map_add, h, h']

theorem inCris_injective : Function.Injective (inCris (p := p)) := fun a b h => by
  rw [← bstToBcris_inCris a, h, bstToBcris_inCris]

theorem pUnitS : IsUnit (p : Bst p) := by simpa using (PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris (p := p)).map (cIncl (p := p))

theorem monodromy_eq_neg_derivative (b : Bst p) : BstMonodromy b = -derivative b := rfl

theorem linearForm_monodromy_baseChange (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (y : Qp p ⊗[ℤ_[p]] Bst p) :
    EichlerShimuraIwahori.LinearFormsTensorSeparate.L pUnitS l (BstMonodromy.baseChange (Qp p) y) = BstMonodromy (EichlerShimuraIwahori.LinearFormsTensorSeparate.L pUnitS l y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, EichlerShimuraIwahori.LinearFormsTensorSeparate.L_t, EichlerShimuraIwahori.LinearFormsTensorSeparate.L_t,
      ← EichlerShimuraIwahori.LinearFormsTensorSeparate.algHom_map_qm PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris pUnitS cIncl, cC_eq, monodromy_eq_neg_derivative, monodromy_eq_neg_derivative, derivative_C_mul, mul_neg]
  | add a b h h' => simp only [map_add, h, h']

theorem unit_nat (n : ℕ) : IsUnit ((n + 1 : ℕ) : Bcris p) := by
  have h : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have := (h.isUnit).map (EichlerShimuraIwahori.LinearFormsTensorSeparate.qm (PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris (p := p)))
  rwa [map_natCast] at this

theorem const_of {q : Bst p} (h : derivative q = 0) : q = C (q.coeff 0) := by
  ext n
  rcases n with _ | n
  · simp
  · have e := congrArg (fun r => coeff r n) h
    simp only [coeff_derivative, coeff_zero] at e
    rw [coeff_C, if_neg n.succ_ne_zero]
    have hu := unit_nat (p := p) n
    push_cast at hu
    exact (hu.mul_left_eq_zero).1 e

theorem eq_inCris_of_monodromy_eq_zero {y : Qp p ⊗[ℤ_[p]] Bst p} (h : BstMonodromy.baseChange (Qp p) y = 0) : y = inCris (bstToBcris y) := by
  rw [← sub_eq_zero]
  refine EichlerShimuraIwahori.LinearFormsTensorSeparate.sep pUnitS fun l => ?_
  rw [map_sub, EichlerShimuraIwahori.LinearFormsTensorSeparate.L_map PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris pUnitS, EichlerShimuraIwahori.LinearFormsTensorSeparate.L_map pUnitS PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris, sub_eq_zero]
  have h1 := linearForm_monodromy_baseChange l y
  rw [h, map_zero, monodromy_eq_neg_derivative, zero_eq_neg] at h1
  set q := EichlerShimuraIwahori.LinearFormsTensorSeparate.L pUnitS l y
  conv_lhs => rw [const_of h1]
  rw [cC_eq]
  congr 1
  simp [coeff_zero_eq_eval_zero]

end
noncomputable section dual
variable {p : ℕ} [Fact p.Prime]
abbrev BstTensorQpBar (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bst p
abbrev nMon : Qp p ⊗[ℤ_[p]] Bst p →ₗ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := BstMonodromy.baseChange (Qp p)

theorem monodromy_leibniz (x y : Qp p ⊗[ℤ_[p]] Bst p) : nMon (x * y) = x * nMon y + y * nMon x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add]; ring
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add]; ring
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm c a, ← TensorProduct.tmul_add]
      congr 1
      simp only [BstMonodromy, LinearMap.neg_apply, LinearMap.restrictScalars_apply, derivative_mul]; ring

theorem monodromy_one₂ : nMon (1 : Qp p ⊗[ℤ_[p]] Bst p) = 0 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul, monodromy_eq_neg_derivative, derivative_one, neg_zero,
    TensorProduct.tmul_zero]

def monodromyDualNumberHom : Qp p ⊗[ℤ_[p]] Bst p →+* DualNumber (Qp p ⊗[ℤ_[p]] Bst p) where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (nMon x)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [monodromy_one₂]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [monodromy_leibniz]; ring
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp

theorem monodromyDualNumberHom_fst (x : Qp p ⊗[ℤ_[p]] Bst p) : (monodromyDualNumberHom x).fst = x := by simp [monodromyDualNumberHom]
theorem monodromyDualNumberHom_snd (x : Qp p ⊗[ℤ_[p]] Bst p) : (monodromyDualNumberHom x).snd = nMon x := by simp [monodromyDualNumberHom]

theorem monodromy_compound_initialSegment_eq_zero {m i : ℕ} (hi : i ≤ m) (W : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p))
    (Nn : Matrix (Fin m) (Fin m) (Qp p)) (hW : W.map nMon = W * Nn.map (algebraMap (Qp p) _))
    (hT : Nn.BlockTriangular id) (hd : ∀ j, Nn j j = 0) (s : Sub m i) :
    nMon (cmp i W s (InitialSegmentCompound.initialSegment m i hi)) = 0 := by
  set u := InitialSegmentCompound.initialSegment m i hi
  let M : Matrix (Fin m) (Fin m) (DualNumber (BstTensorQpBar p)) := Matrix.of fun a b =>
    TrivSqZeroExt.inl (if a = b then 1 else 0) + TrivSqZeroExt.inr (algebraMap (Qp p) (BstTensorQpBar p) (Nn a b))
  have hM : W.map monodromyDualNumberHom = W.map (TrivSqZeroExt.inlHom (BstTensorQpBar p) (BstTensorQpBar p)) * M := by
    ext a b
    · rw [Matrix.mul_apply, TrivSqZeroExt.fst_sum]
      simp [M, monodromyDualNumberHom_fst]
    · have := congrFun (congrFun hW a) b
      simp only [Matrix.map_apply, Matrix.mul_apply] at this
      rw [Matrix.mul_apply, Matrix.map_apply, monodromyDualNumberHom_snd, this, TrivSqZeroExt.snd_sum]
      simp [M]
  have hMT : M.BlockTriangular id := fun a b hab => by
    have hne : a ≠ b := fun e => (lt_irrefl b) (e ▸ hab)
    apply TrivSqZeroExt.ext <;> simp [M, hT hab, hne, -DualNumber.inr_eq_smul_eps]
  have hMd : ∀ a, M a a = 1 := fun a => by apply TrivSqZeroExt.ext <;> simp [M, hd, -DualNumber.inr_eq_smul_eps]
  have hc : ∀ t, cmp i M t u = if t = u then 1 else 0 := fun t => by
    rw [compound_laws.tri _ _ _ M t u hMT fun a ha b hb => by rw [InitialSegmentCompound.mem_initialSegment_iff₂] at ha ⊢; omega]
    simp [hMd]
  have h1 : (cmp i W).map monodromyDualNumberHom = (cmp i W).map (TrivSqZeroExt.inlHom _ _) * cmp i M := by
    rw [← compound_laws.map (BstTensorQpBar p) (DualNumber (BstTensorQpBar p)) monodromyDualNumberHom m i W, hM, compound_laws.mul, compound_laws.map]
  have h2 := congrFun (congrFun h1 s) u
  rw [Matrix.map_apply, Matrix.mul_apply, Finset.sum_eq_single u (fun t _ ht => by rw [hc, if_neg ht, mul_zero])
    (by simp), hc, if_pos rfl, mul_one, Matrix.map_apply] at h2
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [monodromyDualNumberHom_snd] at h3
  simpa using h3

end dual

end SemistableToCrystallineMap
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace SemistablePeriodColumn
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
open SemistableToCrystallineMap

theorem monodromy_mul_algebraMap (x : BstTensorQpBar p) (c : Qp p) :
    nMon (x * algebraMap (Qp p) (BstTensorQpBar p) c) = nMon x * algebraMap (Qp p) (BstTensorQpBar p) c := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b h h' => rw [add_mul, map_add, h, h', map_add, add_mul]

theorem mapL_mul (A : Matrix (Fin m) (Fin m) (BstTensorQpBar p))
    (B : Matrix (Fin m) (Fin m) (Qp p)) :
    (A * B.map (algebraMap (Qp p) (BstTensorQpBar p))).map nMon = A.map nMon * B.map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact monodromy_mul_algebraMap _ _

theorem mapA_mul (F : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p) (A : Matrix (Fin m) (Fin m) (BstTensorQpBar p))
    (B : Matrix (Fin m) (Fin m) (Qp p)) :
    (A * B.map (algebraMap (Qp p) (BstTensorQpBar p))).map F = A.map F * B.map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes]

theorem act_mul_map_algebraMap (ρ : LRep p m) (g : Γ p) (W : Matrix (Fin m) (Fin m) (BstTensorQpBar p)) (Y : Matrix (Fin m) (Fin m) (Qp p)) :
    act σS ρ g (W * Y.map (algebraMap (Qp p) (BstTensorQpBar p))) = act σS ρ g W * Y.map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  unfold act
  rw [mapA_mul (algClosureTensorMap (σS g)), Matrix.mul_assoc]

theorem map_algebraMap_mul_map_conj (Y : GL (Fin m) (Qp p)) (X : Matrix (Fin m) (Fin m) (Qp p)) :
    Y.val.map (algebraMap (Qp p) (BstTensorQpBar p)) * (Y⁻¹.val * X * Y.val).map (algebraMap (Qp p) (BstTensorQpBar p)) =
      (X * Y.val).map (algebraMap (Qp p) (BstTensorQpBar p)) := by
  rw [← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.mul_inv, Matrix.one_mul]

theorem prod_a (a : Fin (m + 1) → Qp p) (R : Matrix (Fin m) (Fin m) (Qp p)) (ha : a 0 = 1)
    (hR : ∀ j : Fin m, a j.castSucc * R j j = a j.succ) (k : ℕ) (hk : k ≤ m) :
    ∏ l : Fin m, (if l.val < k then R l l else 1) = a ⟨k, by omega⟩ := by
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    have e : ∀ l : Fin m, (if l.val < k + 1 then R l l else 1) =
        (if l.val < k then R l l else 1) * (if l = ⟨k, by omega⟩ then R l l else 1) := fun l => by
      by_cases h1 : l.val < k
      · have : l ≠ ⟨k, by omega⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        simp [h1, this, Nat.lt_succ_of_lt h1]
      · by_cases h2 : l = ⟨k, by omega⟩
        · have h3 : l.val < k + 1 := by rw [h2]; simp
          simp [h2]
        · have : ¬ l.val < k + 1 := fun h => h2 (Fin.ext (by simp only; omega))
          simp [h1, h2, this]
    rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib, ih (by omega), Finset.prod_ite_eq']
    simp only [Finset.mem_univ, if_true]
    exact hR ⟨k, by omega⟩

theorem compound_map_algHom (i : ℕ) (g : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p) (M : Matrix (Fin m) (Fin m) (BstTensorQpBar p)) :
    cmp i (M.map g) = (cmp i M).map g :=
  compound_laws.map _ _ (g : BstTensorQpBar p →+* BstTensorQpBar p) m i M

theorem cmp_mapQ (i : ℕ) (M : Matrix (Fin m) (Fin m) (Qp p)) :
    cmp i (M.map (algebraMap (Qp p) (BstTensorQpBar p))) = (cmp i M).map (algebraMap (Qp p) (BstTensorQpBar p)) :=
  compound_laws.map _ _ (algebraMap (Qp p) (BstTensorQpBar p)) m i M

theorem colInv {ρ : LRep p m} {i : ℕ} (hi : i ≤ m) (g : Γ p) (W : Matrix (Fin m) (Fin m) (BstTensorQpBar p))
    (h : act σS ρ g W = W) :
    (cmp i (ρ g).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ (fun s => algClosureTensorMap (σS g) (cmp i W s (InitialSegmentCompound.initialSegment m i hi))) =
      fun s => cmp i W s (InitialSegmentCompound.initialSegment m i hi) := by
  have e := congrArg (cmp i) h
  unfold act at e
  rw [compound_laws.mul, cmp_mapQ, compound_map_algHom] at e
  funext s
  have := congrFun (congrFun e s) (InitialSegmentCompound.initialSegment m i hi)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

theorem colFrob {ρ : LRep p m} {i : ℕ} (hi : i ≤ m) (g : Γ p) (Φ : BstTensorQpBar p →ₐ[Qp p] BstTensorQpBar p)
    (W : Matrix (Fin m) (Fin m) (BstTensorQpBar p)) (R : Matrix (Fin m) (Fin m) (Qp p)) (hT : R.BlockTriangular id)
    (h : (act σS ρ g W).map Φ = W * R.map (algebraMap (Qp p) (BstTensorQpBar p))) :
    (fun s => Φ (((cmp i (ρ g).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ
      fun s => algClosureTensorMap (σS g) (cmp i W s (InitialSegmentCompound.initialSegment m i hi))) s)) =
      fun s => cmp i W s (InitialSegmentCompound.initialSegment m i hi) *
        algebraMap (Qp p) (BstTensorQpBar p) (∏ l : Fin m, if l.val < i then R l l else 1) := by
  have e := congrArg (cmp i) h
  unfold act at e
  rw [compound_map_algHom, compound_laws.mul, compound_laws.mul, cmp_mapQ, compound_map_algHom, cmp_mapQ] at e
  funext s
  have := congrFun (congrFun e s) (InitialSegmentCompound.initialSegment m i hi)
  rw [Matrix.mul_apply, Finset.sum_eq_single (InitialSegmentCompound.initialSegment m i hi)] at this
  · simp only [Matrix.map_apply, InitialSegmentCompound.compound_initialSegment_of_blockTriangular compound_laws hi R hT, if_true] at this
    refine Eq.trans ?_ this
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · intro t _ ht
    simp [InitialSegmentCompound.compound_initialSegment_of_blockTriangular compound_laws hi R hT, ht]
  · simp

theorem exists_semistable_eigencolumn {H : Subgroup (Γ p)} {f : ℕ} {ρ : LRep p m} {a : Fin (m + 1) → Qp p}
    {r : Γ p → Matrix (Fin m) (Fin m) (Qp p)} {N : Matrix (Fin m) (Fin m) (Qp p)}
    (hW : IsWeilDeligneRepOf H ρ r N) (hF : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f ρ a) (ha : a 0 = 1) (i : Fin (m + 1)) :
    ∃ (H' : Subgroup (Γ p)) (ω : Sub m i.val → BstTensorQpBar p), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ ω ≠ 0 ∧
      (∀ s, nMon (ω s) = 0) ∧
      (∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) →
        (cmp i.val (ρ g).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ (fun s => algClosureTensorMap (σS g) (ω s)) = ω) ∧
      (∀ g ∈ H, Deg g 0 f → (fun s => (algClosureTensorMap φS ^ f) (((cmp i.val (ρ g).val).map (algebraMap (Qp p) (BstTensorQpBar p)) *ᵥ
          fun s => algClosureTensorMap (σS g) (ω s)) s)) = fun s => ω s * algebraMap (Qp p) (BstTensorQpBar p) (a i)) := by
  obtain ⟨hr1, Y, hY, hYN, hYNd⟩ := hF.2 r N hW
  obtain ⟨-, H', W, hH'o, hle, hinv, hN, hfr⟩ := hW
  have hi : i.val ≤ m := Nat.lt_succ_iff.1 i.2
  set W' : GL (Fin m) (BstTensorQpBar p) := W * Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (BstTensorQpBar p)) Y with hW'
  have hv : W'.val = W.val * Y.val.map (algebraMap (Qp p) (BstTensorQpBar p)) := rfl
  set u := InitialSegmentCompound.initialSegment m i.val hi
  refine ⟨H', fun s => cmp i.val W'.val s u, hH'o, hle, ?_, fun s => ?_, fun g hg => ?_, fun g hg hd => ?_⟩
  · intro h0
    have := PadicHodge.V.nontrivial_tens (p := p).2.1
    have h1 := congrFun (congrFun (InitialSegmentCompound.cmp_inv compound_laws i.val W') u) u
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ∑ j, cmp i.val W'⁻¹.val u j * cmp i.val W'.val j u = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [show cmp i.val W'.val j u = 0 from congrFun h0 j, mul_zero]
    exact zero_ne_one (h2.symm.trans h1)
  · refine SemistableToCrystallineMap.monodromy_compound_initialSegment_eq_zero hi W'.val (Y⁻¹.val * N * Y.val) ?_ hYN hYNd s
    rw [hv, mapL_mul, hN, Matrix.mul_assoc, Matrix.mul_assoc, map_algebraMap_mul_map_conj, Matrix.map_mul]
  · refine colInv hi g W'.val ?_
    rw [hv, act_mul_map_algebraMap]
    rcases hg with hg | ⟨hg, hd⟩
    · rw [hinv g hg]
    · have e := hfr g hg 0 0 hd
      rw [Function.iterate_zero, Matrix.map_id, Matrix.map_id, hr1 g hg hd,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at e
      rw [e]
  · have e := colFrob hi g (algClosureTensorMap φS ^ f) W'.val (Y⁻¹.val * r g * Y.val) (hY g hg hd).1 (by
      rw [hv, act_mul_map_algebraMap, mapA_mul, AlgHom.coe_pow, hfr g hg 0 f hd, Function.iterate_zero, Matrix.map_id,
        Matrix.mul_assoc, Matrix.mul_assoc, map_algebraMap_mul_map_conj, Matrix.map_mul])
    rw [prod_a a _ ha (hY g hg hd).2 i.val hi] at e
    exact e

end
end SemistablePeriodColumn
end PeriodModule
end
