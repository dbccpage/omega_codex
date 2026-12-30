import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.RootsOfUnityResidues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.Triangularisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.CyclotomicTwist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.LinearPath
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.TangentBoundIdeals
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentComponents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.FrobeniusMonodromyRelation
section

open scoped TensorProduct Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace SemistableLatticeDatum

open Classical in
theorem weightDiagonal_inclusion_trans {E E₁ E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁] (h : E ≤ E₁)
    (h' : E₁ ≤ E') {n : ℕ} (lam : Sg E → Fin n → ℕ) :
    Del lam (inc (h.trans h')) =
      Del (fun σ : Sg E₁ => lam (σ.comp (IntermediateField.inclusion h))) (inc h') := by
  have e : ∀ σ, xD (inc (h.trans h')) (eS E σ) = ∑ σ₁ : Sg E₁,
      if σ₁.comp (IntermediateField.inclusion h) = σ then xD (inc h') (eS E₁ σ₁) else 0 := fun σ => by
    rw [← inc_comp h h', ← xD_xD_eq_comp, deRham_component_decomposition.ext E E₁ h σ, map_sum]
    exact Finset.sum_congr rfl fun σ₁ _ => by split_ifs <;> simp
  simp only [Del, e]
  congr 1; funext l
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ₁ _ => by rw [Finset.sum_ite_eq]; simp

section shrink
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}

theorem galoisMonodromyDatum_inf {δ : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {H U : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) A} (g : GalN δ N H ρ) (hU : IsOpen (U : Set (Γ p))) : GalN δ N (H ⊓ U) ρ where
  mon := g.mon
  op := g.op.inter hU
  hom := fun a ha b hb => g.hom a ha.1 b hb.1
  one := fun x hx => g.one x hx.1
  cont := fun k => by
    obtain ⟨V, v1, v2⟩ := g.cont k
    exact ⟨V, v1, fun x hx hx' => v2 x hx hx'.1⟩
  inv := fun x hx => g.inv x hx.1
  fixN := fun x hx => g.fixN x hx.1
  fixγ := fun x hx => g.fixγ x hx.1
  fixE := fun x hx => g.fixE x hx.1
end shrink

def reindexWeights {E E₁ E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁] {h : E ≤ E₁}
    {h' : E₁ ≤ E'} {n : ℕ} {lam : Sg E → Fin n → ℕ} (δ : Dat lam (inc (h.trans h'))) :
    Dat (fun σ : Sg E₁ => lam (σ.comp (IntermediateField.inclusion h))) (inc h') :=
  ⟨δ.P, δ.Q, δ.c, δ.PQ, δ.A0, δ.phi, δ.sm, δ.γ, δ.M, by rw [← weightDiagonal_inclusion_trans]; exact δ.lat⟩

theorem exists_galoisMonodromyDatum_reindexWeights {E E₁ E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁] {h : E ≤ E₁}
    {h' : E₁ ≤ E'} {n : ℕ} {lam : Sg E → Fin n → ℕ} {δ : Dat lam (inc (h.trans h'))}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E')}
    (g : GalN δ N H ρ) : ∃ H' : Subgroup (Γ p), GalN (reindexWeights (h := h) (h' := h') δ) N H' ρ := by
  obtain ⟨U, u1, u2⟩ := exists_open_subgroup_fix_embeddings E₁
  have g' := galoisMonodromyDatum_inf g u1
  exact ⟨H ⊓ U, ⟨⟨g'.mon.nil, g'.mon.sm, g'.mon.rel⟩, g'.op, g'.hom, g'.one, g'.cont, g'.inv, g'.fixN, g'.fixγ,
    fun x hx => u2 x hx.2⟩⟩

theorem rebasing_aux : T.Reb p := by
  intro E E₁ E' _ _ h h' n lam δ _
  refine ⟨reindexWeights (h := h) (h' := h') δ, rfl, rfl, fun N J ρ hA κ m => ?_⟩
  obtain ⟨δ'', H, ρ'', e1, e2, g, r⟩ := hA κ m
  obtain ⟨H', g'⟩ := exists_galoisMonodromyDatum_reindexWeights (h := h) (h' := h') g
  exact ⟨reindexWeights (h := h) (h' := h') δ'', H', ρ'', e1, e2, g', r⟩


theorem dvd_of_norm {E : PadicCoeffField p} (x : OE E) (k : ℕ) (hx : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k) :
    (p : OE E) ^ k ∣ x := by
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set c : OE E := (p : OE E) ^ k with hc
  have cv : (c : Qp p) = (p : Qp p) ^ k := by simp [hc]
  have c0 : (c : Qp p) ≠ 0 := by rw [cv]; exact pow_ne_zero _ hp
  refine ⟨⟨(x : Qp p) / c, div_mem x.2.1 c.2.1, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, cv, norm_pow]
    exact div_le_one_of_le₀ hx (by positivity)
  · change (x : Qp p) = c * ((x : Qp p) / c)
    rw [mul_div_cancel₀ _ c0]

theorem exists_open_subgroup_congr_one_mod_p_pow {E : PadicCoeffField p} {n : ℕ} {H : Subgroup (Γ p)} (ρ : Γ p → GL (Fin n) (OE E))
    (hr : IsRepL H (toL ρ)) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ i j, (p : OE E) ^ k ∣ ((ρ g).val - 1) i j := by
  have e1 : toL ρ 1 = 1 := by
    have := hr.2.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) k
  have hc : ∀ i j, ContinuousAt (fun g => (toL ρ g).val i j) 1 := fun i j =>
    (continuousOn_pi.1 (continuousOn_pi.1 hr.2.2 i) j).continuousAt (hr.1.mem_nhds H.one_mem)
  have hs : {g : Γ p | ∀ i j, ‖(toL ρ g).val i j - (toL ρ 1).val i j‖ ≤ ‖(p : Qp p)‖ ^ k} ∈ nhds 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      filter_upwards [(hc i j).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hp)] with g hg
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hg
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hs
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg _ i j => dvd_of_norm _ k ?_⟩
  have h4 := h3 hg i j
  rw [e1] at h4
  convert h4 using 2
  simp only [Matrix.sub_apply, toL, Matrix.GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

theorem nil_smul {R : Type} [CommRing R] {n : ℕ} {N : Matrix (Fin n) (Fin n) R} (hN : IsNilpotent N) (a : R) :
    IsNilpotent (a • N) := by
  obtain ⟨k, hk⟩ := hN
  exact ⟨k, by rw [_root_.smul_pow, hk, smul_zero]⟩

theorem nexp_smul_mul_of_isNilpotent (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsNilpotent N) (a b : R) :
    nilpotentExp (a • N) * nilpotentExp (b • N) = nilpotentExp ((a + b) • N) := by
  rw [add_smul, hE.add R n _ _ hf (nil_smul hN a) (nil_smul hN b)
    (((Commute.refl N).smul_left a).smul_right b)]

theorem nilpotentExp_neg_smul_mul_self (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {n : ℕ}
    {N : Matrix (Fin n) (Fin n) R} (hN : IsNilpotent N) (a : R) :
    nilpotentExp ((-a) • N) * nilpotentExp (a • N) = 1 := by
  rw [nexp_smul_mul_of_isNilpotent hE hf hN, neg_add_cancel, zero_smul, hE.zero]

theorem matrix_map_smul_ringHom₇ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (a : R)
    (N : Matrix (Fin n) (Fin n) R) : (a • N).map f = f a • N.map f := by
  ext i j; simp

theorem map_nilpotentExp_smul (hE : T.NilpotentExpLaws p) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {n : ℕ} {N : Matrix (Fin n) (Fin n) R} (hN : IsNilpotent N)
    (a : R) : (nilpotentExp (a • N)).map f = nilpotentExp (f a • N.map f) := by
  rw [hE.map R S f n _ hf (nil_smul hN a), matrix_map_smul_ringHom₇]

theorem lattice_map_mul_of_rational_map_mul {E : PadicCoeffField p} {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) {x y : Γ p}
    (h : toL ρ (x * y) = toL ρ x * toL ρ y) : ρ (x * y) = ρ x * ρ y := by
  have h' : Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ (x * y)) =
      Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ x * ρ y) := by rw [map_mul]; exact h
  exact Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun M : GL (Fin n) (Qp p) => M.val i j) h'))


theorem cc_phi {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f : SemistablePeriodRing₂ p A) :
    (fSp p A f).coeff 0 = fB A (f.coeff 0) := by
  have : (constantCoeff : SemistablePeriodRing₂ p A →+* BmaxPlusWithCoefficients p A).comp (fSp p A) = (fB A).comp constantCoeff :=
    Polynomial.ringHom_ext (fun a => by simp [fSp]) (by simp [fSp])
  simpa using RingHom.congr_fun this f

theorem cc_mul {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) :
    (X * Y).map (fun f => f.coeff 0) = X.map (fun f => f.coeff 0) * Y.map (fun f => f.coeff 0) := by
  ext i j; simp [Matrix.mul_apply, Polynomial.mul_coeff_zero]

theorem inc_refl (E : PadicCoeffField p) : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := AlgHom.ext fun _ => rfl

theorem dat_of (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
    (H : Subgroup (Γ p)) (ho : IsOpen (H : Set (Γ p))) (hfE : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a)
    (ρ : Γ p → GL (Fin n) (OE E)) (P0 Q0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ)
    (hPQ : P0 * Q0 = tB p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _)) (a : GL (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (hphi : P0.map (mφ p (OE E)).B = P0 * a.val) (hsm : ∀ i j, Smooth (fun g => (mσ (OE E) g).B) (a.val i j))
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (hN : IsNilpotent N) (hfix : ∀ g ∈ H, N.map (gB _ g) = N)
    (hinv : ∀ g ∈ H, (ρ g).val.map (aB _) * P0.map (gB _ g) = P0 * rexp N g) :
    ∃ (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc (le_refl E))), δ.P = P0 ∧ δ.A0 = a ∧ TwFix N H δ.γ.val := by
  have hc : Coef p (OE E) := ((bas p).N.fin E inferInstance).1
  have hD : T.DeRhamRingEmbedding p (OE E) := (bas p).D _ hc
  have fB' := fun i => ((hE.facB (OE E) i).1)
  have fD' := fun i => ((hE.facB (OE E) i).2 hc)
  obtain ⟨ι, hι⟩ : ∃ ι : BmaxPlusWithCoefficients p (OE E) →+* BdRPlusWithCoefficients p (OE E), ⇑ι = iota p (OE E) := ⟨ιH hD, ιH_eq hD⟩
  obtain ⟨l, -, hl⟩ := hC.ell
  obtain ⟨L, hL⟩ : ∃ L, L = jD p (OE E) l := ⟨_, rfl⟩
  have hgL : ∀ g, gD (OE E) g L = L + ι (logKummerCocycle (OE E) g) := fun g => by rw [hL, hl _ hc, hι]
  have hNi : IsNilpotent (N.map ι) := hN.map ι.mapMatrix
  have hgN : ∀ g ∈ H, (N.map ι).map (gD _ g) = N.map ι := fun g hg => by
    conv_rhs => rw [← hfix g hg]
    ext i j; simp [← hD.iota_σ, hι]
  have hgP : ∀ g, (P0.map ι).map (gD _ g) = (P0.map (gB _ g)).map ι := fun g => by
    ext i j; simp [← hD.iota_σ, hι]
  have hgE : ∀ g ∈ H, (nilpotentExp ((-L) • N.map ι)).map (gD _ g) = nilpotentExp ((-(L + ι (logKummerCocycle _ g))) • N.map ι) :=
    fun g hg => by rw [map_nilpotentExp_smul hE _ fD' hNi, map_neg, hgL, hgN g hg]
  have hrx : ∀ g, (rexp N g).map ι = nilpotentExp (ι (logKummerCocycle _ g) • N.map ι) := fun g => map_nilpotentExp_smul hE ι fB' hN _
  obtain ⟨v, hv⟩ := hD.iota_t
  rw [← hι] at hv
  obtain ⟨lam, γ, M, -, l2, l3⟩ := step_two (bdRPlusProperties_holds p) (bas p).C (core (bdRPlusProperties_holds p)) hD H ho hfE
    ((P0.map ι) * nilpotentExp ((-L) • N.map ι)) (nilpotentExp (L • N.map ι) * ((v : BdRPlusWithCoefficients p (OE E)) ^ c • Q0.map ι)) c (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp _), nilpotentExp_neg_smul_mul_self hE fD' hNi, Matrix.one_mul,
        Matrix.mul_smul, ← Matrix.map_mul, hPQ, map_smul_one, smul_smul, map_pow, ← mul_pow, mul_comm,
        hv, Matrix.map_one _ (map_zero _) (map_one _)])
    fun g hg => ⟨Matrix.GeneralLinearGroup.map (ι.comp (aB _)) (ρ g), by
      change ((ρ g).val.map (aB _)).map ι * _ = _
      rw [Matrix.map_mul, hgP, hgE g hg, ← Matrix.mul_assoc, ← Matrix.map_mul, hinv g hg,
        Matrix.map_mul, hrx, Matrix.mul_assoc, nexp_smul_mul_of_isNilpotent hE fD' hNi, show ι (logKummerCocycle _ g) + -(L + ι (logKummerCocycle _ g)) = -L by ring]⟩
  let U1 : (Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E)))ˣ := ⟨nilpotentExp ((-L) • N.map ι), nilpotentExp (L • N.map ι),
    nilpotentExp_neg_smul_mul_self hE fD' hNi L, by simpa using nilpotentExp_neg_smul_mul_self hE fD' hNi (-L)⟩
  refine ⟨lam, ⟨P0, Q0, c, hPQ, a, hphi, hsm, U1 * γ, M, ?_⟩, rfl, rfl, fun g hg => ?_⟩
  · rw [inc_refl, ← hι, Units.val_mul, ← l3, Matrix.mul_assoc]
  · change (rexp N g).map (iota p _) * (nilpotentExp ((-L) • N.map ι) * γ.val).map (gD _ g) =
      nilpotentExp ((-L) • N.map ι) * γ.val
    rw [← hι, Matrix.map_mul, hgE g hg, l2 g hg, hrx, ← Matrix.mul_assoc, nexp_smul_mul_of_isNilpotent hE fD' hNi,
      show ι (logKummerCocycle _ g) + -(L + ι (logKummerCocycle _ g)) = -L by ring]

end SemistableLatticeDatum
open SemistableLatticeDatum in
theorem startN (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hIv : T.PeriodInvariants₂ p) (hIP : T.SemistableIntegralPeriods p) (_hW : T.WeilDeligneLaws p)
    (hRe : T.MonodromyDatumPoints p) (_hR : T.OrbitConnectedBasicLaws p) (hA : T.AttachedDatumLaws p) : T.StartN p := by
  intro n h H ρ J hS hI hT
  have hR : IsRepL H ρ := hS.1.1
  obtain ⟨K, hK, rfl⟩ := (trans p).fixed H hR.1
  obtain ⟨E, ρ', -, hEf, hρ⟩ := (trans p).fld n _ ρ hR hI K hK
  have res := fun (H' : Subgroup (Γ p)) (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ K.fixingSubgroup) =>
    (local_admissibility_laws p).res n K.fixingSubgroup H' ρ (toL ρ') 1 1 ho (fun g hg => by simpa using hle hg)
      (fun g hg => by simpa using hρ g (hle hg))
  have hSS : SSt K.fixingSubgroup (toL ρ') := (res _ K.fixingSubgroup_isOpen le_rfl).2.1 hS.1
  have hWt : PerfectRingCohomology.Wt K.fixingSubgroup (toL ρ') (Set.Icc 0 h) := fun γ i hne =>
    hS.2 γ i (by rwa [hodgeTateSpace_congr' hρ] at hne)
  obtain ⟨P, Q, hP, hPQ⟩ := ((hIP E n h _ ρ' hEf hSS.1).1).2 ⟨hSS, hWt⟩
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  obtain ⟨a, N, e1, -, hnil, hrel, hK0, -, hinv⟩ := hIv.phi (OE E) K n h ρ' P Q ff hK hP hPQ
  have iv := BreuilKisin.iv' p (OE E) K ff hK
  have fixK : ∀ b ∈ K0 (OE E) K, ∀ g ∈ K.fixingSubgroup, gB _ g b = b := fun b hb => (iv.fix b hb).2.2
  have smK : ∀ b ∈ K0 (OE E) K, Smooth (fun g => (mσ (OE E) g).B) b := fun b hb =>
    ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fixK b hb⟩
  have hPQ0 : P.map (fun f => f.coeff 0) * Q.map (fun f => f.coeff 0) = tB p (OE E) ^ h • (1 : Matrix _ _ _) := by
    rw [← cc_mul, hPQ]
    ext i j
    simp [Matrix.one_apply, tSp]
    split_ifs
    · rw [← Polynomial.C_pow, Polynomial.coeff_C_zero]
    · rfl
  have hphi0 : (P.map fun f => f.coeff 0).map (mφ p (OE E)).B = (P.map fun f => f.coeff 0) * a.val := by
    have k := congrArg (fun M => M.map fun f => f.coeff 0) e1
    simp only [cc_mul] at k
    convert k using 2
    · ext i j; simp [cc_phi]
    · ext i j; simp
  have hfix : ∀ g ∈ K.fixingSubgroup, N.map (gB _ g) = N := fun g hg => by
    ext i j; exact fixK _ (hK0 i j).2.2 g hg
  obtain ⟨U, u1, u2⟩ := exists_open_subgroup_fix_embeddings E
  obtain ⟨U1, v1, v2⟩ := exists_open_subgroup_congr_one_mod_p_pow ρ' hSS.1 1
  obtain ⟨lam, δ, d1, d2, d3⟩ := dat_of hE hC (K.fixingSubgroup ⊓ U) (K.fixingSubgroup_isOpen.inter u1)
    (fun g hg => u2 g hg.2) ρ' _ _ h hPQ0 a hphi0 (fun i j => smK _ (hK0 i j).1) N hnil
    (fun g hg => hfix g hg.1) (fun g hg => hinv g hg.1)
  have ho : IsOpen ((K.fixingSubgroup ⊓ U ⊓ U1 : Subgroup (Γ p)) : Set (Γ p)) :=
    (K.fixingSubgroup_isOpen.inter u1).inter v1
  have hg : GalN δ N (K.fixingSubgroup ⊓ U ⊓ U1) ρ' :=
    { mon := ⟨hnil, fun i j => smK _ (hK0 i j).2.2, by rw [d2]; exact hrel⟩
      op := ho
      hom := fun x hx y hy => lattice_map_mul_of_rational_map_mul ρ' (hSS.1.2.1 x hx.1.1 y hy.1.1)
      one := fun g hg i j => by have := v2 g hg.2 hg.1.1 i j; rwa [pow_one] at this
      cont := fun k => by
        obtain ⟨V, w1, w2⟩ := exists_open_subgroup_congr_one_mod_p_pow ρ' hSS.1 k
        exact ⟨V, w1, fun g hg hg' => w2 g hg hg'.1.1⟩
      inv := fun g hg => by rw [d1]; exact hinv g hg.1.1
      fixN := fun g hg => hfix g hg.1.1
      fixγ := fun g hg => d3 g hg.1
      fixE := fun g hg => u2 g hg.1.2 }
  have hTy : TyL J (K.fixingSubgroup ⊓ U ⊓ U1) (toL ρ') := by
    obtain ⟨r, hr⟩ := hT
    exact ⟨_, (res _ ho (inf_le_left.trans inf_le_left)).2.2.2.2 r _ hr⟩
  have hReal := hRe n E E (le_refl E) lam δ N _ ρ' hEf hg
  refine ⟨E, hEf, lam, δ, N, hg.mon, (hReal.2.2.2 J).2 hTy, ?_⟩
  exact hA.left E E (le_refl E) n lam δ N J (toL ρ') ρ (hA.gal E E (le_refl E) n lam δ N J _ ρ' hg)
    (.single (.inl ⟨K.fixingSubgroup, 1, hS.1, hT, hI, isIntegralRepOn_toAlgClosure _ _, fun g hg => by simp [hρ g hg]⟩))

theorem rebasing_of_attached_datum_laws (_hA : T.AttachedDatumLaws p) : T.Reb p := SemistableLatticeDatum.rebasing_aux

end
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility.BlockFrobeniusMatrix
open Matrix
variable {T : Type} [CommRing T] {m : ℕ}

def adjacentBlockMatrix (m l : ℕ) (S : Matrix (Fin 2) (Fin 2) T) : Matrix (Fin m) (Fin m) T := Matrix.of fun i k =>
  if i.val = l then (if k.val = l then S 0 0 else if k.val = l + 1 then S 0 1 else 0)
  else if i.val = l + 1 then (if k.val = l then S 1 0 else if k.val = l + 1 then S 1 1 else 0)
  else if i = k then 1 else 0

theorem sum_two {l : ℕ} (hl : l + 1 < m) (f : Fin m → T) (x y : T) :
    ∑ k : Fin m, (if k.val = l then x else if k.val = l + 1 then y else 0) * f k =
      x * f ⟨l, by omega⟩ + y * f ⟨l + 1, hl⟩ := by
  have e : ∀ k : Fin m, (if k.val = l then x else if k.val = l + 1 then y else 0) * f k =
      (if k = ⟨l, by omega⟩ then x * f k else 0) + (if k = ⟨l + 1, hl⟩ then y * f k else 0) := by
    intro k
    by_cases h1 : k.val = l
    · have : k ≠ ⟨l + 1, hl⟩ := fun h => by rw [h] at h1; simp at h1
      simp [h1, this, Fin.ext_iff]
    · by_cases h2 : k.val = l + 1
      · simp [h1, h2, Fin.ext_iff]
      · simp [h1, h2, Fin.ext_iff]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

theorem blk_mul_apply {l : ℕ} (hl : l + 1 < m) (S : Matrix (Fin 2) (Fin 2) T)
    (X : Matrix (Fin m) (Fin m) T) (i j : Fin m) : (adjacentBlockMatrix m l S * X) i j =
      if i.val = l then S 0 0 * X ⟨l, by omega⟩ j + S 0 1 * X ⟨l + 1, hl⟩ j
      else if i.val = l + 1 then S 1 0 * X ⟨l, by omega⟩ j + S 1 1 * X ⟨l + 1, hl⟩ j
      else X i j := by
  rw [Matrix.mul_apply]
  by_cases h1 : i.val = l
  · simp only [adjacentBlockMatrix, Matrix.of_apply, h1, if_true]; exact sum_two hl (fun k => X k j) _ _
  · by_cases h2 : i.val = l + 1
    · simp only [adjacentBlockMatrix, Matrix.of_apply, if_neg h1, if_pos h2]; exact sum_two hl (fun k => X k j) _ _
    · simp only [adjacentBlockMatrix, Matrix.of_apply, h1, h2, if_false]
      simp

theorem blk_mul {l : ℕ} (hl : l + 1 < m) (S S' : Matrix (Fin 2) (Fin 2) T) :
    adjacentBlockMatrix m l S * adjacentBlockMatrix m l S' = adjacentBlockMatrix m l (S * S') := by
  ext i j
  rw [blk_mul_apply hl]
  simp only [adjacentBlockMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have a1 : ¬ (l + 1 = l) := by omega
  by_cases h1 : i.val = l <;> by_cases h2 : i.val = l + 1 <;> by_cases k1 : j.val = l <;>
    by_cases k2 : j.val = l + 1 <;> simp [h1, h2, k1, k2, a1] <;> first | omega | skip
  all_goals (try (rw [Fin.ext_iff]; omega))
  all_goals (try (intro h; rw [h] at h1 h2 ⊢; omega))

theorem blk_one (l : ℕ) : adjacentBlockMatrix m l (1 : Matrix (Fin 2) (Fin 2) T) = 1 := by
  ext i j
  simp only [adjacentBlockMatrix, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem blk_map {T' : Type} [CommRing T'] (f : T →+* T') (l : ℕ) (S : Matrix (Fin 2) (Fin 2) T) :
    (adjacentBlockMatrix m l S).map f = adjacentBlockMatrix m l (S.map f) := by
  ext i j
  simp only [adjacentBlockMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem diag_blk (l : ℕ) (d : Fin m → T) (S : Matrix (Fin 2) (Fin 2) T)
    (hd : ∀ i j : Fin m, i.val = l → j.val = l + 1 → d i = d j) :
    diagonal d * adjacentBlockMatrix m l S = adjacentBlockMatrix m l S * diagonal d := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [adjacentBlockMatrix, Matrix.of_apply]
  by_cases h1 : i.val = l <;> by_cases h2 : i.val = l + 1 <;> by_cases k1 : j.val = l <;>
    by_cases k2 : j.val = l + 1 <;> simp [h1, h2, k1, k2]
  all_goals first
    | (split_ifs with h <;> simp [h])
    | (rw [hd i j h1 k2]; ring)
    | (rw [hd j i k1 h2]; ring)
    | (rw [show i = j from Fin.ext (by omega)]; ring)
    | (intro h; subst h; ring)
    | omega
    | ring
    | skip

theorem blk_smul_one (l : ℕ) (x : T) : adjacentBlockMatrix m l (x • (1 : Matrix (Fin 2) (Fin 2) T)) =
    diagonal fun i => if i.val = l ∨ i.val = l + 1 then x else 1 := by
  ext i j
  simp only [adjacentBlockMatrix, Matrix.of_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

def twoByTwoBlock (a b u v : T) : Matrix (Fin 2) (Fin 2) T := !![-a, u; v, b]
def twoByTwoBlockNegAdjugate (a b u v : T) : Matrix (Fin 2) (Fin 2) T := !![-b, u; v, a]
theorem tblk_mul_twoByTwoBlockAdjugate (a b u v : T) : twoByTwoBlock a b u v * twoByTwoBlockNegAdjugate a b u v = (a * b + u * v) • (1 : Matrix (Fin 2) (Fin 2) T) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoBlock, twoByTwoBlockNegAdjugate, Matrix.mul_apply] <;> ring

variable (m G : ℕ)
def exps (k : ℕ) (i : Fin m) : ℕ :=
  if k % 2 = 0 then (if k / 2 + 1 < m ∧ i.val = k / 2 + 1 then k / 2 * G else i.val * G)
  else (m - 1) * G - (if k / 2 + 1 < m ∧ i.val = k / 2 then (k / 2 + 1) * G else i.val * G)
def componentBlockFactor (a b c : T) (α β : ℕ → T) (k : ℕ) : Matrix (Fin m) (Fin m) T :=
  if k / 2 + 1 < m then adjacentBlockMatrix m (k / 2) (if k % 2 = 0 then twoByTwoBlock a b (β (k / 2 + 1)) (α (k / 2 + 1)) else twoByTwoBlock a b c c)
  else 1
def componentBlockFactorAdjugate (a b c : T) (α β : ℕ → T) (k : ℕ) : Matrix (Fin m) (Fin m) T :=
  if k / 2 + 1 < m then adjacentBlockMatrix m (k / 2) (if k % 2 = 0 then twoByTwoBlockNegAdjugate a b (β (k / 2 + 1)) (α (k / 2 + 1)) else twoByTwoBlockNegAdjugate a b c c)
  else 1
def FrobeniusComponentMatrix (X a b c : T) (α β : ℕ → T) (U : Matrix (Fin m) (Fin m) T) (k : ℕ) : Matrix (Fin m) (Fin m) T :=
  diagonal (fun i => X ^ exps m G k i) * componentBlockFactor m a b c α β k * (if k = 0 then U else 1)
def exps' (k : ℕ) (i : Fin m) : ℕ :=
  (m - 1) * G - exps m G k i - (if k / 2 + 1 < m ∧ (i.val = k / 2 ∨ i.val = k / 2 + 1) then G else 0)
def ScaledInverseMatrix (X a b c : T) (α β : ℕ → T) (U' : Matrix (Fin m) (Fin m) T) (k : ℕ) : Matrix (Fin m) (Fin m) T :=
  (if k = 0 then U' else 1) * componentBlockFactorAdjugate m a b c α β k * diagonal (fun i => X ^ exps' m G k i)

variable {m G}
theorem frobeniusComponentMatrix_map {T' : Type} [CommRing T'] (f : T →+* T') (X a b c : T) (α β : ℕ → T)
    (U : Matrix (Fin m) (Fin m) T) (k : ℕ) :
    (FrobeniusComponentMatrix m G X a b c α β U k).map f = FrobeniusComponentMatrix m G (f X) (f a) (f b) (f c) (f ∘ α) (f ∘ β) (U.map f) k := by
  have e1 : (componentBlockFactor m a b c α β k).map f = componentBlockFactor m (f a) (f b) (f c) (f ∘ α) (f ∘ β) k := by
    unfold componentBlockFactor; split_ifs
    · rw [blk_map]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoBlock]
    · rw [blk_map]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoBlock]
    · exact Matrix.map_one _ (map_zero f) (map_one f)
  unfold FrobeniusComponentMatrix
  rw [Matrix.map_mul, Matrix.map_mul, e1, Matrix.diagonal_map (map_zero f)]
  congr 1
  · simp
  · split_ifs
    · rfl
    · exact Matrix.map_one _ (map_zero f) (map_one f)

theorem ex_le (k : ℕ) (i : Fin m) :
    exps m G k i + (if k / 2 + 1 < m ∧ (i.val = k / 2 ∨ i.val = k / 2 + 1) then G else 0) ≤ (m - 1) * G := by
  have hi : i.val * G ≤ (m - 1) * G := Nat.mul_le_mul_right _ (by omega)
  have a1 : k / 2 + 1 < m → (k / 2 + 1) * G ≤ (m - 1) * G := fun h => Nat.mul_le_mul_right _ (by omega)
  have e1 : (k / 2 + 1) * G = k / 2 * G + G := by ring
  have e2 : i.val = k / 2 → i.val * G = k / 2 * G := fun h => by rw [h]
  have e3 : i.val = k / 2 + 1 → i.val * G = (k / 2 + 1) * G := fun h => by rw [h]
  unfold exps
  generalize i.val * G = x at *
  generalize (k / 2 + 1) * G = y at *
  generalize k / 2 * G = z at *
  generalize (m - 1) * G = M at *
  split_ifs <;> omega

theorem componentBlockFactor_mul_adjugate (X a b c : T) (α β : ℕ → T) (hc : a * b + c * c = X ^ G)
    (hab : ∀ l, l < m → a * b + β l * α l = X ^ G) (k : ℕ) :
    componentBlockFactor m a b c α β k * componentBlockFactorAdjugate m a b c α β k =
      diagonal fun i => X ^ (if k / 2 + 1 < m ∧ (i.val = k / 2 ∨ i.val = k / 2 + 1) then G else 0) := by
  unfold componentBlockFactor componentBlockFactorAdjugate
  by_cases hb : k / 2 + 1 < m
  · rw [if_pos hb, if_pos hb, blk_mul hb]
    have : (if k % 2 = 0 then twoByTwoBlock a b (β (k / 2 + 1)) (α (k / 2 + 1)) else twoByTwoBlock a b c c) *
        (if k % 2 = 0 then twoByTwoBlockNegAdjugate a b (β (k / 2 + 1)) (α (k / 2 + 1)) else twoByTwoBlockNegAdjugate a b c c) =
        X ^ G • (1 : Matrix (Fin 2) (Fin 2) T) := by
      split_ifs
      · rw [tblk_mul_twoByTwoBlockAdjugate, hab _ hb]
      · rw [tblk_mul_twoByTwoBlockAdjugate, hc]
    rw [this, blk_smul_one]
    congr 1; ext i
    split_ifs with h1 h2 h2 <;> simp_all
  · rw [if_neg hb, if_neg hb, Matrix.mul_one]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply, hb]

theorem frobeniusComponentMatrix_mul_Bmat (X a b c : T) (α β : ℕ → T) (U U' : Matrix (Fin m) (Fin m) T) (hU : U * U' = 1)
    (hc : a * b + c * c = X ^ G) (hab : ∀ l, l < m → a * b + β l * α l = X ^ G) (k : ℕ) :
    FrobeniusComponentMatrix m G X a b c α β U k * ScaledInverseMatrix m G X a b c α β U' k = X ^ ((m - 1) * G) • (1 : Matrix (Fin m) (Fin m) T) := by
  have hu : (if k = 0 then U else 1) * (if k = 0 then U' else 1) = 1 := by split_ifs <;> simp [hU]
  unfold FrobeniusComponentMatrix ScaledInverseMatrix
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (if k = 0 then U else 1), hu, Matrix.one_mul, ← Matrix.mul_assoc (componentBlockFactor m a b c α β k),
    componentBlockFactor_mul_adjugate X a b c α β hc hab, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [if_true, mul_one]
    rw [← pow_add, ← pow_add]; congr 1
    have := ex_le (m := m) (G := G) k i
    unfold exps'
    generalize (m - 1) * G = M at *
    generalize exps m G k i = e at *
    omega
  · simp [h]

theorem blk_diag2 (l : ℕ) (x y : T) : adjacentBlockMatrix m l !![x, 0; 0, y] =
    diagonal fun i => if i.val = l then x else if i.val = l + 1 then y else 1 := by
  ext i j
  simp only [adjacentBlockMatrix, Matrix.of_apply, Matrix.diagonal_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem blk_isUnit {l : ℕ} (hl : l + 1 < m) (S S' : Matrix (Fin 2) (Fin 2) T) (h1 : S * S' = 1)
    (h2 : S' * S = 1) : IsUnit (adjacentBlockMatrix m l S) :=
  ⟨⟨adjacentBlockMatrix m l S, adjacentBlockMatrix m l S', by rw [blk_mul hl, h1, blk_one], by rw [blk_mul hl, h2, blk_one]⟩, rfl⟩

def hodgeExponents (m G k : ℕ) (i : Fin m) : ℕ := exps m G k i + (if k / 2 + 1 < m ∧ i.val = k / 2 then G else 0)

theorem ex_eq {k : ℕ} (hb : k / 2 + 1 < m) (i j : Fin m) (hi : i.val = k / 2) (hj : j.val = k / 2 + 1) :
    exps m G k i = exps m G k j := by
  unfold exps
  have e : ¬ (i.val = k / 2 + 1) := by omega
  have e' : ¬ (j.val = k / 2) := by omega
  simp only [hb, true_and, e, e', if_false, if_true, hj, hi]
  split_ifs <;> rfl

theorem tblk_eq_mul_mul (a b u v v' X : T) (hv : v * v' = 1) (h : a * b + u * v = X) :
    twoByTwoBlock a b u v = !![1, -a * v'; 0, 1] * !![X, 0; 0, 1] * !![0, v'; v, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoBlock, Matrix.mul_apply]
  · linear_combination (-a) * hv
  · linear_combination v' * h - u * hv

theorem frobeniusComponentMatrix_factorization (X a b c : T) (α β : ℕ → T) (U U' : Matrix (Fin m) (Fin m) T) (hU : U * U' = 1)
    (hU' : U' * U = 1) (hc : a * b + c * c = X ^ G) (hab : ∀ l, l < m → a * b + β l * α l = X ^ G)
    (hα : ∀ l, l < m → IsUnit (α l)) (hcu : IsUnit c) (k : ℕ) :
    ∃ H H' : Matrix (Fin m) (Fin m) T, IsUnit H ∧ IsUnit H' ∧
      FrobeniusComponentMatrix m G X a b c α β U k = H * diagonal (fun i => X ^ hodgeExponents m G k i) * H' := by
  have hUk : IsUnit (if k = 0 then U else 1) := by
    split_ifs
    · exact ⟨⟨U, U', hU, hU'⟩, rfl⟩
    · exact isUnit_one
  by_cases hb : k / 2 + 1 < m
  · obtain ⟨u, v, hv, hb'⟩ : ∃ u v : T, IsUnit v ∧ a * b + u * v = X ^ G ∧
        (if k % 2 = 0 then twoByTwoBlock a b (β (k / 2 + 1)) (α (k / 2 + 1)) else twoByTwoBlock a b c c) = twoByTwoBlock a b u v := by
      split_ifs
      · exact ⟨_, _, hα _ hb, hab _ hb, rfl⟩
      · exact ⟨_, _, hcu, hc, rfl⟩
    obtain ⟨v', hvv⟩ := hv.exists_right_inv
    have hv2 : v' * v = 1 := by rw [mul_comm]; exact hvv
    refine ⟨adjacentBlockMatrix m (k / 2) !![1, -a * v'; 0, 1], adjacentBlockMatrix m (k / 2) !![0, v'; v, b] * (if k = 0 then U else 1),
      blk_isUnit hb _ !![1, a * v'; 0, 1] ?_ ?_, (blk_isUnit hb _ !![-b, v'; v, 0] ?_ ?_).mul hUk, ?_⟩
    all_goals try (ext i j; fin_cases i <;> fin_cases j <;>
      (try simp [Matrix.mul_apply, Fin.sum_univ_two, hvv, hv2]) <;> (try ring))
    · unfold FrobeniusComponentMatrix componentBlockFactor
      rw [if_pos hb, hb'.2, tblk_eq_mul_mul a b u v v' _ hvv hb'.1, ← blk_mul hb, ← blk_mul hb,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        diag_blk _ _ _ (fun i j hi hj => by rw [ex_eq hb i j hi hj]),
        Matrix.mul_assoc (adjacentBlockMatrix _ _ _) (diagonal _), blk_diag2, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.mul_assoc]
      congr 2
      refine congrArg diagonal (funext fun i => ?_)
      unfold hodgeExponents
      by_cases h : i.val = k / 2
      · simp [h, hb, pow_add]
      · simp [h, hb]
  · refine ⟨1, if k = 0 then U else 1, isUnit_one, hUk, ?_⟩
    unfold FrobeniusComponentMatrix componentBlockFactor
    rw [if_neg hb, Matrix.one_mul, Matrix.mul_one]
    congr 2; ext i; simp [hodgeExponents, hb]

end SemistableCompatibility.BlockFrobeniusMatrix
end
section

open scoped Matrix

namespace SemistableCompatibility.FrobeniusPairProduct
open Matrix SemistableCompatibility.BlockFrobeniusMatrix
variable {T : Type} [CommRing T] {m G : ℕ}

theorem exists_perm_lamk_eq (k : ℕ) : ∃ π : Equiv.Perm (Fin m), ∀ i, hodgeExponents m G k i = (π i).val * G := by
  have hi : ∀ i : Fin m, i.val * G ≤ (m - 1) * G := fun i => Nat.mul_le_mul_right _ (by omega)
  have hr : ∀ i : Fin m, (m - 1 - i.val) * G = (m - 1) * G - i.val * G := fun i => Nat.sub_mul _ _ _
  by_cases hk : k % 2 = 0
  · by_cases hb : k / 2 + 1 < m
    · refine ⟨Equiv.swap ⟨k / 2, by omega⟩ ⟨k / 2 + 1, hb⟩, fun i => ?_⟩
      unfold hodgeExponents exps
      simp only [hk, if_true, hb, true_and]
      by_cases h1 : i.val = k / 2
      · have : i = ⟨k / 2, by omega⟩ := Fin.ext h1
        rw [this]
        simp [Equiv.swap_apply_left]; ring
      · by_cases h2 : i.val = k / 2 + 1
        · have : i = ⟨k / 2 + 1, hb⟩ := Fin.ext h2
          rw [this]
          simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]
          simp [h1, h2]
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      unfold hodgeExponents exps
      simp [hk, hb]
  · refine ⟨Fin.revPerm, fun i => ?_⟩
    unfold hodgeExponents exps
    simp only [hk, if_false, Fin.revPerm_apply, Fin.val_rev]
    rw [show m - (i.val + 1) = m - 1 - i.val by omega, hr]
    by_cases hb : k / 2 + 1 < m ∧ i.val = k / 2
    · rw [if_pos hb, if_pos hb, hb.2]
      have a1 : (k / 2 + 1) * G ≤ (m - 1) * G := Nat.mul_le_mul_right _ (by omega)
      have e1 : (k / 2 + 1) * G = k / 2 * G + G := by ring
      omega
    · rw [if_neg hb, if_neg hb, add_zero]

theorem map_lamk_univ_val (k : ℕ) :
    Finset.univ.val.map (hodgeExponents m G k) = Finset.univ.val.map fun i : Fin m => i.val * G := by
  obtain ⟨π, hπ⟩ := exists_perm_lamk_eq (m := m) (G := G) k
  rw [show hodgeExponents m G k = (fun i : Fin m => i.val * G) ∘ π from funext hπ, ← Multiset.map_map,
    Multiset.map_univ_val_equiv π]

variable (m G) in
def pairProductDiagonal (X c : T) (α β : ℕ → T) (j : ℕ) (i : Fin m) : T :=
  if j + 1 < m ∧ i.val = j then X ^ ((m - 1) * G - G) * (c * α (j + 1))
  else if j + 1 < m ∧ i.val = j + 1 then X ^ ((m - 1) * G - G) * (c * β (j + 1)) else X ^ ((m - 1) * G)

theorem ex_pair (j : ℕ) (i : Fin m) : exps m G (2 * j + 1) i + exps m G (2 * j) i =
    if j + 1 < m ∧ (i.val = j ∨ i.val = j + 1) then (m - 1) * G - G else (m - 1) * G := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  have h3 : 2 * j / 2 = j := by omega
  have h4 : 2 * j % 2 = 0 := by omega
  have hi : i.val * G ≤ (m - 1) * G := Nat.mul_le_mul_right _ (by omega)
  have a1 : j + 1 < m → (j + 1) * G ≤ (m - 1) * G := fun h => Nat.mul_le_mul_right _ (by omega)
  have e1 : (j + 1) * G = j * G + G := by ring
  have e2 : i.val = j → i.val * G = j * G := fun h => by rw [h]
  have e3 : i.val = j + 1 → i.val * G = (j + 1) * G := fun h => by rw [h]
  unfold exps
  simp only [h1, h2, h3, h4, if_true, one_ne_zero, if_false]
  generalize i.val * G = x at *
  generalize (j + 1) * G = y at *
  generalize j * G = z at *
  generalize (m - 1) * G = M at *
  split_ifs <;> omega

theorem frobeniusComponentMatrix_odd_mul_even (X c : T) (α β : ℕ → T) (U : Matrix (Fin m) (Fin m) T) (j : ℕ) :
    FrobeniusComponentMatrix m G X 0 0 c α β U (2 * j + 1) * FrobeniusComponentMatrix m G X 0 0 c α β U (2 * j) =
      diagonal (pairProductDiagonal m G X c α β j) * (if j = 0 then U else 1) := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  have h3 : 2 * j / 2 = j := by omega
  have h4 : 2 * j % 2 = 0 := by omega
  have h5 : (2 * j = 0) = (j = 0) := by simp
  unfold FrobeniusComponentMatrix componentBlockFactor
  simp only [h1, h2, h3, h4, h5, if_true, one_ne_zero, if_false, Matrix.mul_one, Nat.add_eq_zero_iff,
    and_false]
  by_cases hb : j + 1 < m
  · simp only [if_pos hb]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (diagonal _) (adjacentBlockMatrix m j _) (diagonal _),
      ← diag_blk j (fun i => X ^ exps m G (2 * j) i) (twoByTwoBlock 0 0 c c) (fun i i' hi hi' => by
        rw [ex_eq (G := G) (by omega : 2 * j / 2 + 1 < m) i i' (by omega) (by omega)]),
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (adjacentBlockMatrix m j (twoByTwoBlock 0 0 c c)), blk_mul hb,
      show twoByTwoBlock (0 : T) 0 c c * twoByTwoBlock 0 0 (β (j + 1)) (α (j + 1)) = !![c * α (j + 1), 0; 0, c * β (j + 1)] by
        ext a b; fin_cases a <;> fin_cases b <;> simp [twoByTwoBlock, Matrix.mul_apply],
      blk_diag2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    refine funext fun i => ?_
    have := ex_pair (m := m) (G := G) j i
    unfold pairProductDiagonal
    by_cases i1 : i.val = j
    · simp only [hb, i1, true_and, true_or, and_self, if_true] at this ⊢
      rw [← pow_add, this]
    · by_cases i2 : i.val = j + 1
      · have hne : j + 1 ≠ j := by omega
        simp only [hb, i2, true_and, and_self, if_true, if_false, hne, or_true] at this ⊢
        rw [← pow_add, this]
      · simp only [hb, i1, i2, true_and, or_self, if_false, false_and, mul_one] at this ⊢
        rw [← pow_add, this]
  · simp only [if_neg hb, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    refine funext fun i => ?_
    have := ex_pair (m := m) (G := G) j i
    simp only [hb, false_and, if_false] at this
    simp only [pairProductDiagonal, hb, false_and, if_false]
    rw [← pow_add, this]

theorem ofFn_rev {M : Type} (N : ℕ) (f : ℕ → M) :
    List.ofFn (fun t : Fin N => f (N - 1 - t.val)) = ((List.range N).map f).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]

theorem prod_pairs {M : Type} [Monoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range (2 * n)).map f).reverse.prod = ((List.range n).map fun j => f (2 * j + 1) * f (2 * j)).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih,
      List.singleton_append]
    simp only [mul_assoc]

theorem prod_frobeniusComponentMatrix (X c : T) (α β : ℕ → T) (U : Matrix (Fin m) (Fin m) T) (n : ℕ) (hn : 0 < n) :
    (List.ofFn fun t : Fin (2 * n) => FrobeniusComponentMatrix m G X 0 0 c α β U (2 * n - 1 - t.val)).prod =
      diagonal (fun i => ∏ j ∈ Finset.range n, pairProductDiagonal m G X c α β j i) * U := by
  rw [ofFn_rev (2 * n) (FrobeniusComponentMatrix m G X 0 0 c α β U), prod_pairs]
  simp only [frobeniusComponentMatrix_odd_mul_even]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [ih h]
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.prod_cons, List.prod_nil, mul_one, Nat.ne_of_gt h, if_false, Finset.prod_range_succ]
      rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2; funext i; ring

theorem pow_cancel {X : T} (hX : ∀ y : T, X * y = 0 → y = 0) (k : ℕ) {y z : T} (h : X ^ k * y = X ^ k * z) :
    y = z := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (sub_eq_zero.1 (hX _ ?_))
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ', h, sub_self]

theorem prod_ite_range (n i : ℕ) (x y : T) :
    ∏ j ∈ Finset.range n, (if j = i then x else y) = if i < n then x * y ^ (n - 1) else y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    rcases lt_trichotomy i n with h | h | h
    · rw [if_pos h, if_pos (by omega : i < n + 1), if_neg (by omega : n ≠ i)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    · subst h; rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), if_pos rfl, Nat.add_sub_cancel]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ]

theorem pow_mul_prod_pairProductDiagonal {X : T} (hX : ∀ y : T, X * y = 0 → y = 0) {g n : ℕ} (hn : 0 < n) (hm : m ≤ n + 1)
    (α β : ℕ → T) (hb0 : β 0 = X ^ g) (ham : α m = X ^ g) (i : Fin m) :
    X ^ (2 * g) * ∏ j ∈ Finset.range n, pairProductDiagonal m (2 * g) X (X ^ g) α β j i =
      X ^ ((m - 1) * (2 * g) * n) * (α (i.val + 1) * β i.val) := by
  set M := (m - 1) * (2 * g) with hM
  let s : ℕ → T := fun j => if j + 1 < m ∧ i.val = j then α (j + 1)
    else if j + 1 < m ∧ i.val = j + 1 then β (j + 1) else X ^ g
  have h1 : ∀ j, X ^ g * pairProductDiagonal m (2 * g) X (X ^ g) α β j i = X ^ M * s j := by
    intro j
    simp only [pairProductDiagonal, s]
    by_cases hb : j + 1 < m
    · have e : X ^ g * X ^ (M - 2 * g) * X ^ g = X ^ M := by
        have : 2 * g ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ (by omega)
        rw [← pow_add, ← pow_add]; congr 1; omega
      by_cases a1 : i.val = j
      · simp only [hb, a1, and_self, if_true]; rw [← e]; ring
      · by_cases a2 : i.val = j + 1
        · have hne : (j + 1 = j) = False := by simp
          simp only [hb, a2, hne, and_self, and_false, if_true, if_false]; rw [← e]; ring
        · simp only [hb, a1, a2, and_false, if_false]; ring
    · simp only [hb, false_and, if_false]; ring
  have h2 : ∀ j, X ^ g * s j = (if j = i.val then α (i.val + 1) else X ^ g) *
      (if j + 1 = i.val then β i.val else X ^ g) := by
    intro j
    simp only [s]
    by_cases a1 : j = i.val
    · rw [a1]
      have hne : (i.val + 1 = i.val) = False := by simp
      by_cases hb : i.val + 1 < m
      · simp only [hb, and_self, if_true, hne, if_false]; ring
      · have : i.val + 1 = m := by omega
        simp only [hb, false_and, if_false, if_true, hne]; rw [this, ham]
    · by_cases a2 : j + 1 = i.val
      · simp [a1, a2, Ne.symm a1]; try ring
      · simp [a1, a2, Ne.symm a1, Ne.symm a2]
  have ht : X ^ g * ∏ j ∈ Finset.range n, (if j = i.val then α (i.val + 1) else X ^ g) =
      α (i.val + 1) * X ^ (g * n) := by
    rw [prod_ite_range]
    split_ifs with h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    · rw [show i.val + 1 = m by omega, ham]; ring
  have hu : X ^ g * ∏ j ∈ Finset.range n, (if j + 1 = i.val then β i.val else X ^ g) =
      β i.val * X ^ (g * n) := by
    by_cases h0 : i.val = 0
    · rw [h0, hb0]
      simp only [Nat.add_one_ne_zero, if_false, Finset.prod_const, Finset.card_range]; ring
    · rw [Finset.prod_congr rfl (fun j _ => show (if j + 1 = i.val then β i.val else X ^ g) =
        (if j = i.val - 1 then β i.val else X ^ g) by
          by_cases h : j = i.val - 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]), prod_ite_range, if_pos (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
  have k1 := Finset.prod_congr rfl (fun j (_ : j ∈ Finset.range n) => h1 j)
  have k2 := Finset.prod_congr rfl (fun j (_ : j ∈ Finset.range n) => h2 j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at k1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at k2
  refine pow_cancel hX (2 * g * n) ?_
  linear_combination (X ^ (g * n) * X ^ (2 * g)) * k1 + ((X ^ M) ^ n * X ^ (2 * g)) * k2 +
    ((X ^ M) ^ n * X ^ g * ∏ j ∈ Finset.range n, (if j + 1 = i.val then β i.val else X ^ g)) * ht +
    ((X ^ M) ^ n * α (i.val + 1) * X ^ (g * n)) * hu

end SemistableCompatibility.FrobeniusPairProduct
end
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.DiagonalLangTheorem
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def pFlatRoot : Fl p := (frobeniusEquiv (Fl p) p).symm (pb p)
theorem pFlatRoot_pow : pFlatRoot p ^ p = pb p := by
  have := frobenius_apply_frobeniusEquiv_symm (Fl p) p (pb p)
  rwa [frobenius_def] at this
theorem pFlatRoot_ne_zero : pFlatRoot p ≠ 0 := fun h => pFlat_ne_zero₇ (p := p) (by rw [← pFlatRoot_pow, h, zero_pow (Fact.out : p.Prime).ne_zero])
theorem norm_pFlatRoot_lt_one : nF (pFlatRoot p) < 1 := by
  have h1 := tiltNorm_pFlat_lt_one₂ (fl1 (p := p))
  rw [← pFlatRoot_pow, tiltNorm_map_pow] at h1
  by_contra h
  exact absurd h1 (not_lt.2 (one_le_pow₀ (not_lt.1 h)))

variable (p) in
def wAinf (G : ℕ) : Ainf p := ∑ k ∈ Finset.range G,
  ((G.choose (k + 1) : ℕ) : Ainf p) * (p : Ainf p) ^ (G - (k + 1)) * (-1) ^ (k + 1) * tm (pb p) ^ k

theorem xi_pow (G : ℕ) : xi p ^ G = (p : Ainf p) ^ G + tm (pb p) * wAinf p G := by
  rw [xi, sub_eq_neg_add, add_pow, Finset.sum_range_succ', wAinf, Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow, pow_succ]
  ring

variable (p) in
def aAinf : Ainf p := tm (pFlatRoot p)
variable (p) in
def bAinf (G : ℕ) : Ainf p := tm (pFlatRoot p) ^ (p - 1) * wAinf p G

theorem ab_eq (G : ℕ) : aAinf p * bAinf p G + (p : Ainf p) ^ G = xi p ^ G := by
  rw [xi_pow, aAinf, bAinf, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
    ← tiltTeichmuller_pow, pFlatRoot_pow]
  ring

theorem proj_aAinf_eq_zero : piA p (aAinf p) = 0 := by
  rw [aAinf, PadicHodge.O.ainfProj_teichmuller, PadicHodge.O.pi0_small.2 norm_pFlatRoot_lt_one, PadicHodge.O.teichmuller_ainf_zero]
theorem proj_bAinf_eq_zero (G : ℕ) : piA p (bAinf p G) = 0 := by
  have : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [bAinf, map_mul, map_pow, ← aAinf, proj_aAinf_eq_zero, zero_pow this, zero_mul]

theorem c0_a : c0 (aAinf p) = pFlatRoot p := coeffZero_teichmuller _
theorem c0_w {G : ℕ} (hG : 0 < G) (he : Even G) : c0 (wAinf p G) ≠ 0 := by
  intro h
  have := congrArg c0 (xi_pow (p := p) G)
  rw [map_pow, cc_xi, map_add, map_mul, h, mul_zero, add_zero, map_pow, map_natCast, CharP.cast_eq_zero,
    zero_pow hG.ne', he.neg_pow] at this
  exact pFlat_ne_zero₇ (pow_eq_zero_iff hG.ne' |>.1 this)
theorem c0_b {G : ℕ} (hG : 0 < G) (he : Even G) : c0 (bAinf p G) ≠ 0 := by
  rw [bAinf, map_mul, map_pow, coeffZero_teichmuller]
  exact mul_ne_zero (pow_ne_zero _ pFlatRoot_ne_zero) (c0_w hG he)

theorem lang_diag {F : ℕ} [NeZero F] (c : ZMod F → Fl p) (hc : ∀ ψ, c ψ ≠ 0) :
    ∃ z : ZMod F → Fl p, (∀ ψ, z ψ ≠ 0) ∧ ∀ ψ, z (ψ - 1) ^ p = z ψ * c ψ := by
  set fr := frobeniusEquiv (Fl p) p
  let K : ℕ → Fl p := fun k => Nat.rec 1 (fun k Kk => fr.symm (Kk * c (-(k : ZMod F)))) k
  have K0 : ∀ k, K k ≠ 0 := by
    intro k
    induction k with
    | zero => exact one_ne_zero
    | succ k ih => exact (map_ne_zero_iff fr.symm fr.symm.injective).2 (mul_ne_zero ih (hc _))
  have hq : p ^ F - 1 ≠ 0 := by
    have := Nat.one_lt_pow (NeZero.ne F) (Fact.out : p.Prime).one_lt; omega
  obtain ⟨t, ht⟩ := (fl1 (p := p)).root (Polynomial.X ^ (p ^ F - 1) - Polynomial.C (K F))
    (Polynomial.monic_X_pow_sub_C _ hq) (by rw [Polynomial.natDegree_X_pow_sub_C]; omega)
  have ht' : t ^ (p ^ F - 1) = K F := by simpa [sub_eq_zero] using ht
  have t0 : t ≠ 0 := fun h => K0 F (by rw [← ht', h, zero_pow hq])
  let u : ℕ → Fl p := fun k => Nat.rec (t ^ p ^ F) (fun k uk => fr.symm (uk * c (-(k : ZMod F)))) k
  have usucc : ∀ k, u (k + 1) = fr.symm (u k * c (-(k : ZMod F))) := fun k => rfl
  have uform : ∀ k, u k = fr.symm^[k] (t ^ p ^ F) * K k := by
    intro k
    induction k with
    | zero => simp [u, K]
    | succ k ih =>
      rw [usucc, ih, Function.iterate_succ_apply', show K (k + 1) = fr.symm (K k * c (-(k : ZMod F))) from rfl,
        ← map_mul, mul_assoc]
  have iter : ∀ k, fr.symm^[k] (t ^ p ^ k) = t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius, ih]
  have uF : u F = t ^ p ^ F := by
    rw [uform, iter, ← ht', ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
  have hu0 : ∀ k, u k ≠ 0 := by
    intro k
    induction k with
    | zero => exact pow_ne_zero _ t0
    | succ k ih => rw [usucc]; exact (map_ne_zero_iff fr.symm fr.symm.injective).2 (mul_ne_zero ih (hc _))
  have upow : ∀ k, u (k + 1) ^ p = u k * c (-(k : ZMod F)) := fun k => by
    rw [usucc, ← frobenius_def]; exact frobenius_apply_frobeniusEquiv_symm _ _ _
  refine ⟨fun ψ => u (-ψ).val, fun ψ => hu0 _, fun ψ => ?_⟩
  have hkF : (-ψ).val < F := ZMod.val_lt _
  have e1 : -(ψ - 1) = (((-ψ).val + 1 : ℕ) : ZMod F) := by push_cast; rw [ZMod.natCast_zmod_val]; ring
  have e2 : -(((-ψ).val : ℕ) : ZMod F) = ψ := by rw [ZMod.natCast_zmod_val, neg_neg]
  simp only
  rw [e1, ZMod.val_natCast]
  rcases Nat.lt_or_ge ((-ψ).val + 1) F with h | h
  · rw [Nat.mod_eq_of_lt h, upow, e2]
  · have h' : (-ψ).val + 1 = F := by omega
    have e3 : u 0 = u F := by rw [uF]; rfl
    have := upow (-ψ).val
    rw [h'] at this
    rw [h', Nat.mod_self, e3, this, e2]

end
end SemistableCompatibility.DiagonalLangTheorem
end
section

open scoped Matrix

namespace SemistableCompatibility.FrobeniusComponentEntries
open Matrix SemistableCompatibility.BlockFrobeniusMatrix
variable {R : Type} [CommRing R] {m : ℕ}

theorem sum_idempotent_smul_mul {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)
    (M N : ι → Matrix (Fin m) (Fin m) R) :
    (∑ i, e i • M i) * (∑ i, e i • N i) = ∑ i, e i • (M i * N i) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, (he.idem i).eq]
  · intro j _ hj
    rw [smul_mul_smul_comm, he.ortho (Ne.symm hj), zero_smul]
  · simp

theorem sum_idempotent_smul_const {ι : Type} [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)
    (M : Matrix (Fin m) (Fin m) R) : ∑ i, e i • M = M := by
  rw [← Finset.sum_smul, he.complete, one_smul]

def frobeniusDiagonal {T : Type} [CommRing T] (m G : ℕ) (X a b : T) (k : ℕ) (i : Fin m) : T :=
  X ^ exps m G k i * (if k / 2 + 1 < m ∧ i.val = k / 2 then -a else if k / 2 + 1 < m ∧ i.val = k / 2 + 1 then b else 1)

theorem frobeniusComponentMatrix_eq_diagonal {T : Type} [CommRing T] (G : ℕ) (X a b : T) (k : ℕ) :
    FrobeniusComponentMatrix m G X a b 0 (fun _ => 0) (fun _ => 0) 1 k = diagonal (frobeniusDiagonal m G X a b k) := by
  unfold FrobeniusComponentMatrix componentBlockFactor
  have e1 : (if k % 2 = 0 then twoByTwoBlock a b (0 : T) 0 else twoByTwoBlock a b 0 0) = !![-a, 0; 0, b] := by
    split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoBlock])
  have e2 : (if k = 0 then (1 : Matrix (Fin m) (Fin m) T) else 1) = 1 := by split_ifs <;> rfl
  rw [e2, Matrix.mul_one]
  by_cases hb : k / 2 + 1 < m
  · rw [if_pos hb, e1, blk_diag2, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; unfold frobeniusDiagonal
    by_cases h1 : i.val = k / 2
    · simp [hb, h1]
    · by_cases h2 : i.val = k / 2 + 1 <;> simp [hb, h1, h2]
  · rw [if_neg hb, Matrix.mul_one]
    congr 1; funext i; simp [frobeniusDiagonal, hb]

theorem mul_mem' {S : Subring R} {M N : Matrix (Fin m) (Fin m) R} (hM : ∀ i j, M i j ∈ S)
    (hN : ∀ i j, N i j ∈ S) (i j : Fin m) : (M * N) i j ∈ S := by
  rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hM i k) (hN k j)

theorem blk_mem (S : Subring R) (l : ℕ) {M : Matrix (Fin 2) (Fin 2) R} (hM : ∀ a b, M a b ∈ S)
    (i j : Fin m) : adjacentBlockMatrix m l M i j ∈ S := by
  simp only [adjacentBlockMatrix, Matrix.of_apply]
  split_ifs <;> first | exact hM _ _ | exact Subring.one_mem _ | exact Subring.zero_mem _

theorem twoBlock_entry_mem_subring (S : Subring R) {a b u v : R} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (x y : Fin 2) : twoByTwoBlock a b u v x y ∈ S := by
  fin_cases x <;> fin_cases y <;> simp [twoByTwoBlock] <;> first | exact Subring.neg_mem _ ha | assumption

theorem one_mem' (S : Subring R) (i j : Fin m) : (1 : Matrix (Fin m) (Fin m) R) i j ∈ S := by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem frobeniusComponentMatrix_mem_subring (S : Subring R) (G : ℕ) {X a b c : R} {α β : ℕ → R} {U : Matrix (Fin m) (Fin m) R}
    (hX : X ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hα : ∀ l, α l ∈ S) (hβ : ∀ l, β l ∈ S)
    (hU : ∀ i j, U i j ∈ S) (k : ℕ) (i j : Fin m) : FrobeniusComponentMatrix m G X a b c α β U k i j ∈ S := by
  have hd : ∀ i j, (diagonal fun i => X ^ exps m G k i) i j ∈ S := fun i j => by
    rw [Matrix.diagonal_apply]; split_ifs
    · exact Subring.pow_mem _ hX _
    · exact Subring.zero_mem _
  have hbl : ∀ i j, componentBlockFactor m a b c α β k i j ∈ S := fun i j => by
    unfold componentBlockFactor
    split_ifs
    · exact blk_mem S _ (twoBlock_entry_mem_subring S ha hb (hβ _) (hα _)) i j
    · exact blk_mem S _ (twoBlock_entry_mem_subring S ha hb hc hc) i j
    · exact one_mem' S i j
  have hu : ∀ i j, (if k = 0 then U else 1) i j ∈ S := fun i j => by
    split_ifs
    · exact hU i j
    · exact one_mem' S i j
  exact mul_mem' (mul_mem' hd hbl) hu i j

end SemistableCompatibility.FrobeniusComponentEntries
end
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.FrobeniusMatrixOverRing
open PadicHodge Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.DiagonalLangTheorem SemistableCompatibility.FrobeniusComponentEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m : ℕ}

variable (p A) in
def FrobeniusComponentMatrixRA (m g : ℕ) (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) (k : ℕ) : Matrix (Fin m) (Fin m) (AinfWithCoefficients p A) :=
  FrobeniusComponentMatrix m (2 * g) (iR p A (xi p)) (iR p A (aAinf p)) (iR p A (bAinf p (2 * g))) ((p : AinfWithCoefficients p A) ^ g)
    (fun l => aR p A (α l)) (fun l => aR p A (β l)) (U.map (aR p A)) k

theorem map_sum_smul_matrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {ι : Type} [Fintype ι]
    (e : ι → R) (M : ι → Matrix (Fin m) (Fin m) R) :
    (∑ i, e i • M i).map f = ∑ i, f (e i) • (M i).map f := by
  ext a b; simp [Matrix.sum_apply, map_sum]

theorem teichmuller_condition_of_norm_lt_one {x : Fl p} (hx : nF x < 1) : IsNiceWithCoefficients (iR p A (tm x)) := by
  have e : (mπ p A).R (iR p A (tm x)) = 0 := by
    rw [PadicHodge.O.mπ_eq, Mor.morphism_map_ainf]
    change iR p A (piA p (tm x)) = 0
    rw [PadicHodge.O.ainfProj_teichmuller, PadicHodge.O.pi0_small.2 hx, PadicHodge.O.teichmuller_ainf_zero, map_zero]
  refine ⟨⟨x, hx, by rw [e, sub_zero]⟩, ?_⟩
  rw [e]
  exact ⟨⊤, isOpen_univ, fun g _ => map_zero _⟩

theorem mem_nice (S : Subring (AinfWithCoefficients p A)) (hS : ∀ r, r ∈ S ↔ IsNiceWithCoefficients r) (G : ℕ) :
    iR p A (xi p) ∈ S ∧ iR p A (aAinf p) ∈ S ∧ iR p A (bAinf p G) ∈ S := by
  have hpb : iR p A (tm (pb p)) ∈ S := (hS _).2 (teichmuller_condition_of_norm_lt_one (tiltNorm_pFlat_lt_one₂ fl1))
  have hy : iR p A (aAinf p) ∈ S := (hS _).2 (teichmuller_condition_of_norm_lt_one norm_pFlatRoot_lt_one)
  refine ⟨?_, hy, ?_⟩
  · rw [xi, map_sub, map_natCast]; exact Subring.sub_mem _ (natCast_mem _ _) hpb
  · rw [bAinf, map_mul, map_pow, ← aAinf, wAinf, map_sum]
    refine Subring.mul_mem _ (Subring.pow_mem _ hy _) (Subring.sum_mem _ fun k _ => ?_)
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (natCast_mem _ _)
      (Subring.pow_mem _ (natCast_mem _ _) _)) (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _))
      (Subring.pow_mem _ hpb _)

theorem nice_A {F : ℕ} [NeZero F] (e : ZMod F → AinfWithCoefficients p A) (hn : ∀ ψ, IsNiceWithCoefficients (e ψ)) (g : ℕ) (α β : ℕ → A)
    (U : Matrix (Fin m) (Fin m) A) (i j : Fin m) :
    IsNiceWithCoefficients ((∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val) i j) := by
  obtain ⟨S, hS, ha⟩ := PadicHodge.O.exists_subring_isNiceWithCoefficients (p := p) (A := A)
  obtain ⟨h1, h2, h3⟩ := mem_nice S hS (2 * g)
  refine (hS _).1 ?_
  rw [Matrix.sum_apply]
  refine Subring.sum_mem _ fun ψ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ((hS _).2 (hn ψ)) (frobeniusComponentMatrix_mem_subring S _ h1 h2 h3 ?_ (fun l => ha _) (fun l => ha _)
    (fun a b => ha _) _ i j)
  rw [← map_natCast (aR p A), ← map_pow]; exact ha _

theorem FR_B {F : ℕ} [NeZero F] (e : ZMod F → AinfWithCoefficients p A) (he : CompleteOrthogonalIdempotents e) (g : ℕ) (α β : ℕ → A)
    (hαβ : ∀ l, l < m → α l * β l = (p : A) ^ (2 * g)) (U U' : Matrix (Fin m) (Fin m) A) (hUU : U * U' = 1) :
    ∃ ℬ, (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val) * ℬ = iR p A (xi p) ^ ((m - 1) * (2 * g)) • (1 : Matrix _ _ _) := by
  have hab := congrArg (iR p A) (ab_eq (p := p) (2 * g))
  simp only [map_add, map_mul, map_pow, map_natCast] at hab
  refine ⟨∑ ψ, e ψ • ScaledInverseMatrix m (2 * g) (iR p A (xi p)) (iR p A (aAinf p)) (iR p A (bAinf p (2 * g))) ((p : AinfWithCoefficients p A) ^ g)
    (fun l => aR p A (α l)) (fun l => aR p A (β l)) (U'.map (aR p A)) ψ.val, ?_⟩
  have hc : iR p A (aAinf p) * iR p A (bAinf p (2 * g)) + (p : AinfWithCoefficients p A) ^ g * (p : AinfWithCoefficients p A) ^ g =
      iR p A (xi p) ^ (2 * g) := by rw [← hab, ← pow_add, two_mul]
  have hab' : ∀ l, l < m → iR p A (aAinf p) * iR p A (bAinf p (2 * g)) + aR p A (β l) * aR p A (α l) =
      iR p A (xi p) ^ (2 * g) := fun l hl => by
    rw [← hab, ← map_mul (aR p A), mul_comm (β l), hαβ l hl, map_pow, map_natCast]
  have hU' : U.map (aR p A) * U'.map (aR p A) = 1 := by
    rw [← Matrix.map_mul, hUU, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [sum_idempotent_smul_mul he]
  simp only [FrobeniusComponentMatrixRA, frobeniusComponentMatrix_mul_Bmat _ _ _ _ _ _ _ _ hU' hc hab']
  exact sum_idempotent_smul_const he _

end
end SemistableCompatibility.FrobeniusMatrixOverRing
end
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.BreuilKisinFarguesReduction
open PadicHodge Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.DiagonalLangTheorem SemistableCompatibility.FrobeniusComponentEntries SemistableCompatibility.FrobeniusMatrixOverRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m : ℕ}

theorem fd_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (G : ℕ) (X a b : T) (k : ℕ)
    (i : Fin m) : f (frobeniusDiagonal m G X a b k i) = frobeniusDiagonal m G (f X) (f a) (f b) k i := by
  unfold frobeniusDiagonal; split_ifs <;> simp

variable (p A) in
abbrev quotientMapModP : AinfWithCoefficients p A →+* AinfWithCoefficients p A ⧸ Ideal.span {(p : AinfWithCoefficients p A)} := Ideal.Quotient.mk _

theorem reductionModP_eq_zero_of_dvd {r : AinfWithCoefficients p A} (h : (p : AinfWithCoefficients p A) ∣ r) : quotientMapModP p A r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

theorem FR_modp (g : ℕ) (hg : 0 < g) (α β : ℕ → A) (hpα : ∀ l, (p : A) ∣ α l) (hpβ : ∀ l, (p : A) ∣ β l)
    (U : Matrix (Fin m) (Fin m) A) (hU : ∀ i j, (p : A) ∣ (U - 1) i j) (k : ℕ) :
    (FrobeniusComponentMatrixRA p A m g α β U k).map (quotientMapModP p A) =
      (diagonal fun i => iR p A (frobeniusDiagonal m (2 * g) (xi p) (aAinf p) (bAinf p (2 * g)) k i)).map (quotientMapModP p A) := by
  have hd : ∀ a : A, (p : A) ∣ a → quotientMapModP p A (aR p A a) = 0 := fun a h =>
    reductionModP_eq_zero_of_dvd (by rw [← map_natCast (aR p A)]; exact map_dvd _ h)
  have e1 : quotientMapModP p A ((p : AinfWithCoefficients p A) ^ g) = 0 := reductionModP_eq_zero_of_dvd (dvd_pow_self _ hg.ne')
  have e2 : (U.map (aR p A)).map (quotientMapModP p A) = 1 := by
    ext i j
    have := hd _ (hU i j)
    rw [Matrix.sub_apply, map_sub, map_sub, sub_eq_zero] at this
    simp only [Matrix.map_apply, this]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [FrobeniusComponentMatrixRA, frobeniusComponentMatrix_map, e1, e2, show (quotientMapModP p A) ∘ (fun l => aR p A (α l)) = fun _ => 0 from funext fun l => hd _ (hpα l),
    show (quotientMapModP p A) ∘ (fun l => aR p A (β l)) = fun _ => 0 from funext fun l => hd _ (hpβ l), frobeniusComponentMatrix_eq_diagonal,
    Matrix.diagonal_map (map_zero _)]
  congr 1; funext i
  simp only [Function.comp, fd_map]

theorem c0_fd {G : ℕ} (hG : 0 < G) (he : Even G) (k : ℕ) (i : Fin m) :
    c0 (frobeniusDiagonal m G (xi p) (aAinf p) (bAinf p G) k i) ≠ 0 := by
  unfold frobeniusDiagonal
  rw [map_mul, map_pow, cc_xi]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 pFlat_ne_zero₇)) ?_
  split_ifs
  · rw [map_neg, c0_a]; exact neg_ne_zero.2 pFlatRoot_ne_zero
  · exact c0_b hG he
  · rw [map_one]; exact one_ne_zero

theorem breuilKisinFargues_sum_frobeniusComponent {F : ℕ} [NeZero F] (hA : Coef p A) (e : ZMod F → AinfWithCoefficients p A) (he : CompleteOrthogonalIdempotents e)
    (hφ : ∀ ψ, (mφ p A).R (e ψ) = e (ψ + 1)) (hn : ∀ ψ, IsNiceWithCoefficients (e ψ)) (g : ℕ) (hg : 0 < g) (α β : ℕ → A)
    (hαβ : ∀ l, l < m → α l * β l = (p : A) ^ (2 * g)) (hpα : ∀ l, (p : A) ∣ α l) (hpβ : ∀ l, (p : A) ∣ β l)
    (U U' : Matrix (Fin m) (Fin m) A) (hUU : U * U' = 1) (hU : ∀ i j, (p : A) ∣ (U - 1) i j) :
    IsNiceBreuilKisinFargues (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val) := by
  obtain ⟨ℬ, hB⟩ := FR_B e he g α β hαβ U U' hUU
  refine ⟨nice_A e hn g α β U, ?_⟩
  have hG : 0 < 2 * g := by omega
  have hE : Even (2 * g) := even_two_mul g
  let fA : ZMod F → Fin m → Ainf p := fun ψ i => frobeniusDiagonal m (2 * g) (xi p) (aAinf p) (bAinf p (2 * g)) ψ.val i
  choose z hz0 hz using fun i : Fin m => lang_diag (fun ψ => c0 (fA ψ i)) (fun ψ => c0_fd hG hE _ i)
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow fl1 (Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ (Finset.univ : Finset (Fin m × ZMod F))) =>
    hz0 x.1 x.2)
  choose v hv using fun (ψ : ZMod F) (i : Fin m) =>
    (Finset.dvd_prod_of_mem (fun x : Fin m × ZMod F => z x.1 x.2) (Finset.mem_univ (i, ψ))).trans hN
  let Z₀ := ∑ ψ, e ψ • diagonal fun i => iR p A (tm (z i ψ))
  let Y₀ := ∑ ψ, e ψ • diagonal fun i => iR p A (tm (v ψ i))
  have hZY : Z₀ * Y₀ = iR p A (tm (pb p)) ^ N • (1 : Matrix (Fin m) (Fin m) (AinfWithCoefficients p A)) := by
    simp only [Z₀, Y₀]
    rw [sum_idempotent_smul_mul he]
    simp only [Matrix.diagonal_mul_diagonal, ← map_mul, ← hv, map_pow]
    rw [← Matrix.smul_one_eq_diagonal, sum_idempotent_smul_const he]
  have hpp : aR p A (p : A) = (p : AinfWithCoefficients p A) := map_natCast _ _
  have hc1 : ∀ i j, aR p A (p : A) ∣
      (Z₀.map (mφ p A).R - Z₀ * (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val)) i j := by
    intro i j
    rw [hpp, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    show (Z₀.map (mφ p A).R).map (quotientMapModP p A) i j =
      (Z₀ * (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val)).map (quotientMapModP p A) i j
    refine congrFun (congrFun ?_ i) j
    simp only [Z₀]
    rw [sum_idempotent_smul_mul he, map_sum_smul_matrix, map_sum_smul_matrix, map_sum_smul_matrix]
    simp only [hφ, Matrix.diagonal_map (map_zero _), Mor.morphism_map_ainf]
    rw [← (Equiv.subRight (1 : ZMod F)).sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, Matrix.map_mul, FR_modp g hg α β hpα hpβ U hU,
      Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 2; funext i
    rw [← map_mul, ← map_mul]
    change quotientMapModP p A (iR p A (φA (tm (z i (ψ - 1))))) = _
    rw [frobenius_teichmuller_ainf, ← sub_eq_zero, ← map_sub, ← map_sub]
    refine reductionModP_eq_zero_of_dvd ?_
    rw [← map_natCast (iR p A)]
    refine map_dvd _ ((p_dvd_iff _).2 ?_)
    rw [map_sub, map_mul, coeffZero_teichmuller, coeffZero_teichmuller, hz i ψ, sub_self]

  obtain ⟨Z, Y, h1, h2, -⟩ := (zlift : T.FrobeniusMatrixLifting p) A hA m ((m - 1) * (2 * g)) N (p : A) _ ℬ Z₀ Y₀ dvd_rfl
    ⟨1, by rw [pow_one]⟩ hB hc1 (fun i j => by rw [hZY, sub_self, Matrix.zero_apply]; exact dvd_zero _)
  exact ⟨Z, Y, ℬ, _, h1, h2, hB⟩

end
end SemistableCompatibility.BreuilKisinFarguesReduction
end
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.IdempotentSumUnit
open PadicHodge Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.DiagonalLangTheorem SemistableCompatibility.FrobeniusComponentEntries SemistableCompatibility.FrobeniusMatrixOverRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m : ℕ}

theorem p_unit : IsUnit (coeffAinfToBdRPlus p A (p : AinfWithCoefficients p A)) := by
  have : IsUnit (algebraMap (AinfWithCoefficients p A) (RP p A) (p : AinfWithCoefficients p A)) := IsLocalization.Away.algebraMap_isUnit _
  exact this.map (algebraMap (RP p A) (BdRPlusWithCoefficients p A))

theorem isUnit_sum_idempotent_smul {F : ℕ} [NeZero F] {R : Type} [CommRing R] {e : ZMod F → R}
    (he : CompleteOrthogonalIdempotents e) (H : ZMod F → Matrix (Fin m) (Fin m) R) (hH : ∀ ψ, IsUnit (H ψ)) :
    IsUnit (∑ ψ, e ψ • H ψ) := by
  choose u hu using hH
  refine ⟨⟨∑ ψ, e ψ • H ψ, ∑ ψ, e ψ • (u ψ)⁻¹.val, ?_, ?_⟩, rfl⟩
  · rw [sum_idempotent_smul_mul he]; simp only [← hu, Units.mul_inv]; exact sum_idempotent_smul_const he 1
  · rw [sum_idempotent_smul_mul he]; simp only [← hu, Units.inv_mul]; exact sum_idempotent_smul_const he 1

theorem exact {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F] (o : OE E →ₐ[ℤ_[p]] A)
    (e : ZMod F → AinfWithCoefficients p A) (he : CompleteOrthogonalIdempotents e) (cl : Sg E → ZMod F)
    (hdR : ∀ ψ, coeffAinfToBdRPlus p A (e ψ) = ∑ σ, if cl σ = ψ then xD o (eS E σ) else 0) (g : ℕ) (α β : ℕ → A)
    (hαβ : ∀ l, l < m → α l * β l = (p : A) ^ (2 * g)) (U U' : Matrix (Fin m) (Fin m) A) (hUU : U * U' = 1) :
    Exact (fun σ i => hodgeExponents m (2 * g) (cl σ).val i) o (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val) := by
  have he' : CompleteOrthogonalIdempotents (fun ψ => coeffAinfToBdRPlus p A (e ψ)) := he.map (coeffAinfToBdRPlus p A)
  have hab := congrArg (fun x => coeffAinfToBdRPlus p A (iR p A x)) (ab_eq (p := p) (2 * g))
  simp only [map_add, map_mul, map_pow, map_natCast] at hab
  have hpu : IsUnit (coeffAinfToBdRPlus p A (p : AinfWithCoefficients p A)) := p_unit
  rw [map_natCast] at hpu
  have hfac := fun k : ℕ => frobeniusComponentMatrix_factorization (m := m) (G := 2 * g) (coeffAinfToBdRPlus p A (iR p A (xi p))) (coeffAinfToBdRPlus p A (iR p A (aAinf p)))
    (coeffAinfToBdRPlus p A (iR p A (bAinf p (2 * g)))) (coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ g)) ((coeffAinfToBdRPlus p A) ∘ fun l => aR p A (α l))
    ((coeffAinfToBdRPlus p A) ∘ fun l => aR p A (β l)) ((U.map (aR p A)).map (coeffAinfToBdRPlus p A)) ((U'.map (aR p A)).map (coeffAinfToBdRPlus p A))
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hUU]; simp)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, mul_eq_one_comm.1 hUU]; simp)
    (by rw [map_pow, map_natCast, ← pow_add, ← two_mul, ← hab])
    (fun l hl => by
      have h2 := congrArg (fun x => coeffAinfToBdRPlus p A (aR p A x)) (hαβ l hl)
      simp only [map_mul, map_pow, map_natCast] at h2
      simp only [Function.comp, map_mul]
      linear_combination hab + h2)
    (fun l hl => by
      have : IsUnit (coeffAinfToBdRPlus p A (aR p A (α l)) * coeffAinfToBdRPlus p A (aR p A (β l))) := by
        rw [← map_mul, ← map_mul, hαβ l hl, map_pow, map_natCast, map_pow, map_natCast]; exact hpu.pow _
      exact isUnit_of_mul_isUnit_left this)
    (by rw [map_pow, map_natCast]; exact hpu.pow _) k
  choose H H' hH hH' hF using hfac
  refine ⟨(isUnit_sum_idempotent_smul he' (fun ψ => H ψ.val) fun ψ => hH _).unit,
    (isUnit_sum_idempotent_smul he' (fun ψ => H' ψ.val) fun ψ => hH' _).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  have hD : Del (fun σ i => hodgeExponents m (2 * g) (cl σ).val i) o =
      ∑ ψ, coeffAinfToBdRPlus p A (e ψ) • diagonal fun i => xiD p A ^ hodgeExponents m (2 * g) ψ.val i := by
    have : ∀ (c : ZMod F → BdRPlusWithCoefficients p A) (d : ZMod F → Fin m → BdRPlusWithCoefficients p A),
        ∑ ψ, c ψ • diagonal (d ψ) = diagonal fun i => ∑ ψ, c ψ * d ψ i := fun c d => by
      ext i j; by_cases h : i = j <;> simp [Matrix.sum_apply, Matrix.diagonal_apply, h]
    rw [this, Del]
    congr 1; funext i
    simp only [hdR, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [map_sum_smul_matrix, hD, sum_idempotent_smul_mul he', sum_idempotent_smul_mul he']
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [FrobeniusComponentMatrixRA, frobeniusComponentMatrix_map, hF, xiD]

end
end SemistableCompatibility.IdempotentSumUnit
end
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.FrobeniusCycleProduct
open PadicHodge Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.FrobeniusPairProduct SemistableCompatibility.DiagonalLangTheorem SemistableCompatibility.FrobeniusComponentEntries SemistableCompatibility.FrobeniusMatrixOverRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m : ℕ}

theorem U_inv (hA : Coef p A) (U : Matrix (Fin m) (Fin m) A) (hU : ∀ i j, (p : A) ∣ (U - 1) i j) :
    ∃ U', U * U' = 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have h1 : U.map q = 1 := by
    ext i j
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hU i j))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp only [Matrix.map_apply]
    change q (U i j) = _
    rw [this]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h2 : q (U.det - 1) = 0 := by
    rw [map_sub, RingHom.map_det, RingHom.mapMatrix_apply, h1, Matrix.det_one, map_one, sub_self]
  have h3 : U.det - 1 ∈ (⊥ : Ideal A).jacobson := by
    haveI := hA.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  have h4 : IsUnit U.det := by
    simpa using Ideal.mem_jacobson_bot.1 h3 1
  exact ⟨U⁻¹, Matrix.mul_nonsing_inv U h4⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F] {ε : ZMod F → AinfWithCoefficients p (OE E)}

theorem eps_φ (o : OE E →ₐ[ℤ_[p]] A) (r : AinfWithCoefficients p (OE E)) :
    (mφ p A).R ((mx o).R r) = (mx o).R ((mφ p (OE E)).R r) :=
  (Mor.sq (mx o) (mφ p A) (mφ p (OE E)) (mx o) (fun _ => rfl) (fun _ => rfl)).1 r
theorem eps_π (o : OE E →ₐ[ℤ_[p]] A) (r : AinfWithCoefficients p (OE E)) :
    (mπ p A).R ((mx o).R r) = (mx o).R ((mπ p (OE E)).R r) := by
  rw [PadicHodge.O.mπ_eq, PadicHodge.O.mπ_eq]
  exact (Mor.sq (mx o) _ _ (mx o) (fun _ => rfl) (fun _ => rfl)).1 r
theorem eps_σ (o : OE E →ₐ[ℤ_[p]] A) (g : Γ p) (r : AinfWithCoefficients p (OE E)) :
    (mσ A g).R ((mx o).R r) = (mx o).R ((mσ (OE E) g).R r) :=
  (Mor.sq (mx o) (mσ A g) (mσ (OE E) g) (mx o) (fun _ => rfl) (fun _ => rfl)).1 r

theorem eps_nice (o : OE E →ₐ[ℤ_[p]] A) (h : Eps E F ε) (ψ : ZMod F) : IsNiceWithCoefficients ((mx o).R (ε ψ)) := by
  have hπ : (mπ p A).R ((mx o).R (ε ψ)) = (mx o).R (ε ψ) := by rw [eps_π, h.pi]
  obtain ⟨H, hH, hg⟩ := h.sm ψ
  refine ⟨⟨0, PadicHodge.O.tiltNorm_zero_lt_one, by rw [hπ, sub_self]; exact dvd_zero _⟩, ?_⟩
  rw [hπ]
  refine ⟨H, hH, fun g hgH => ?_⟩
  have := hg g hgH
  simp only at this ⊢
  rw [eps_σ, this]

theorem deRham_baseChange_idempotent (o : OE E →ₐ[ℤ_[p]] A) (cl : Sg E → ZMod F)
    (hcl : ∀ ψ, coeffAinfToBdRPlus p _ (ε ψ) = ∑ σ, if cl σ = ψ then eS E σ else 0) (ψ : ZMod F) :
    coeffAinfToBdRPlus p A ((mx o).R (ε ψ)) = ∑ σ, if cl σ = ψ then xD o (eS E σ) else 0 := by
  rw [← xD_rD_eq_rD_mx, hcl, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

omit [FiniteDimensional ℚ_[p] ↥E] in
theorem A0_eq (e : ZMod F → AinfWithCoefficients p A) (hfe : ∀ ψ, (mφ p A).R ((mπ p A).R (e ψ)) = e (ψ + 1)) (g : ℕ)
    (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) :
    (∑ ψ, e ψ • FrobeniusComponentMatrixRA p A m g α β U ψ.val).map ((rB p A).comp ((mφ p A).R.comp (mπ p A).R)) =
      ∑ ψ, rB p A (e ψ) • (FrobeniusComponentMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) α β U (ψ - 1).val).map (BreuilKisin.aB A) := by
  set f := (rB p A).comp ((mφ p A).R.comp (mπ p A).R) with hf
  have hi : ∀ x, f (iR p A x) = rB p A (iR p A (φA (piA p x))) := fun x => by
    rw [hf, RingHom.comp_apply, RingHom.comp_apply, PadicHodge.O.mπ_eq, Mor.morphism_map_ainf, Mor.morphism_map_ainf]; rfl
  have hx : f (iR p A (xi p)) = p := by rw [hi, ainfProj_xi fl1, map_natCast, map_natCast, map_natCast]
  have ha : f (iR p A (aAinf p)) = 0 := by rw [hi, proj_aAinf_eq_zero, map_zero, map_zero, map_zero]
  have hb : f (iR p A (bAinf p (2 * g))) = 0 := by rw [hi, proj_bAinf_eq_zero, map_zero, map_zero, map_zero]
  have hc : f ((p : AinfWithCoefficients p A) ^ g) = (p : BmaxPlusWithCoefficients p A) ^ g := by rw [map_pow, map_natCast]
  have hα : ∀ a, f (aR p A a) = BreuilKisin.aB A a := fun a => by
    rw [hf, RingHom.comp_apply, RingHom.comp_apply, PadicHodge.O.mπ_eq, Mor.morphism_map_coeff, Mor.morphism_map_coeff]; rfl
  rw [map_sum_smul_matrix]
  have hfe' : ∀ ψ, f (e ψ) = rB p A (e (ψ + 1)) := fun ψ => by
    rw [hf, RingHom.comp_apply, RingHom.comp_apply, hfe]
  have hF : ∀ k, (FrobeniusComponentMatrixRA p A m g α β U k).map f =
      (FrobeniusComponentMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) α β U k).map (BreuilKisin.aB A) := by
    intro k
    rw [FrobeniusComponentMatrixRA, frobeniusComponentMatrix_map, frobeniusComponentMatrix_map, hx, ha, hb, hc, map_natCast, map_zero, map_pow, map_natCast]
    congr 1
    · funext l; exact hα _
    · funext l; exact hα _
    · ext i j; exact hα _
  simp only [hfe', hF]
  rw [← (Equiv.subRight (1 : ZMod F)).sum_comp]
  simp only [Equiv.subRight_apply, sub_add_cancel]

theorem zval {F : ℕ} [NeZero F] (t : Fin F) : (-(t.val : ZMod F) - 1).val = F - 1 - t.val := by
  have ht := t.isLt
  have : ((F - 1 - t.val : ℕ) : ZMod F) = -(t.val : ZMod F) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; simp; ring
  rw [← this, ZMod.val_natCast_of_lt (by omega)]

theorem prod_main (hA : Coef p A) {F F' : ℕ} [NeZero F] (hF : F = 2 * F') (hm : m ≤ F' + 1) (g : ℕ)
    (α β : ℕ → A) (hb0 : β 0 = (p : A) ^ g) (ham : α m = (p : A) ^ g) (U : Matrix (Fin m) (Fin m) A) :
    (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F =>
      FrobeniusComponentMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) α β U (-(t.val : ZMod F) - 1).val).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (diagonal (fun i : Fin m => α (i.val + 1) * β i.val) * U) := by
  simp only [zval]
  subst hF
  have hn : 0 < F' := Nat.pos_of_ne_zero fun h => NeZero.ne (2 * F') (by simp [h])
  rw [prod_frobeniusComponentMatrix _ _ _ _ _ F' hn, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul]
  congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact pow_mul_prod_pairProductDiagonal hA.1 hn hm α β hb0 ham i

end
end SemistableCompatibility.FrobeniusCycleProduct

namespace SemistableCompatibility
open PadicHodge Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.FrobeniusPairProduct SemistableCompatibility.FrobeniusMatrixOverRing SemistableCompatibility.FrobeniusCycleProduct
variable {p : ℕ} [Fact p.Prime]

theorem explicitBreuilKisinFargues_holds : SemistableCompatibility.T.ExplicitBreuilKisinFargues p := by
  intro E _ F F' _ ε A _ _ o m g α β U hε hA hF hm hm0 hg hαβ hb0 ham hU
  let α' : ℕ → A := fun l => if l ≤ m then α l else 0
  let β' : ℕ → A := fun l => if l ≤ m then β l else 0
  have h1 : ∀ l, l < m → α' l * β' l = (p : A) ^ (2 * g) := fun l hl => by
    simp only [α', β', if_pos hl.le]; exact (hαβ l hl.le).1
  have h2 : ∀ l, (p : A) ∣ α' l := fun l => by
    simp only [α']; split_ifs with h
    · exact (hαβ l h).2.1
    · exact dvd_zero _
  have h3 : ∀ l, (p : A) ∣ β' l := fun l => by
    simp only [β']; split_ifs with h
    · exact (hαβ l h).2.2
    · exact dvd_zero _
  obtain ⟨U', hUU⟩ := U_inv hA U hU
  let e : ZMod F → AinfWithCoefficients p A := fun ψ => (mx o).R (ε ψ)
  have he : CompleteOrthogonalIdempotents e := hε.idem.map _
  have hφ : ∀ ψ, (mφ p A).R (e ψ) = e (ψ + 1) := fun ψ => by simp only [e]; rw [eps_φ, hε.phi]
  have hπ : ∀ ψ, (mπ p A).R (e ψ) = e ψ := fun ψ => by simp only [e]; rw [eps_π, hε.pi]
  obtain ⟨cl, hcl⟩ := hε.dR
  have hbkf := BreuilKisinFarguesReduction.breuilKisinFargues_sum_frobeniusComponent hA e he hφ (eps_nice o hε) g hg α' β' h1 h2 h3 U U' hUU hU
  have hex := IdempotentSumUnit.exact o e he cl (deRham_baseChange_idempotent o cl hcl) g α' β' h1 U U' hUU
  obtain ⟨δ, X, H, -, hA0, -⟩ := (mkDat fl1 ai max drs : T.MkDat p) A E m _ o _ hA hbkf hex
  refine ⟨_, δ, fun ψ => FrobeniusComponentMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) α' β' U (ψ - 1).val,
    fun ψ => ScaledInverseMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) α' β' U' (ψ - 1).val, (m - 1) * (2 * g),
    fun σ => map_lamk_univ_val _, ?_, fun ψ => frobeniusComponentMatrix_mul_Bmat _ _ _ _ _ _ _ _ hUU (by rw [← pow_add, two_mul]; ring)
      (fun l hl => by rw [mul_comm (β' l), h1 l hl]; ring) _, ?_⟩
  · rw [hA0, A0_eq e (fun ψ => by rw [hπ, hφ]) g α' β' U]
  · rw [prod_main hA hF hm g α' β' (by simp [β', hb0]) (by simp [α', ham]) U]
    congr 2
    refine congrArg diagonal (funext fun i => ?_)
    simp only [α', β', if_pos (show i.val + 1 ≤ m by omega), if_pos (show i.val ≤ m by omega)]

end SemistableCompatibility
end
section

namespace SemistableCompatibility.D
variable (p : ℕ) [Fact p.Prime]
theorem galT : T.TwistedDatumGaloisAction p := _root_.SemistableCompatibility.galT_of_logCocycleLaws (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p)
theorem relL : T.OrbitConnectedBasicLaws p := _root_.SemistableCompatibility.orbitConnectedBasicLaws_holds (PadicHodge.local_admissibility_laws p) PadicHodge.weilDeligne_laws (A.lawN p) (A.weilDeligneLaws_holds p)
theorem attBas : T.AttachedBasisChange p := _root_.SemistableCompatibility.attBas (A.exponentialLaws_holds p)
theorem relL2 : T.OrbitConnectedTensorTwistLaws p := _root_.SemistableCompatibility.orbitConnectedTensorTwistLaws_holds (PadicHodge.local_admissibility_laws p) PadicHodge.weilDeligne_laws (A.lawN p) (A.weilDeligneLaws_holds p)
theorem monL : T.MonodromyTypeBasicLaws p := _root_.SemistableCompatibility.monodromyTypeBasicLaws_holds (A.exponentialLaws_holds p) (A.weilDeligneLaws_holds p)
variable (hR : T.MonodromyDatumPoints p) (hI : T.SemistableIntegralPeriods p)
include hR
theorem attachedDatumLaws_holds : T.AttachedDatumLaws p :=
  _root_.SemistableCompatibility.attachedDatumLaws_of_laws (galT p) hR (relL p) (monL p) (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p) (A.weilDeligneLaws_holds p)
theorem rebasing_holds : T.Reb p := _root_.SemistableCompatibility.rebasing_of_attached_datum_laws (attachedDatumLaws_holds p hR)
theorem attNear : T.AttachedCloseLattices p :=
  _root_.SemistableCompatibility.attNear (galT p) hR (relL p) (monL p) (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p)
include hI
theorem startN : T.StartN p :=
  _root_.SemistableCompatibility.startN (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p) (A.ivP p) hI (A.weilDeligneLaws_holds p) hR (relL p) (attachedDatumLaws_holds p hR)
theorem semistableLink_of (hT : T.DatumTensorProducts p) (hM : T.Move p) (hW : T.KroneckerSwaps p) (hTri : T.Tri p) : T.SemistableLinkPotentiallyDiagonalizable p :=
  AttachedMonodromyNilpotent.sLc_iff.2 (_root_.SemistableCompatibility.semistableSwapAllWeights_of (BoundedWeightSwap.semistableSwapBoundedWeights_of_laws (startN p hR hI) (rebasing_holds p hR) (attachedDatumLaws_holds p hR) hT hM hW hTri (monL p) (relL p)
    (A.weilDeligneLaws_holds p) (A.lawN p)) (PadicHodge.local_admissibility_laws p) (A.lawN p) (relL2 p))
end SemistableCompatibility.D

end
section

namespace SemistableCompatibility.D
variable (p : ℕ) [Fact p.Prime]
theorem datumTensorProducts_holds : T.DatumTensorProducts p := _root_.SemistableCompatibility.tensorLaw_of_datum_laws (attachedDatumLaws_holds p (A.realN p)) (relL p) (relL2 p) (A.exponentialLaws_holds p)
theorem move : T.Move p := _root_.SemistableCompatibility.move (attachedDatumLaws_holds p (A.realN p)) (monL p)
theorem attLat : T.AttachedSameLattice p := _root_.SemistableCompatibility.attLat (attachedDatumLaws_holds p (A.realN p)) (monL p)
theorem semistablePotentialDiagonalization_of_tri (hTri : T.Tri p) : T.SemistableLinkPotentiallyDiagonalizable p := semistableLink_of p (A.realN p) (A.intP p) (datumTensorProducts_holds p) (move p) _root_.SemistableCompatibility.swp hTri
theorem baseL3_of_existsCommonModuleCurves (hH : T.ExistsCommonModuleCurves p) : T.BaseL3 p :=
  _root_.SemistableCompatibility.baseL3_of (startN p (A.realN p) (A.intP p)) (rebasing_holds p (A.realN p)) (attachedDatumLaws_holds p (A.realN p)) (datumTensorProducts_holds p) (move p) _root_.SemistableCompatibility.twoFactorSwap_holds hH (monL p)
    (relL p) (relL2 p) (A.weilDeligneLaws_holds p) (A.lawN p) (attBas p) (attLat p) _root_.SemistableCompatibility.datBas (attNear p (A.realN p))
end SemistableCompatibility.D

end
section

namespace SemistableCompatibility.D
variable (p : ℕ) [Fact p.Prime]
theorem triC : T.Tri p := _root_.SemistableCompatibility.tri _root_.SemistableCompatibility.smoothElementsInWittProduct_holds _root_.SemistableCompatibility.nForm _root_.SemistableCompatibility.triOne (_root_.SemistableCompatibility.triCore _root_.SemistableCompatibility.explicitBreuilKisinFargues_holds)
theorem semistableLink_holds : T.SemistableLinkPotentiallyDiagonalizable p := semistablePotentialDiagonalization_of_tri p (triC p)
end SemistableCompatibility.D

end
