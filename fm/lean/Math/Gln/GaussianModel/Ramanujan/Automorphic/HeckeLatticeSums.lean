import Gln.GaussianModel.Ramanujan.Automorphic.AdelicGroups
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.IntermediateLattices
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Eigenform
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.LatticePairOrbits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement IsLocalRing RamanujanBound.Lat IsDedekindDomain.HeightOneSpectrum
variable {n j : ℕ} {E : Type} [Field E] [NumberField E] (v : Place E)

theorem isUnit_iff_norm {x : v.adicCompletionIntegers E} : ¬IsUnit x ↔ ‖x.1‖ < 1 := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, Valued.toNormedField.norm_lt_one_iff, LE.le.lt_iff_ne x.2]

theorem residues_eq : residues (v.adicCompletionIntegers E) = v.asIdeal.absNorm := by
  let f := (residue (v.adicCompletionIntegers E)).comp (algebraMap (𝓞 E) _)
  have ker : RingHom.ker f = v.asIdeal := Ideal.ext fun x =>
    (residue_eq_zero_iff _).trans ((isUnit_iff_norm v).trans (norm_int_lt_iff v x))
  have onto : Function.Surjective f := residue_surjective.forall.2 fun y => by
    obtain ⟨a, h⟩ := exists_int_near v (mem_integers.1 y.2) one_pos
    have := (residue_eq_zero_iff (y - algebraMap (𝓞 E) _ a)).2 ((isUnit_iff_norm v).2 h)
    rw [map_sub, sub_eq_zero] at this
    exact ⟨a, this.symm⟩
  exact ker ▸ (Nat.card_congr (f.quotientKerEquivOfSurjective onto).toEquiv).symm

instance instFiniteResidueFieldSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers_gaussianModel : Finite (ResidueField (v.adicCompletionIntegers E)) :=
  Nat.finite_of_card_ne_zero ((residues_eq v).trans_ne (HeightOneSpectrum.one_lt_absNorm v).ne_bot)

theorem exists_uniformiser : ∃ ϖ : (v.adicCompletion E)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x, h⟩ := v.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  exact ⟨.mk0 x fun z => WithZero.exp_ne_zero (h.symm.trans (by simp [z])), h⟩

theorem heckeMatrix_smul {ϖ : (v.adicCompletion E)ˣ} (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) :
    heckeMatrix (n := n) ϖ j • std (v.adicCompletionIntegers E) (v.adicCompletion E) n = Lat.diag _ _ fun i : Fin n => if i < j then 1 else 0 := by
  obtain ⟨u, a, rfl⟩ := exists_unit_mul (v.adicCompletionIntegers E) ϖ
  obtain rfl : a = 1 := by
    let π := unifUnit (v.adicCompletionIntegers E) (v.adicCompletion E)
    have lt : Valued.v π.1 < 1 := Valued.toNormedField.norm_lt_one_iff.1 ((isUnit_iff_norm v).1 (irreducible_unif _).not_isUnit)
    obtain ⟨b, e⟩ : ∃ b : ℤ, WithZero.exp b = Valued.v π.1 := ⟨_, WithZero.exp_log (by simp)⟩
    have h : Valued.v (u.1.1 * (π ^ a).1) = _ := h
    rw [map_mul, adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u.isUnit, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, ← e,
      ← WithZero.exp_zsmul, WithZero.exp_inj, smul_eq_mul] at h
    rw [← e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at lt
    exact Int.eq_one_of_mul_eq_one_left (a := -b) (by nlinarith) (by linarith)
  rw [← torus_unit_smul fun i : Fin n => if i < j then u else 1, Lat.diag, ← mul_smul, ← map_mul]
  refine congrArg (torus · • _) (funext fun i => ?_)
  dsimp only [Pi.mul_apply]
  split_ifs <;> simp

variable (n) in
abbrev LatAt := Lat (v.adicCompletionIntegers E) (v.adicCompletion E) n

def latFun (φ : GA n E → ℂ) (A : LatAt n v) (g : GA n E) : ℂ := φ (g * matrixAt v A.rep)

def heckeOp (j : ℕ) (φ : GA n E → ℂ) (g : GA n E) : ℂ := ∑ A ∈ down j (std _ _ n : LatAt n v), φ (g * matrixAt v A.rep)

variable {v} {φ : GA n E → ℂ} {α : Fin n → ℂ}

theorem smul_std_eq_iff {h k : GL (Fin n) (v.adicCompletion E)} :
    h • (std _ _ n : LatAt n v) = k • std _ _ n ↔ (h : _ ⧸ maximalCompact n v) = k := by
  rw [QuotientGroup.eq, maximalCompact, ← smul_std_eq, mul_smul, inv_smul_eq_iff, eq_comm]

theorem latFun_smul_std (u : IsUnramified v φ) (h : GL (Fin n) (v.adicCompletion E)) (g) : latFun v φ (h • std _ _ n) g = φ (g * matrixAt v h) := by
  rw [← u _ (QuotientGroup.eq.1 (smul_std_eq_iff.1 (rep_smul (A := h • (std _ _ n : LatAt n v))).symm))]
  simp [latFun, mul_assoc]

theorem latFun_std (u : IsUnramified v φ) : latFun v φ (std _ _ n) = φ := funext fun g => by simpa using latFun_smul_std u 1 g

theorem latFun_smul (u : IsUnramified v φ) (h : GL (Fin n) (v.adicCompletion E)) (A g) : latFun v φ (h • A) g = latFun v φ A (g * matrixAt v h) := by
  have := latFun_smul_std u (h * rep A) g
  rwa [mul_smul, rep_smul, map_mul, ← mul_assoc] at this

theorem heckeOp_mul (u : IsUnramified v φ) (g h) : heckeOp v j φ (g * matrixAt v h) = ∑ A ∈ down j (h • std _ _ n), latFun v φ A g :=
  Finset.sum_equiv (MulAction.toPerm h) (by simp [mem_down]) fun A _ => (latFun_smul u h A g).symm

theorem latFun_heckeOp (u : IsUnramified v φ) (A g) : latFun v (heckeOp v j φ) A g = ∑ B ∈ down j A, latFun v φ B g := by
  rw [latFun, heckeOp_mul u, rep_smul]

theorem isUnramified_heckeOp (u : IsUnramified v φ) : IsUnramified v (heckeOp v j φ) := fun k m g => by
  rw [heckeOp_mul u, smul_std_eq.2 m]; rfl

theorem heckeOp_comm (u : IsUnramified v φ) (i j) : heckeOp v i (heckeOp v j φ) = heckeOp v j (heckeOp v i φ) := by
  ext g
  change ∑ A ∈ _, latFun v (heckeOp v j φ) A g = ∑ A ∈ _, latFun v (heckeOp v i φ) A g
  simp only [latFun_heckeOp u]
  by_cases h : n < i ∨ n < j
  · obtain h | h := h <;> simp [down_of_lt h]
  have key {i j} (p : i ≤ n) (q : j ≤ n) (A : LatAt n v) : ∑ B ∈ down i A, ∑ C ∈ down j B, latFun v φ C g =
      ∑ B ∈ up (n - i) ((A.scale 1).scale 1), ∑ C ∈ up (n - j) B, latFun v φ C g := by
    simp only [down_eq_up (Nat.add_sub_of_le p), down_eq_up (Nat.add_sub_of_le q)]
    exact Finset.sum_bijective (scale 1) (MulAction.bijective _) (fun _ => smul_mem_up.symm) fun _ _ => rfl
  rw [key, key, sum_up_comm] <;> omega

theorem finsum_eq_heckeOp (u : IsUnramified v φ) {ϖ : (v.adicCompletion E)ˣ} (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (l : j ≤ n) (g) :
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v), φ (g * matrixAt v x.out) =
      heckeOp v j φ g := by
  let e : GL (Fin n) (v.adicCompletion E) ⧸ maximalCompact n v ≃ LatAt n v := ⟨fun x => x.out • std _ _ n, fun A => A.rep,
    fun x => (smul_std_eq_iff.1 rep_smul).trans x.out_eq, fun A => (smul_std_eq_iff.2 (Quotient.out_eq _)).trans rep_smul⟩
  rw [heckeOp, ← finsum_mem_coe_finset]
  refine finsum_mem_eq_of_bijOn e (e.bijOn fun x => ?_) fun x _ => (latFun_smul_std u _ g).symm
  rw [Finset.mem_coe, mem_down, mem_up_iff_exists l, ← heckeMatrix_smul v h, MulAction.mem_orbit_iff, Subtype.exists]
  refine exists_congr fun k => ?_
  rw [smul_std_eq, ← mul_smul, ← exists_prop]
  exact exists_congr fun _ => smul_std_eq_iff.trans x.out_eq.congr_right

theorem hasSatake_iff : HasSatake v φ α ↔ IsUnramified v φ ∧ ∀ j, heckeOp v j φ = heckeValue v.asIdeal.absNorm α j • φ := by
  refine ⟨fun ⟨u, h⟩ => ⟨u, fun j => funext fun g => ?_⟩, fun ⟨u, h⟩ => ⟨u, fun ϖ e j _ l g => ?_⟩⟩
  · obtain rfl | pos := j.eq_zero_or_pos
    · simpa [heckeOp, latFun] using congrFun (latFun_std u) g
    obtain l | l := lt_or_ge n j
    · simp [heckeOp, down_of_lt l, heckeValue_of_lt l]
    obtain ⟨ϖ, e⟩ := exists_uniformiser v
    exact (finsum_eq_heckeOp u e l g).symm.trans (h ϖ e j pos l g)
  · exact (finsum_eq_heckeOp u e l g).trans (congrFun (h j) g)

theorem sum_down (h : HasSatake v φ α) (j) (A : LatAt n v) :
    ∑ B ∈ down j A, latFun v φ B = heckeValue (residues (v.adicCompletionIntegers E)) α j • latFun v φ A := by
  ext g
  rw [Finset.sum_apply, ← latFun_heckeOp h.1, (hasSatake_iff.1 h).2, residues_eq]; rfl

theorem norm_prod_eq_one (c : IsCuspForm φ) (h : HasSatake v φ α) : ‖∏ i, α i‖ = 1 := by
  obtain ⟨z, e⟩ : ∃ z, ∀ g, φ (g * z) = (∏ i, α i) * φ g :=
    ⟨_, fun g => by simpa [heckeOp] using congrFun ((hasSatake_iff.1 h).2 n) g⟩
  obtain ⟨C, b⟩ := c.bounded
  obtain ⟨g, ne⟩ := Function.ne_iff.1 c.ne_zero
  have pos : 0 < ⨆ g, ‖φ g‖ := (norm_pos_iff.2 ne).trans_le (le_ciSup ⟨C, Set.forall_mem_range.2 b⟩ g)
  have := (mul_right_surjective z).iSup_comp (‖φ ·‖)
  simp only [e, norm_mul, ← Real.mul_iSup_of_nonneg (norm_nonneg _)] at this
  exact (mul_eq_right₀ pos.ne').1 this

theorem satake_ne_zero (c : IsCuspForm φ) (h : HasSatake v φ α) (i) : α i ≠ 0 := fun z => by
  simpa [Finset.prod_eq_zero (Finset.mem_univ i) z] using norm_prod_eq_one c h

theorem isEigen_latFun (c : IsCuspForm φ) (h : HasSatake v φ α) : IsEigen α⁻¹ (latFun v φ) :=
  (isEigen_iff_down (by simpa using satake_ne_zero c h)).2 (by simpa only [inv_inv] using sum_down h)

end RamanujanBound.Cusp
