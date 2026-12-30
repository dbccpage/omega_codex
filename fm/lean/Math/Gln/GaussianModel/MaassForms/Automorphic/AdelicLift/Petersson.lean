import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.LiftToEdges

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup
open ModularGroup (fd fdo)
open scoped MatrixGroups Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N : ℕ}

theorem fd_ae : fd =ᵐ[volume] fdo := by
  refine (ae_le_set.2 ?_).antisymm (.of_forall ModularGroup.fdo_subset_fd)
  rw [volume_eq_lintegral]
  have l (x : ℝ) : volume (Complex.re ⁻¹' {x}) = 0 :=
    (Measure.quasiMeasurePreserving_fst.comp Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving).preimage_null (measure_singleton x)
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (measure_union_null (Measure.addHaar_sphere volume 0 1) (measure_union_null (l (1 / 2)) (l (-(1 / 2))))))
  rintro _ ⟨z, ⟨⟨a, b⟩, n⟩, rfl⟩
  refine a.eq_or_lt.imp (fun e => by simp [Complex.norm_def, ← e]) fun e => eq_or_eq_neg_of_abs_eq (b.eq_of_not_lt fun k => n ⟨e, k⟩)

theorem measurePreserving_int (γ : SL(2, ℤ)) : MeasurePreserving (γ • · : ℍ → ℍ) := measurePreserving_smul (γ : GL (Fin 2) ℝ) volume

def tile (γ : SL(2, ℤ) ⧸ Gamma0 N) : Set ℍ := (γ.out • ·) ⁻¹' fdo

theorem measurableSet_tile (γ : SL(2, ℤ) ⧸ Gamma0 N) : MeasurableSet (tile γ) := (measurePreserving_int _).1 ModularGroup.isOpen_fdo.measurableSet

theorem tile_unique {γ γ' : SL(2, ℤ) ⧸ Gamma0 N} {z δ} (m : δ ∈ Gamma0 N) (a : z ∈ tile γ) (b : δ • z ∈ tile γ') : γ' = γ ∧ (δ = 1 ∨ δ = -1) := by
  have e := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo (g := γ'.out * δ * γ.out⁻¹) a (by simp only [mul_smul, inv_smul_smul]; exact b)
  obtain ⟨ε, s, e⟩ : ∃ ε : SL(2, ℤ), (ε = 1 ∨ ε = -1) ∧ γ'.out * δ = γ.out * ε := by simpa [mul_inv_eq_iff_eq_mul] using e
  have k : ε ∈ Gamma0 N := by rcases s with rfl | rfl <;> simp
  obtain rfl : γ' = γ := by rw [← QuotientGroup.out_eq' γ', ← QuotientGroup.mk_mul_of_mem _ m, e, QuotientGroup.mk_mul_of_mem _ k, QuotientGroup.out_eq']
  exact ⟨rfl, mul_left_cancel e ▸ s⟩

theorem isFundamentalDomain (n : ¬ℓ ∣ M) : IsFundamentalDomain (Γe ℓ).op ((·⁻¹ • I) ⁻¹' (⋃ γ, tile (N := M * ℓ) γ) ∩ (part ℓ M : Set (G ℓ))) := by
  have o := (isOpen_part n).measurableSet
  have : NeZero M := ⟨ne_zero n⟩
  refine .mk'' (((Continuous.measurable (by fun_prop)) (.iUnion measurableSet_tile)).inter o).nullMeasurableSet ?_ (fun γ z => Disjoint.aedisjoint ?_)
    fun γ => (measurePreserving_mul_right volume γ.1.unop).quasiMeasurePreserving
  · obtain ⟨c, -, p⟩ := exists_density n
    have a := p.quasiMeasurePreserving.ae (Measure.ae_smul_measure
      (ae_all_iff.2 fun γ : SL(2, ℤ) ⧸ Gamma0 (M * ℓ) => (measurePreserving_int γ.out).quasiMeasurePreserving.ae fd_ae.mem_iff) c)
    rw [ae_restrict_iff' o] at a
    have := countable_of_discrete (Γe ℓ)
    filter_upwards [ae_all_iff.2 fun γ : Γe ℓ => ((Measure.measurePreserving_inv volume).comp (measurePreserving_mul_right volume γ.1)).quasiMeasurePreserving.ae a] with g k
    obtain ⟨h, m, e⟩ := exists_part n (g : Edges ℓ)
    obtain ⟨γ, b⟩ := ModularGroup.exists_smul_mem_fd (h⁻¹ • I)
    obtain ⟨δ, d⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 (M * ℓ)) γ
    obtain ⟨x, y⟩ := (mem_Gamma0_mul n).1 δ.2
    have t := mul_mem (QuotientGroup.eq.1 e.symm) y
    have w := mul_mem m (int_mem_part n x)
    specialize k ⟨_, t⟩
    refine ⟨⟨.op _, t⟩, show g * (g⁻¹ * h * _) ∈ _ from ?_⟩
    simp only [Function.comp_apply, mul_assoc, mul_inv_cancel_left] at k ⊢
    refine ⟨mem_iUnion.2 ⟨γ, (k (inv_mem w) γ).1 ?_⟩, w⟩
    rwa [d, mul_smul, ← int_smul (ℓ := ℓ) δ, mul_inv_rev, mul_smul, smul_inv_smul]
  · rw [Set.disjoint_left]
    rintro _ ⟨g, ⟨a, b⟩, rfl⟩ ⟨c, d⟩
    obtain ⟨δ, m, e⟩ := exists_int_of_mem n ((mul_mem_cancel_left b).1 d) γ.2
    obtain ⟨x, a⟩ := mem_iUnion.1 a
    obtain ⟨y, c : (g * γ.1.unop)⁻¹ • I ∈ _⟩ := mem_iUnion.1 c
    have s := (tile_unique (γ' := x) m c (by rwa [← int_smul (ℓ := ℓ), e, mul_inv_rev, mul_smul, smul_inv_smul])).2
    refine z (Subtype.ext (MulOpposite.unop_injective (e.symm.trans ?_)))
    rcases s with rfl | rfl
    · simp
    · exact rat_eq_one.2 ⟨-1, by ext i j; simp [Matrix.one_apply, neg_ite]⟩

theorem integral_edges (n : ¬ℓ ∣ M) {F : Edges ℓ → ℂ} {f} (h : Over F f) (i : Invariant (M * ℓ) f) (k : Integrable F) :
    ∫ x, F x = 0 ↔ ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma0 (M * ℓ), ∫ z in fd, f (γ.out⁻¹ • z) = 0 := by
  have o := (isOpen_part n).measurableSet
  have : NeZero M := ⟨ne_zero n⟩
  obtain ⟨c, z, p⟩ := exists_density n
  have q := (Measure.measurePreserving_inv volume).restrict_preimage o
  rw [inv_preimage, inv_coe_set] at q
  replace p := (p.comp q).restrict_preimage (.iUnion (measurableSet_tile (N := M * ℓ)))
  rw [Measure.restrict_restrict' o, Measure.restrict_smul, Function.comp_def] at p
  have d := (isFundamentalDomain n).measurePreserving_quotient_mk (volume : Measure (Edges ℓ))
  set s := (·⁻¹ • I) ⁻¹' (⋃ γ, tile (N := M * ℓ) γ) ∩ (part ℓ M : Set (G ℓ))
  replace d : MeasurePreserving ((↑) : G ℓ → Edges ℓ) (volume.restrict s) := d
  have e : (fun g : G ℓ => F g) =ᵐ[volume.restrict s] fun g => f (g⁻¹ • I) :=
    (ae_restrict_mem₀ (isFundamentalDomain n).1).mono fun g m => h.eq_part n i g m.2
  have j := (p.integrable_comp h.continuous_base.aestronglyMeasurable).1 ((d.integrable_comp_of_integrable k).congr e)
  rw [← Measure.coe_nnreal_smul, integrable_smul_measure (by simpa) (by simp)] at j
  rw [← d.map_eq, integral_map d.aemeasurable h.1.aestronglyMeasurable, integral_congr_ae e, ← integral_map p.aemeasurable h.continuous_base.aestronglyMeasurable,
    p.map_eq, integral_smul_nnreal_measure, smul_eq_zero_iff_right z, integral_iUnion measurableSet_tile
    (fun x y n => Set.disjoint_left.2 fun z a b => n (tile_unique (one_mem _) b (by rwa [one_smul])).1) j, tsum_eq_finsum (toFinite _)]
  congr! 3 with γ
  simpa only [inv_smul_smul, tile] using (measurePreserving_int γ.out).setIntegral_preimage_emb
    (measurableEmbedding_const_smul (γ.out : GL (Fin 2) ℝ)) (fun z => f (γ.out⁻¹ • z)) fdo |>.trans (setIntegral_congr_set fd_ae.symm)

end Maass.Automorphic.Lift
