import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.PartitionOfUnity
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.LatticeConjugacyMatching
import Gln.GaussianModel.SteinbergForms.Definite.Cells.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Centre

noncomputable section
namespace SteinbergForms.Definite.Orbits
open MeasureTheory Function
open IsLattice (domain)
open scoped ENNReal NNReal

variable [Datum] {ψ : LeafGroup → ℝ≥0∞}

def ofD : Gamma D →* LeafGroup := Full.toGc.comp (NormOneGroup.of FullAdeleRing)

theorem val_toG (γ : Gamma D) : (Full.toG (NormOneGroup.of FullAdeleRing γ)).1 = copy.unit γ := Units.ext (Full.addr_of _)

instance : IsLattice ofD where
  injective := (injective_iff_map_eq_one _).2 fun γ e => by
    obtain ⟨v, l⟩ := exists_addrPlace
    have h := notMem_excludedPlaces (ell_notMem_of_addrLevel l)
    have k := (mem_unseen.1 ((G.toGc_eq_one (g := Full.toG (NormOneGroup.of FullAdeleRing γ))).1 e)).2.2.2 v h l
    rw [val_toG] at k
    exact Subtype.ext (Units.ext (((Addr.fin v h : Addr →+* _).comp otherAlgebraAddr).injective (k.trans (map_one _).symm)))
  finite c := IsLattice.finite (d := NormOneGroup.of (B := D) FullAdeleRing) (Canonical.Share.isProperMap_toGc.isCompact_preimage c)
  cocompact := by
    obtain ⟨C, c, k⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := D) FullAdeleRing)
    exact ⟨_, c.image Full.isOpenQuotientMap_toGc.continuous, Full.isOpenQuotientMap_toGc.surjective.forall.2 fun x => (k x).imp fun _ m => ⟨_, m, map_mul ..⟩⟩

theorem trace_eq_tsum {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) (meas : Measurable ψ) :
    trace ψ = c * ∑' γ, term ofD ((domain ofD).indicator 1) ψ γ := by
  have w := isWeight_domain ofD
  have t := Full.isOpenQuotientMap_toGc.continuous.measurable
  have m : Measurable fun x => ∑' γ, ψ (x⁻¹ * ofD γ * x) := by fun_prop
  rw [tsum_term w.meas meas, ← smul_eq_mul, ← ENNReal.smul_def, ← lintegral_smul_measure, ← haar, lintegral_map (w.meas.fun_mul m) t, trace, lintegral_domain]
  simp only [map_mul, map_inv]
  refine (isWeight_domain (NormOneGroup.of (B := D) FullAdeleRing)).lintegral_eq ⟨w.meas.comp t, fun x => by simpa only [comp_apply, map_mul] using! w.sum _⟩ (m.comp t) fun γ x => ?_
  refine ((MulAut.conj γ).toEquiv.tsum_eq _).symm.trans (tsum_congr fun δ => congrArg ψ ?_)
  simp only [ofD, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, map_mul, map_inv, MonoidHom.comp_apply]; group

def share (k : ℕ) (ψ : LeafGroup → ℝ≥0∞) (γ : ConjClasses Γ) : ℝ≥0∞ := ∑ S ∈ faces k, (volume (parahoric S : Set LocalSL))⁻¹ *
  term Γ.diag ((domain Γ.diag).indicator 1) ({y : AllPlacesGroup | y.2 ∈ parahoric S}.indicator fun y => ψ (G.toGc y.1)) γ

theorem isOpen_parahoric (S) : IsOpen (parahoric S : Set LocalSL) := by
  simp only [parahoric, Minors.faceStabiliser, Subgroup.coe_iInf]
  exact (Set.toFinite _).isOpen_biInter fun s _ => (Hs.isOpen_stab s.2).preimage (f := fun x : LocalSL => x s.1) (continuous_apply s.1)

theorem volume_parahoric {S k} (h : S ∈ faces k) : volume (parahoric S : Set LocalSL) ≠ ∞ := by
  classical
  choose j m using (Finset.mem_filter.1 h).2.1
  exact measure_ne_top_of_subset (by exact fun x k i _ => Minors.mem_faceStabiliser.1 k i _ (m i)) (isCompact_univ_pi fun i => Hs.isCompact_stab (j i)).measure_ne_top

theorem measurable_test (meas : Measurable ψ) (S) : Measurable ({y : AllPlacesGroup | y.2 ∈ parahoric S}.indicator fun y => ψ (G.toGc y.1)) :=
  (meas.comp (G.continuous_toGc.measurable.comp measurable_fst)).indicator (measurable_snd (isOpen_parahoric S).measurableSet)

theorem tsum_share (meas : Measurable ψ) (k) : ∑' γ, share k ψ γ = ∑ S ∈ faces k, traceAt S ψ :=
  (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).trans <| Finset.sum_congr rfl fun S _ => by
    rw [ENNReal.tsum_mul_left, tsum_term (isWeight_domain Γ.diag).meas (measurable_test meas S), traceAt, lintegral_domain]

theorem exists_share (meas : Measurable ψ) (γ : Γ) : ∃ w, ∀ k,
    IsWeightOn (Γ.toG.comp (centraliser γ)) (Γ.toSL.comp (centraliser γ)) (fixedCells k (Γ.toSL γ)) w ∧
    share k ψ (.mk γ) = mass (fixedCells k (Γ.toSL γ)) w fun g => ψ (G.toGc (g⁻¹ * Γ.toG γ * g)) := by
  obtain ⟨u, w, e⟩ := (isWeight_domain Γ.diag).exists_term γ
  refine ⟨fun c => mean u c.2, fun k => ⟨⟨fun z c m => ⟨m.1, ?_⟩, fun _ => measurable_mean w.meas _, fun x c m =>
    IsWeight.tsum_mean (d := Γ.toG.comp (centraliser γ)) (a := Γ.toSL.comp (centraliser γ)) w
      ((isOpen_parahoric _).measure_ne_zero _ ⟨1, one_mem _⟩) (volume_parahoric m.1) c.2 x⟩, ?_⟩⟩
  · rw [smul_smul, MonoidHom.comp_apply, ← ((commute_centraliser γ z).map Γ.toSL).eq, mul_smul, m.2]
  let f : (Σ S : faces k, {y : LocalSL ⧸ parahoric S.1 | Γ.toSL γ • y = y}) ≃ fixedCells k (Γ.toSL γ) :=
    ⟨fun c => ⟨⟨c.1, c.2⟩, c.1.2, congrArg (Sigma.mk _) c.2.2⟩, fun c => ⟨⟨_, c.2.1⟩, c.1.2, eq_of_heq (Sigma.ext_iff.1 c.2.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [mass, ← f.tsum_eq, ENNReal.tsum_sigma', share, ← Finset.tsum_subtype]
  refine tsum_congr fun S => ?_
  have := QuotientGroup.discreteTopology (isOpen_parahoric S.1)
  have : Countable (LocalSL ⧸ parahoric S.1) := countable_of_Lindelof_of_discrete
  rw [e _ (measurable_test meas _)]
  exact (tsum_fixed (isOpen_parahoric S.1).measurableSet w.meas (meas.comp G.continuous_toGc.measurable) (Γ.diag γ)).symm

theorem Matched.exists_weight {γ γ'} (h : Matched ψ γ γ') (meas : Measurable ψ) : ∃ v, IsWeight (Γ.toG.comp (centraliser γ')) v ∧
    term ofD ((domain ofD).indicator 1) ψ (.mk γ) = ∫⁻ g, v g * ψ (G.toGc (g⁻¹ * Γ.toG γ' * g)) := by
  obtain ⟨u, w, e⟩ := (isWeight_domain ofD).exists_term γ
  obtain ⟨y, s, keep, k, c⟩ := h.conj
  obtain ⟨θ, t⟩ : ∃ θ : _ ≃ _, ∀ z, SemiconjBy y (copy'.unit (centraliser γ' z)) (copy.unit (centraliser γ (θ z))) := by
    have {B B' : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] {ι : Copy B} {ι' : Copy B'} {y} {a : Gamma B} {b : Gamma B'}
        (e : SemiconjBy y (ι.unit a) (ι'.unit b)) (i : Irreducible (baseReducedCharpoly a.1.1)) (z) : ∃ z', SemiconjBy y (ι.unit (centraliser a z)) (ι'.unit (centraliser b z')) := by
      obtain ⟨z', s, c⟩ := Copy.exists_commute e i ((commute_centraliser a z).map (Gamma B).subtype)
      have := semiconjBy_iff_eq.1 (s.map unitReducedNorm)
      rw [Copy.unitReducedNorm_eq, Copy.unitReducedNorm_eq] at this
      exact ⟨⟨⟨z', (Units.map_injective (algebraMap F Scal).injective this).symm.trans z.1.2⟩, Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext c)⟩, s⟩
    choose f a using this c h.irreducible'
    choose g b using this c.inv_symm_left h.irreducible
    exact ⟨⟨f, g, fun z => Subtype.ext (Subtype.ext (copy'.injective (mul_right_cancel ((b _).eq.symm.trans (a z).inv_symm_left)))),
      fun z => Subtype.ext (Subtype.ext (copy.injective (mul_left_cancel ((a _).inv_symm_left.eq.trans (b z).eq.symm))))⟩, a⟩
  obtain ⟨T, p, v⟩ : ∃ T : G → G, MeasurePreserving T ∧ ∀ g, (T g).1 = y * g * s⁻¹ :=
    ⟨_, (measurePreserving_mul_left volume (⟨y * s⁻¹, show unitReducedNorm _ = 1 by rw [map_mul, map_inv, k, mul_inv_cancel]⟩ : G)).comp (G.measurePreserving_conj s),
      fun g => show y * s⁻¹ * (s * g * s⁻¹) = y * g * s⁻¹ by group⟩
  have move {δ : Gamma D} {δ' : Γ} (c : SemiconjBy y (copy'.unit δ') (copy.unit δ)) (g) : G.toGc (T (Γ.toG δ' * g)) = ofD δ * G.toGc (T g) :=
    (congrArg G.toGc (Subtype.ext (by rw [v, Subgroup.coe_mul, Subgroup.coe_mul, v, val_toG]; simp only [← mul_assoc, ← c.eq]; rfl))).trans
      (map_mul G.toGc (Full.toG (NormOneGroup.of FullAdeleRing δ)) _)
  replace p := G.measurePreserving_toGc.comp p
  have := w.meas
  refine ⟨u ∘ G.toGc ∘ T, ⟨w.meas.comp p.measurable, fun g => ?_⟩, ?_⟩
  · rw [← w.sum (G.toGc (T g)), ← θ.tsum_eq]; exact tsum_congr fun z => congrArg u (move (t z) g)
  rw [e _ meas, ← p.lintegral_comp (by fun_prop)]
  refine lintegral_congr fun g => congrArg (_ * ·) (.trans ?_ (keep _))
  rw [comp_apply, mul_assoc, ← move c, ← map_inv, ← map_mul, LeafGroup.conj_toGc]
  exact congrArg (ψ ∘ G.toGc) (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, v, G.val_conj]; group))

end SteinbergForms.Definite.Orbits
