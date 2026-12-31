import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.ConjugacyMatching

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open MeasureTheory Function MulAction
open Definite.Orbits (Copy copy copy' IsWeight IsWeightOn isWeight_domain lintegral_domain mean isOpen_parahoric ofD)
open IsLattice (domain)
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

section
variable {Λ X H Y : Type} [Group Λ] [Countable Λ] [Group X] [MeasureSpace X] [MeasurableMul₂ X] [(volume : Measure X).IsMulLeftInvariant]
  [MulAction Λ Y] [Countable Y] {d : Λ →* X} {v : X → ℝ≥0∞} {f : Y → X → ℝ≥0∞}

def term (v : X → ℝ≥0∞) (f : Y → X → ℝ≥0∞) (c : Quotient (orbitRel Λ Y)) : ℝ≥0∞ := ∑' y : Quotient.mk _ ⁻¹' {c}, ∫⁻ x, v x * f y x

theorem tsum_term (h : Measurable v) (m : ∀ y, Measurable (f y)) : ∑' c, term (Λ := Λ) v f c = ∫⁻ x, v x * ∑' y, f y x := by
  simp only [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun _ => by fun_prop]
  exact ENNReal.tsum_fiberwise (fun y => ∫⁻ x, v x * f y x) _

variable (Λ) in
abbrev keeper (y : Y) : stabilizer Λ y →* Λ := Subgroup.subtype _

theorem exists_term (h : IsWeight d v) (y : Y) : ∃ u, IsWeight (d.comp (keeper Λ y)) u ∧
    ∀ f : Y → X → ℝ≥0∞, Measurable (f y) → (∀ γ x, f (γ • y) (d γ * x) = f y x) → term (Λ := Λ) v f ⟦y⟧ = ∫⁻ x, u x * f y x := by
  choose r e using fun β : Quotient.mk (orbitRel Λ Y) ⁻¹' {⟦y⟧} => show ∃ r : Λ, r • y = β from Quotient.exact β.2
  have := h.meas
  refine ⟨fun x => ∑' β, v (d (r β) * x), ⟨by fun_prop, fun x => ?_⟩, fun f m k => ?_⟩
  · have k (β z) : (r β * keeper Λ y z) • y = β := by rw [← e, mul_smul]; exact congrArg _ z.2
    have b : Bijective fun p : _ × _ => r p.2 * keeper Λ y p.1 := ⟨fun ⟨z, β⟩ ⟨z', β'⟩ q => by
      dsimp only at q
      obtain rfl : β = β' := Subtype.ext (by rw [← k β z, q, k])
      rw [Subtype.ext (mul_left_cancel q)], fun δ =>
      let β : Quotient.mk (orbitRel Λ Y) ⁻¹' {⟦y⟧} := ⟨δ • y, Quotient.sound ⟨δ, rfl⟩⟩
      ⟨(⟨(r β)⁻¹ * δ, (mul_smul ..).trans (inv_smul_eq_iff.2 (e β).symm)⟩, β), mul_inv_cancel_left ..⟩⟩
    rw [← h.sum x, ← (Equiv.ofBijective _ b).tsum_eq, ENNReal.tsum_prod']
    simp only [Equiv.ofBijective_apply, map_mul, mul_assoc, MonoidHom.comp_apply]
  · simp only [← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun _ => by fun_prop]
    refine tsum_congr fun β => ?_
    rw [← lintegral_mul_left_eq_self _ (d (r β)), ← e]; simp only [k]

theorem tsum_fixed [SFinite (volume : Measure X)] [Group H] [MeasureSpace H] [MeasurableMul₂ H] [MeasurableInv H] [(volume : Measure H).IsMulLeftInvariant] [SFinite (volume : Measure H)]
    {P : Subgroup H} {u : X × H → ℝ≥0∞} [Countable (H ⧸ P)] (p : MeasurableSet (P : Set H)) (h : Measurable u) (m : Measurable v) (b : H) :
    ∑' y : {y : H ⧸ P | b • y = y}, ∫⁻ x, mean u y.1 x * v x = (volume (P : Set H))⁻¹ * ∫⁻ x, u x * Set.indicator P (fun _ => v x.1) (x.2⁻¹ * b * x.2) := by
  have c (y : H ⧸ P) : MeasurableSet (Set.univ ×ˢ (QuotientGroup.mk ⁻¹' {y}) : Set (X × H)) :=
    y.induction_on fun t => .prod .univ (Orbits.coset_eq (P := P) t ▸ measurable_const_mul _ p)
  have k (y : H ⧸ P) : ∫⁻ x, mean u y x * v x = (volume (P : Set H))⁻¹ * ∫⁻ x in .univ ×ˢ (QuotientGroup.mk ⁻¹' {y}), u x * v x.1 := by
    have m : Measurable fun x : X × H => u x * v x.1 := by fun_prop
    rw [Measure.volume_eq_prod, setLIntegral_prod _ m.aemeasurable, setLIntegral_univ, ← lintegral_const_mul _ m.lintegral_prod_right']
    exact lintegral_congr fun x => by rw [mean, mul_assoc, ← lintegral_mul_const _ (by fun_prop)]
  simp only [k, ENNReal.tsum_mul_left]
  rw [← lintegral_iUnion (fun _ => c _) fun y y' z => Set.disjoint_left.2 fun x a b => z (Subtype.ext (a.2.symm.trans b.2)),
    ← lintegral_indicator (.iUnion fun _ => c _)]
  refine congrArg _ (lintegral_congr fun x => ?_)
  have e : b • (x.2 : H ⧸ P) = x.2 ↔ x.2⁻¹ * b * x.2 ∈ (P : Set H) := eq_comm.trans (QuotientGroup.eq.trans (by simp [mul_assoc]))
  by_cases q : b • (x.2 : H ⧸ P) = x.2
  · rw [Set.indicator_of_mem (e.1 q), Set.indicator_of_mem]; exact Set.mem_iUnion.2 ⟨⟨_, q⟩, trivial, rfl⟩
  · rw [Set.indicator_of_notMem (mt e.2 q), mul_zero, Set.indicator_of_notMem]
    exact fun m => (Set.mem_iUnion.1 m).elim fun y m => q (by rw [show (x.2 : H ⧸ P) = y from m.2]; exact y.2)

end

variable [Datum] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {Ψ : Addrˣ → ℝ≥0∞} {a : Fˣ} (R : Roots a)

def orbital (ι : Copy B) (Ψ : Addrˣ → ℝ≥0∞) (γ : Coset B a) (g : G) : ℝ≥0∞ := Ψ (g.1⁻¹ * ι.unit γ * g)

theorem orbital_smul {ι : Copy B} {u : Gamma B} {x : G} (e : x.1 = ι.unit u) (γ : Coset B a) (g) : orbital ι Ψ (u • γ) (x * g) = orbital ι Ψ γ g :=
  congrArg Ψ (by simp only [val_smul, Subgroup.coe_mul, e, map_mul, map_inv]; group)

def cell (S : Fin 2 → Finset (Fin n)) (Ψ : Addrˣ → ℝ≥0∞) (γ : Coset D' a) (x : AllPlacesGroup) : ℝ≥0∞ :=
  Set.indicator (parahoric S) (fun _ => orbital copy' Ψ γ x.1) (x.2⁻¹ * R.toSL γ * x.2)

variable (a) in
def trace (Ψ : Addrˣ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in domain (NormOneGroup.of (B := D) FullAdeleRing), ∑' γ : Coset D a, orbital copy Ψ γ (Full.toG x)

def traceAt (S : Fin 2 → Finset (Fin n)) (Ψ : Addrˣ → ℝ≥0∞) : ℝ≥0∞ := (volume (parahoric S : Set LocalSL))⁻¹ * ∫⁻ x in domain Γ.diag, ∑' γ, cell R S Ψ γ x

def inG : Gamma D →* G := Full.toG.comp (NormOneGroup.of FullAdeleRing)

instance : IsLattice inG where
  injective := .of_comp (f := G.toGc) (IsLattice.injective (d := ofD))
  finite c := (IsLattice.finite (d := ofD) (c.image G.continuous_toGc)).subset fun _ m => ⟨_, m, rfl⟩
  cocompact := by
    obtain ⟨C, c, k⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := D) FullAdeleRing)
    exact ⟨_, c.image Full.continuous_toG, Full.toG_surjective.forall.2 fun x => (k x).imp fun _ m => ⟨_, m, map_mul ..⟩⟩

theorem map_toG {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) : volume.map Full.toG = c • volume := by
  have := Measure.isHaarMeasure_map volume Full.toG Full.continuous_toG Full.toG_surjective
    (isProperMap_iff_tendsto_cocompact.1 (isProperMap_of_comp_of_t2 Full.continuous_toG G.continuous_toGc Canonical.Share.isProperMap_toGc)).2
  obtain ⟨b, e⟩ : ∃ b : ℝ≥0, volume.map Full.toG = b • volume := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  have k : b • (volume : Measure LeafGroup) = c • volume := by
    refine .trans ?_ ((Measure.map_map G.continuous_toGc.measurable Full.continuous_toG.measurable).trans haar)
    rw [e]; exact (Measure.map_smul _ G.continuous_toGc.aemeasurable).symm
  obtain ⟨K, p, q⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  rwa [← ENNReal.coe_injective ((ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds volume q).ne' p.measure_ne_top).1 congr($k K))]

def share (k : ℕ) (Ψ : Addrˣ → ℝ≥0∞) (γ : Quotient (orbitRel Γ (Coset D' a))) : ℝ≥0∞ :=
  ∑ S ∈ faces k, (volume (parahoric S : Set LocalSL))⁻¹ * term ((domain Γ.diag).indicator 1) (cell R S Ψ) γ

theorem commute_keeper (γ z) : Commute (Γ.toSL (keeper Γ γ z)) (R.toSL γ) := mul_inv_eq_iff_eq_mul.1 ((R.toSL_smul ..).symm.trans (congrArg _ z.2))

variable (meas : ∀ y, Measurable fun g : G => Ψ (g.1⁻¹ * y * g))
include meas

theorem trace_eq_tsum {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) :
    trace a Ψ = c * ∑' γ, term (Λ := Gamma D) ((domain inG).indicator 1) (orbital (a := a) copy Ψ) γ := by
  have w := isWeight_domain inG
  have t := Full.continuous_toG.measurable
  have k (γ : Coset D a) : Measurable (orbital copy Ψ γ) := meas _
  have m : Measurable fun x => ∑' γ : Coset D a, orbital copy Ψ γ x := by fun_prop
  rw [tsum_term w.meas k, ← smul_eq_mul, ← ENNReal.smul_def, ← lintegral_smul_measure, ← map_toG haar, lintegral_map (w.meas.fun_mul m) t, trace, lintegral_domain]
  refine (isWeight_domain (NormOneGroup.of (B := D) FullAdeleRing)).lintegral_eq ⟨w.meas.comp t, fun x => by simpa only [comp_apply, map_mul] using! w.sum _⟩ (m.comp t) fun γ x => ?_
  exact ((toPerm γ).tsum_eq _).symm.trans (tsum_congr fun δ => by rw [map_mul]; exact orbital_smul (Orbits.val_toG γ) ..)

theorem measurable_cell (S γ) : Measurable (cell R S Ψ γ) :=
  ((meas _).comp measurable_fst).indicator (s := (fun x : AllPlacesGroup => x.2⁻¹ * R.toSL γ * x.2) ⁻¹' parahoric S) ((isOpen_parahoric S).preimage (by fun_prop)).measurableSet

theorem tsum_share (k) : ∑' γ, share R k Ψ γ = ∑ S ∈ faces k, traceAt R S Ψ :=
  (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).trans <| Finset.sum_congr rfl fun S _ => by
    rw [ENNReal.tsum_mul_left, tsum_term (isWeight_domain Γ.diag).meas (measurable_cell R meas S), traceAt, lintegral_domain]

theorem exists_share (γ) : ∃ w, ∀ k, IsWeightOn (Γ.toG.comp (keeper Γ γ)) (Γ.toSL.comp (keeper Γ γ)) (fixedCells k (R.toSL γ)) w ∧
    share R k Ψ ⟦γ⟧ = Orbits.mass (fixedCells k (R.toSL γ)) w (orbital copy' Ψ γ) := by
  obtain ⟨u, w, e⟩ := exists_term (isWeight_domain Γ.diag) γ
  refine ⟨fun c => mean u c.2, fun k => ⟨⟨fun z c m => ⟨m.1, ?_⟩, fun _ => Orbits.measurable_mean w.meas _, fun x c m =>
    IsWeight.tsum_mean (d := Γ.toG.comp (keeper Γ γ)) (a := Γ.toSL.comp (keeper Γ γ)) w
      ((isOpen_parahoric _).measure_ne_zero _ ⟨1, one_mem _⟩) (Orbits.volume_parahoric m.1) c.2 x⟩, ?_⟩⟩
  · rw [smul_smul, MonoidHom.comp_apply, ← (commute_keeper R γ z).eq, mul_smul, m.2]
  let f : (Σ S : faces k, {y : LocalSL ⧸ parahoric S.1 | R.toSL γ • y = y}) ≃ fixedCells k (R.toSL γ) :=
    ⟨fun c => ⟨⟨c.1, c.2⟩, c.1.2, congrArg (Sigma.mk _) c.2.2⟩, fun c => ⟨⟨_, c.2.1⟩, c.1.2, eq_of_heq (Sigma.ext_iff.1 c.2.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Orbits.mass, ← f.tsum_eq, ENNReal.tsum_sigma', share, ← Finset.tsum_subtype]
  refine tsum_congr fun S => ?_
  have := QuotientGroup.discreteTopology (isOpen_parahoric S.1)
  have : Countable (LocalSL ⧸ parahoric S.1) := countable_of_Lindelof_of_discrete
  rw [e _ (measurable_cell R meas _ _) fun u x => congrArg₂ (fun r => Set.indicator _ fun _ => r) (orbital_smul (x := Γ.toG u) rfl γ x.1)
    (show (Γ.toSL u * x.2)⁻¹ * _ * (Γ.toSL u * x.2) = _ by rw [R.toSL_smul]; group)]
  exact (tsum_fixed (isOpen_parahoric S.1).measurableSet w.meas (meas _) _).symm

theorem Matched.exists_weight {γ} {γ' : Coset D' a} (h : Matched Ψ γ γ') : ∃ v, IsWeight (Γ.toG.comp (keeper Γ γ')) v ∧
    term (Λ := Gamma D) ((domain inG).indicator 1) (orbital copy Ψ) ⟦γ⟧ = ∫⁻ g, v g * orbital copy' Ψ γ' g := by
  obtain ⟨u, w, e⟩ := exists_term (isWeight_domain inG) γ
  obtain ⟨y, s, keep, k, c⟩ := h.conj
  obtain ⟨θ, t⟩ : ∃ θ : _ ≃ _, ∀ z, SemiconjBy y (copy'.unit (keeper Γ γ' z)) (copy.unit (keeper (Gamma D) γ (θ z))) := by
    have {B B' : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] {ι : Copy B} {ι' : Copy B'} {y} {x : Coset B a} {b : Coset B' a}
        (e : SemiconjBy y (ι.unit x) (ι'.unit b)) (i : Irreducible (baseReducedCharpoly x.1.1)) (z) : ∃ z', SemiconjBy y (ι.unit (keeper (Gamma B) x z)) (ι'.unit (keeper (Gamma B') b z')) := by
      obtain ⟨z', s, c⟩ := Copy.exists_commute (z := z.1.1) e i (mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val z.2))
      have := semiconjBy_iff_eq.1 (s.map unitReducedNorm)
      rw [Copy.unitReducedNorm_eq, Copy.unitReducedNorm_eq] at this
      exact ⟨⟨⟨z', (Units.map_injective (algebraMap F Scal).injective this).symm.trans z.1.2⟩, Subtype.ext c.mul_inv_cancel⟩, s⟩
    choose f a using this c h.irreducible'
    choose g b using this c.inv_symm_left h.irreducible
    exact ⟨⟨f, g, fun z => Subtype.ext (Subtype.ext (copy'.injective (mul_right_cancel ((b _).eq.symm.trans (a z).inv_symm_left)))),
      fun z => Subtype.ext (Subtype.ext (copy.injective (mul_left_cancel ((a _).inv_symm_left.eq.trans (b z).eq.symm))))⟩, a⟩
  obtain ⟨T, p, v⟩ : ∃ T : G → G, MeasurePreserving T ∧ ∀ g, (T g).1 = y * g * s⁻¹ :=
    ⟨_, (measurePreserving_mul_left volume (⟨y * s⁻¹, show unitReducedNorm _ = 1 by rw [map_mul, map_inv, k, mul_inv_cancel]⟩ : G)).comp (G.measurePreserving_conj s),
      fun g => show y * s⁻¹ * (s * g * s⁻¹) = y * g * s⁻¹ by group⟩
  have move {δ : Gamma D} {δ' : Γ} (c : SemiconjBy y (copy'.unit δ') (copy.unit δ)) (g) : T (Γ.toG δ' * g) = Full.toG (NormOneGroup.of FullAdeleRing δ) * T g :=
    Subtype.ext (by rw [v, Subgroup.coe_mul, Subgroup.coe_mul, v, Orbits.val_toG]; simp only [← mul_assoc, ← c.eq]; rfl)
  refine ⟨u ∘ T, ⟨w.meas.comp p.measurable, fun g => ?_⟩, ?_⟩
  · rw [← w.sum (T g), ← θ.tsum_eq]; exact tsum_congr fun z => congrArg u (move (t z) g)
  have m : Measurable (orbital copy Ψ γ) := meas _
  rw [e _ m fun u => orbital_smul (Orbits.val_toG u) _, ← p.lintegral_comp (w.meas.fun_mul m)]
  refine lintegral_congr fun g => congrArg (_ * ·) (.trans (congrArg Ψ ?_) (keep _))
  rw [v, ← mul_inv_eq_of_eq_mul c.eq]; group

theorem trace_eq {c : ℝ≥0} (haar : volume.map Full.toGc = c • volume) (stable : Stable Ψ) (regular : ∀ u, Ψ u ≠ 0 → ∀ f k, 2 ≤ k → reducedCharpoly u.1 ≠ f ^ k) :
    c * ∑ S ∈ faces 0, traceAt R S Ψ = c * ∑ S ∈ faces 1, traceAt R S Ψ + trace a Ψ := by
  obtain ⟨I, p, q, h, e, onto⟩ := exists_matching a stable
  have m (γ : Coset D' a) : Measurable (orbital copy' Ψ γ) := meas _
  have per (γ : Coset D' a) (z x) : orbital copy' Ψ γ (Γ.toG.comp (keeper Γ γ) z * x) = orbital copy' Ψ γ x :=
    (congrArg (orbital _ _ · _) z.2).symm.trans (orbital_smul (x := Γ.toG z.1) rfl γ x)
  have irr {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {ι : Copy B} {γ : Coset B a} {g} (z : orbital ι Ψ γ g ≠ 0) : Irreducible (baseReducedCharpoly γ.1.1) :=
    Orbits.irreducible_reducedCharpoly fun f k l o => regular _ z (f.map (algebraMap F Scal)) k l <| by
      rw [Units.val_mul, Units.val_mul, Orbits.reducedCharpoly_mul_comm, Units.mul_inv_cancel_left, ← Polynomial.map_pow, ← o]; exact ι.auxiliary_eq _
  choose w k s using exists_share R meas
  rw [trace_eq_tsum meas haar, ← mul_add, ← tsum_share R meas, ← tsum_share R meas]
  refine congrArg _ (Orbits.tsum_match (p := (⟦p ·⟧)) (q := (⟦q ·⟧)) (fun i j => Quotient.eq.trans ((e j i).trans (Quotient.eq (r := orbitRel Γ _)).symm)) (fun i => ?_)
    (Quotient.ind fun γ no => ?_) (Quotient.ind fun γ no => ?_))
  · obtain ⟨v, t, e⟩ := (h i).exists_weight meas
    have l (j) := R.of_irreducible ((elliptic_iff (h i).irreducible').2 ⟨_, (h i).eq.symm⟩ j)
    simp only [s, e, (k _ _).mass_eq_card t (m _) (per _), ← (Cells.finite (l · |>.fst) _).cast_ncard_eq, Cells.ncard_eq _ (l · |>.snd), ENat.toENNReal_coe]
    rw [Nat.cast_succ, add_one_mul]
  · by_cases i : Irreducible (baseReducedCharpoly γ.1.1)
    · obtain ⟨j, red⟩ := not_forall.1 (mt (elliptic_iff i).1 fun ⟨δ, e⟩ => no (((onto δ (e ▸ i)).2 γ e.symm).imp fun _ => congrArg _))
      obtain ⟨f, b, t⟩ := R.exists_pairing (Orbits.charpoly_matL .. ▸ i.separable.map) red
      rw [s, s]
      exact (k γ 0).mass_eq_of_bijOn (k γ 1) (m γ) (per γ) b fun z => t _ (commute_keeper R γ z)
    simp only [s, Orbits.mass, show ∀ g, orbital copy' Ψ γ g = 0 from fun _ => by_contra fun z => i (irr z), mul_zero, lintegral_zero, tsum_zero]
  · obtain ⟨u, -, e⟩ := exists_term (isWeight_domain inG) γ
    have z (x) : orbital copy Ψ γ x = 0 := by_contra fun z => no ((onto γ (irr z)).1.imp fun _ => congrArg _)
    simp only [e (orbital copy Ψ) (meas _) fun u => orbital_smul (Orbits.val_toG u) _, z, mul_zero, lintegral_zero]

end SteinbergForms.Definite.Wang.Twisted
