import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.CharacterMultiplicity
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ContinuousParameters
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ArtinFactor
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
namespace Global
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc Lift
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI)

variable {D : Datum} (B : Base D) (cA : Compatibility D) {k : Fld} [NumberField k] {m : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat m}
include B

theorem mem (g : D.Z) : D.H (inc k) g ↔ g ∈ (Gal k).comap D.gal := ((B.bridge k).2 D).1 g

theorem isRep {r : Grp D k →* U m} (hr : Continuous r) (e : ∀ z : Grp D k, ρ z = (r z).val) : D.IsRep (inc k) ρ := by
  refine ⟨(e 1).trans (by rw [map_one]; rfl), fun g h a b => ?_, fun g a => ?_, ?_⟩
  · refine (e (⟨g, (mem B g).1 a⟩ * ⟨h, (mem B h).1 b⟩)).trans ?_
    rw [map_mul, e ⟨g, (mem B g).1 a⟩, e ⟨h, (mem B h).1 b⟩]
    rfl
  · rw [e ⟨g, (mem B g).1 a⟩]
    exact Matrix.mem_unitaryGroup_iff'.1 (r _).2
  · have : {g | D.H (inc k) g} = ((Gal k).comap D.gal : Set D.Z) := Set.ext (mem B)
    rw [this, continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hr).congr fun h => (e h).symm

theorem exists_hom (h : D.IsRep (inc k) ρ) : ∃ r : Grp D k →* U m, Continuous r ∧ ∀ z : Grp D k, ρ z = (r z).val :=
  ⟨MonoidHom.mk' (fun z => ⟨ρ z, mem_unitaryGroup_iff'.2 (h.unitary _ ((mem B _).2 z.2))⟩) fun a b => Subtype.ext (h.mul _ _ ((mem B _).2 a.2) ((mem B _).2 b.2)),
    (h.cont.comp_continuous continuous_subtype_val fun z => (mem B _).2 z.2).subtype_mk _, fun _ => rfl⟩

theorem irred {r : Grp D k →* U m} (e : ∀ z : Grp D k, ρ z = (r z).val) : LocalLanglandsTheory.Irreducible k D ρ ↔ Irred (mat r) := by
  refine and_congr_right fun _ => forall_congr' fun V => imp_congr_left ⟨fun a z y hy => ?_, fun a g hg y hy => ?_⟩
  · have := a z ((mem B _).2 z.2) y hy
    rwa [e] at this
  · rw [e ⟨g, (mem B g).1 hg⟩]
    exact a _ y hy

theorem weilAt {p x σ} (h : σ ∈ WW k (D.prime p x)) : D.Weil (inc k) (PolarisedDeformation.pt k _ (B.weil.max p x).1).v p x σ (deg k (D.prime p x) σ) :=
  (((B.bridge k).2 D).2 p x (B.weil.max p x).1 _ σ _).2 ⟨rfl, h, rfl⟩

theorem sat_power (c : ℂ) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.SphI {normPower k c} v ∧ ∀ p x σ (j : ℕ), D.Weil (inc k) v p x σ (-j) →
    ((AutomorphicTensorProduct.satI {normPower k c} v).map (· ^ j)).sum = nrm k (D.prime p x) c σ := by
  have s := LFunctionPoles.sat_normPower B.prerequisites₃.inn.glob c v
  refine ⟨fun π h => Multiset.mem_singleton.1 h ▸ s.1, fun p x σ j w => ?_⟩
  obtain ⟨rfl, -, d⟩ := (((B.bridge k).2 D).2 p x (B.weil.max p x).1 _ σ _).1 w
  have q : GaloisComparison.qq k (D.prime p x) = Ideal.absNorm (PolarisedDeformation.pt k _ (B.weil.max p x).1).v.asIdeal := (weil.phi (PolarisedDeformation.pt k _ (B.weil.max p x).1)).2.2.2
  rw [show AutomorphicTensorProduct.satI {normPower k c} _ = _ from (Multiset.singleton_bind _ _).trans s.2, Multiset.map_singleton, Multiset.sum_singleton, nrm, d, q, SymplecticTransfer.qv,
    ofReal_natCast, ← cpow_nat_mul]
  congr 1
  push_cast
  ring

omit B in
theorem unit_power (τ : ℝ) : AutomorphicTensorProduct.Unit {normPower k (-(τ * I))} := fun _ h => Multiset.mem_singleton.1 h ▸ ((LFunctionPoles.normPowers k).2.2.2 τ).1

theorem exists_norm (τ : ℝ) : ∃ ν, IsNorm D k (-(τ * I)) ν := by
  obtain ⟨ρ, a⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat 1, IsAttachedParameter {normPower k (-(τ * I))} D ρ := (B.lawsA k).par _ (unit_power τ)
  obtain ⟨r, c, e⟩ := exists_hom B a.2.1
  obtain ⟨ν, hν⟩ : ∃ ν : Grp D k →* ℂ, ∀ z, ν z = (r z).val.det := ⟨detMonoidHom.comp (mat r), fun _ => rfl⟩
  have neg : ∀ p x s (z : Grp D k), ∀ σ ∈ WW k (D.prime p x), ∀ j : ℕ, deg k (D.prime p x) σ = -j → z = D.loc p x σ s → ν z = nrm k (D.prime p x) (-(τ * I)) σ :=
    fun p x s z σ h j d hz => by
      have w := weilAt B h
      rw [d] at w
      rw [← (sat_power B _ _).2 p x σ j w, ← (B.lawsA k).good _ ρ _ a _ (sat_power B _ _).1 p x σ j s w, ← hz, e, hν, det_fin_one, trace_fin_one]
  refine ⟨ν, (continuous_subtype_val.comp c).matrix_det.congr fun z => (hν z).symm, fun z => ?_, fun p x s z σ h hz => ?_⟩
  · rw [hν]
    exact CStarRing.norm_of_mem_unitary (det_of_mem_unitary (r z).2)
  obtain ⟨j, d | d⟩ := Int.eq_nat_or_neg (deg k (D.prime p x) σ)
  · have d' : deg k (D.prime p x) σ⁻¹ = -deg k (D.prime p x) σ := weil_deg_inv₂ weil (PolarisedDeformation.pt k _ (B.weil.max p x).1) h
    have i := B.weil.mul p x σ σ⁻¹ s s⁻¹ (B.weil.inW k _ _ _ _ _ _ (weilAt B h)).1 (B.weil.inW k _ _ _ _ _ _ (weilAt B (inv_mem h))).1
    rw [mul_inv_cancel, mul_inv_cancel, B.weil.one, ← hz] at i
    have := neg p x s⁻¹ z⁻¹ σ⁻¹ (inv_mem h) j (by rw [d', d]) (inv_eq_of_mul_eq_one_right i.symm)
    rw [map_inv, nrm, d', Int.cast_neg, neg_mul, cpow_neg] at this
    exact inv_injective this
  · exact neg p x s z σ h j d hz

theorem exists_attached_normPower {τ : ℝ} {ν} (h : IsNorm D k (-(τ * I)) ν) : ∃ ρ : D.Z → LocalLanglandsTheory.Mat 1, IsAttachedParameter {normPower k (-(τ * I))} D ρ ∧ ∀ z : Grp D k, (ρ z).trace = ν z := by
  let r : Grp D k →* U 1 := MonoidHom.mk' (fun z => ⟨ν z • 1, mem_unitaryGroup_iff.2 (by
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_def, mul_conj', h.2.1]
    simp)⟩) fun a b => Subtype.ext (by
      show ν (a * b) • (1 : LocalLanglandsTheory.Mat 1) = (ν a • 1) * (ν b • 1)
      rw [smul_mul_smul_comm, mul_one, map_mul])
  obtain ⟨ρ, i, e⟩ := FunctorialityConsequences.isRep B k r ((h.1.smul continuous_const).subtype_mk _)
  have t : ∀ z : Grp D k, (ρ z).trace = ν z := fun z => by
    rw [e]
    show (ν z • (1 : LocalLanglandsTheory.Mat 1)).trace = _
    simp
  refine ⟨ρ, ⟨unit_power τ, i, .of_forall fun v p x σ j s w => ?_⟩, t⟩
  rw [(sat_power B _ v).2 p x σ j w]
  exact (t ⟨_, (mem B _).1 ((B.weil.inW k _ _ _ _ _ _ w).2 s)⟩).trans
    (h.2.2 p x s _ σ ((((B.bridge k).2 D).2 p x (B.weil.max p x).1 _ σ _).1 w).2.1 rfl)

theorem unique_norm (τ : ℝ) : ∃! ν, IsNorm D k (-(τ * I)) ν := existsUnique_of_exists_of_unique (exists_norm B τ) fun ν ν' h h' => MonoidHom.ext fun z => by
  obtain ⟨ρ, a, e⟩ := exists_attached_normPower B h
  obtain ⟨ρ', a', e'⟩ := exists_attached_normPower B h'
  rw [← e, ← e']
  exact ((B.lawsA k).inj _ _ _ _ _ _ a a').1 rfl z ((mem B _).2 z.2)

theorem exists_irr {π : CF k} (a : IsAttachedParameter {π} D ρ) : ∃ θ : IrreducibleCharacters ℂ (Grp D k), ∀ z : Grp D k, θ.1 z = (ρ z).trace := by
  obtain ⟨r, -, e⟩ := exists_hom B a.2.1
  exact ⟨⟨_, m, mat r, (irred B e).1 ((GlobalCorrespondence₂.irr B a).1 rfl), rfl⟩, fun z => by rw [e]; rfl⟩

theorem constituents {π₀ : CF k} (a₀ : IsAttachedParameter {π₀} D ρ) (θ₀ : IrreducibleCharacters ℂ (Grp D k)) (e₀ : ∀ z : Grp D k, θ₀.1 z = (ρ z).trace) (Y : Isob k) :
    ∀ n (R : D.Z → LocalLanglandsTheory.Mat n), IsAttachedParameter Y D R → ∃ M : Multiset (IrreducibleCharacters ℂ (Grp D k)), (∀ z : Grp D k, (M.map fun θ => θ.1).sum z = (R z).trace) ∧ M.count θ₀ = Y.count π₀ := by
  have L := B.lawsA k
  induction Y using Multiset.induction_on with
  | empty =>
    intro n R a
    obtain rfl : n = 0 := L.dim _ _ _ a
    exact ⟨0, fun z => by simp [Matrix.trace], by simp⟩
  | cons π Y ih =>
    intro n R a
    obtain ⟨r, hr⟩ := L.par {π} fun τ hτ => a.1 τ (by rw [Multiset.mem_singleton.1 hτ]; exact Multiset.mem_cons_self _ _)
    obtain ⟨r', hr'⟩ := L.par Y fun τ hτ => a.1 τ (Multiset.mem_cons_of_mem hτ)
    obtain ⟨t, ht, et⟩ := (B.reps k).add _ _ (fun z => (r z).trace) (fun z => (r' z).trace) ⟨r, hr.2.1, fun _ _ => rfl⟩ ⟨r', hr'.2.1, fun _ _ => rfl⟩
    obtain ⟨M, m1, m2⟩ := ih _ r' hr'
    obtain ⟨θ, e⟩ := exists_irr B hr
    refine ⟨θ ::ₘ M, fun z => ?_, ?_⟩
    · have hz := (mem B _).2 z.2
      rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, m1, e]
      exact (((L.inj _ _ R t _ _ a (L.add _ _ _ r r' t _ _ hr hr' ht et)).1 (Multiset.singleton_add π Y).symm z hz).trans (et z hz)).symm
    · rw [Multiset.count_cons, Multiset.count_cons, m2]
      refine congrArg _ (if_congr (Iff.symm (Multiset.singleton_inj.symm.trans ((L.inj _ _ _ _ _ _ a₀ hr).trans ⟨fun c => Subtype.ext (funext fun z => ?_), fun c g hg => ?_⟩))) rfl rfl)
      · rw [e₀, e]
        exact c z ((mem B _).2 z.2)
      · exact (e₀ ⟨g, (mem B _).1 hg⟩).symm.trans (c ▸ e _)

theorem count_eq {Y : Isob k} (a : IsAttachedParameter Y D ρ) {r : Grp D k →* U m} (e : ∀ z : Grp D k, ρ z = (r z).val) {τ : ℝ} {ν} (h : IsNorm D k (-(τ * I)) ν) :
    (poles Y).count τ = Transfer.multiplicity r ν := by
  obtain ⟨ρ₀, a₀, e₀⟩ := exists_attached_normPower B h
  obtain ⟨θ, t⟩ := exists_irr B a₀
  obtain ⟨M, m1, m2⟩ := constituents B a₀ θ t Y m ρ a
  rw [LFunctionPoles.count_poles, ← m2]
  exact (multiplicity_eq r ν h.2.1 θ (funext fun z => (t z).trans (e₀ z)) M (funext fun z => (m1 z).trans (by rw [e]; rfl))).symm

variable {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) {φ φ' : Grp D k →* Lift.L k f}

theorem comp_cont (h : IsGlobal D k f φ) {r : Lift.L k f →* U m} (hr : Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) :
    Continuous (r.comp φ) :=
  hr.comp (h.cont.prodMk (continuous_induced_rng.2 ((B.weil.galCont.comp continuous_subtype_val).congr fun z => (h.1 z).symm)))

include cA

theorem attached_of_trace_eq₂ {A : Isob k} (hA : AutomorphicTensorProduct.Unit A) (h : D.IsRep (inc k) ρ)
    (c : ∀ p x c, ∀ σ ∈ WW k (D.prime p x), (ρ (D.loc p x σ c)).trace = finiteParameterCharacter A (D.prime p x) σ c) : IsAttachedParameter A D ρ := by
  obtain ⟨r, hr⟩ := (B.lawsA k).par A hA
  refine ⟨hA, h, hr.2.2.mono fun v hv p x σ m u hw => ?_⟩
  have hσ := ((((B.bridge k).2 D).2 p x (B.weil.max p x).1 v σ _).1 hw).2.1
  rw [c p x u σ hσ, ← (cA k A _ r hr).fin p x u σ hσ]
  exact hv p x σ m u hw

theorem character (h : IsGlobal D k f φ) {r : Lift.L k f →* U m} {Y : Isob k} (a : IsAttachedParameter Y D ρ) (e : ∀ z : Grp D k, ρ z = (r (φ z)).val) {P : Ideal (𝓞 Qb)}
    (hP : P.IsMaximal) {l} (hl : IsFin k f P l) (g) : (r (l g)).val.trace = finiteParameterCharacter Y P g.1 g.2 := by
  obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
  obtain ⟨l₀, h₀, z⟩ := h.fin p x
  obtain ⟨z, z1, z2⟩ := z g
  obtain ⟨b, -, c⟩ := fin_conj s_unitary h₀ hl
  rw [c, map_mul, map_mul, map_inv, Lift.trace_conj, z2, ← e, z1]
  exact (cA k Y _ ρ a).fin p x g.2 g.1 g.1.2

include hf

theorem exists_global : ∃ φ, IsGlobal D k f φ := by
  have H : ∀ (K : Fld) [NumberField K] g, D.H (inc K) g ↔ D.gal g ∈ Gal K := fun K _ => ((B.bridge K).2 D).1
  choose ρ hρ using fun i => (B.lawsA (E i)).par (f i) (hf i).2
  have cρ := fun i => cA (E i) (f i) _ (ρ i) (hρ i)
  obtain ⟨Φ, hR, hC, hT⟩ := FunctorialityConsequences.shapiro B k E (fun i => AutomorphicTensorProduct.rank (f i)) ρ fun i => (hρ i).2.1
  refine ⟨Φ, hR, hC.fst, fun p x => ?_, fun x => ?_⟩
  · have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ (weilAt B σ.2)
    let w : WW k (D.prime p x) × SU2 →* (Gal k).comap D.gal := MonoidHom.mk' (fun g => ⟨D.loc p x g.1 g.2, (H k _).1 ((W g.1).2 g.2)⟩)
      fun g g' => Subtype.ext (B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1)
    refine ⟨Φ.comp w, fun g => ?_, fun g => ⟨w g, rfl, rfl⟩⟩
    have eg : D.gal (w g) = g.1 := B.weil.gal p x g.1 g.2 (W g.1).1
    refine ⟨(hR _).trans eg, fun i t ht => ?_⟩
    obtain ⟨z, hz⟩ := D.onto t
    refine (hT (w g) i t z hz (by rw [eg]; exact ht)).trans ?_
    have e1 := B.weil.move p x z
    have e2 := B.weil.conjugation₂ p x z g.1 g.2
    have e3 := (cρ i).fin p (x * z) g.2 ((t : GQ)⁻¹ * g.1 * t)
    have e4 := (B.weil.max p (x * z)).1
    rw [hz] at e1 e2
    rw [e1] at e3 e4
    rw [e2] at e3
    exact e3 (FunctorialityConsequences.conj_mem_weilGroup (hf i).1 (B.weil.max p x).1 e4 t.2 g.1.2 ht)
  · have g1 : ∀ u, D.gal (x⁻¹ * D.ι u * x) = 1 := fun u => by rw [map_mul, map_mul, D.ι_gal, mul_one, ← map_mul, inv_mul_cancel, map_one]
    let w : ℂˣ →* (Gal k).comap D.gal := MonoidHom.mk' (fun u => ⟨x⁻¹ * D.ι u * x, by rw [Subgroup.mem_comap, g1]; exact one_mem _⟩)
      fun u u' => Subtype.ext (by
        change x⁻¹ * D.ι (u * u') * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι u' * x)
        rw [map_mul]; group)
    have ew : ∀ u, (w u : D.Z) = x⁻¹ * D.ι u * x := fun _ => rfl
    have inf : IsInf k f (D.e.comp (D.gal x : Qb →+* Qb)) (Φ.comp w) := fun u => ⟨Subtype.ext ((hR _).trans (g1 u)), fun i t => by
      obtain ⟨z, hz⟩ := D.onto t
      refine (hT (w u) i t z hz (by rw [ew, g1, mul_one, inv_mul_cancel]; exact one_mem _)).trans ?_
      rw [← hz, FunctorialityConsequences.along_eq, ← (cρ i).complex, ew]
      congr 2
      group⟩
    refine ⟨Φ.comp w, inf, fun u => ⟨w u, rfl, rfl⟩, fun J hJ => ?_⟩
    have gj : D.gal (x⁻¹ * D.j * x) = (Φ J).right := by rw [hR, hJ]
    have eJ : ∀ u, ((J * w u : (Gal k).comap D.gal) : D.Z) = x⁻¹ * (D.j * D.ι u) * x := fun u => by
      rw [Subgroup.coe_mul, hJ, ew]
      group
    have eΦ : ∀ u, Φ J * (Φ.comp w) u = Φ (J * w u) := fun u => (map_mul Φ _ _).symm
    refine ⟨inf, fun a => ?_, (map_mul Φ _ _).symm.trans (congrArg Φ (Subtype.ext ?_)), fun u u' hu => ?_, fun u i t ht => ?_⟩
    · rw [← gj]
      refine Eq.trans (congrArg D.e ?_) (D.j_gal (D.gal x a))
      change (D.gal x * D.gal (x⁻¹ * D.j * x)) a = (D.gal D.j * D.gal x) a
      rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
    · rw [Subgroup.coe_mul, hJ, ew, ← D.j_sq]
      simp only [mul_assoc, mul_inv_cancel_left]
    · refine (eΦ u).trans ((congrArg Φ (Subtype.ext ?_)).trans (map_mul Φ (w u') J))
      rw [eJ, D.j_conj u u' hu, Subgroup.coe_mul, hJ, ew]
      group
    · obtain ⟨z, hz⟩ := D.onto t
      have gu : D.gal (J * w u : (Gal k).comap D.gal) = (Φ J).right := by
        rw [Subgroup.coe_mul, map_mul, ew, g1, mul_one, hR]
      have hz' : D.H (inc (E i)) ((x * z)⁻¹ * D.j * (x * z)) := by
        have : (x * z)⁻¹ * D.j * (x * z) = z⁻¹ * (x⁻¹ * D.j * x) * z := by group
        rw [H, this, map_mul, map_mul, gj, map_inv, hz]
        exact ht
      rw [eΦ]
      refine (hT _ i t z hz (by rw [gu]; exact ht)).trans ?_
      rw [← hz, FunctorialityConsequences.along_eq, ← (cρ i).real _ u hz', eJ]
      congr 2
      group

theorem entry (h : IsGlobal D k f φ) (i) : ∃ R : D.Z → LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank (f i)), IsAttachedParameter (f i) D R ∧ ∀ (g : Grp D k) (t : Gal k) (y : D.Z), D.gal y = t →
    (t : GQ)⁻¹ * D.gal g * t ∈ Gal (E i) → ((φ g).left i t).val.trace = (R (y⁻¹ * g * y)).trace := by
  have le : (Gal (E i)).comap D.gal ≤ (Gal k).comap D.gal := fun g hg => (mem B g).1 fun a => (mem B g).2 hg ⟨a, (hf i).1 a.2⟩
  have mul : ∀ g g' (t t' : Gal k), (t : GQ)⁻¹ * D.gal g.1 * t' ∈ Gal (E i) → (φ (g * g')).left i t = (φ g).left i t * (φ g').left i t' := fun g g' t t' c => by
    rw [← h.1] at c
    rw [map_mul, ← (FunctorialityConsequences.fix_iff (φ g).right t t').2 c]
    rfl
  let r : Grp D (E i) →* U (AutomorphicTensorProduct.rank (f i)) := MonoidHom.mk' (fun g => (φ ⟨g, le g.2⟩).left i (1 : Gal k)) fun g g' =>
    mul ⟨g, le g.2⟩ ⟨g', le g'.2⟩ 1 1 (by
      rw [OneMemClass.coe_one, inv_one, one_mul, mul_one]
      exact g.2)
  obtain ⟨R, rep, e⟩ := FunctorialityConsequences.isRep B (E i) r
    ((continuous_apply _).comp ((continuous_apply i).comp (h.cont.comp (continuous_subtype_val.subtype_mk fun g => le g.2))))
  refine ⟨R, attached_of_trace_eq₂ B cA (hf i).2 rep fun p x c σ hσ => ?_, fun g t y hy ht => ?_⟩
  · have hP := (B.weil.max p x).1
    have w : WW (E i) (D.prime p x) = WW k (D.prime p x) ⊓ Gal (E i) := (weil.sub (PolarisedDeformation.pt k _ hP) (PolarisedDeformation.pt (E i) _ hP) ⟨(hf i).1, rfl⟩).1
    have hσ' := w.le hσ
    obtain ⟨l, hl, z⟩ := h.fin p x
    obtain ⟨⟨z, z0⟩, z1, z2⟩ := z (⟨σ, hσ'.1⟩, c)
    obtain rfl : z = D.loc p x σ c := z1
    have := (hl (⟨σ, hσ'.1⟩, c)).2 i 1 (by
      rw [OneMemClass.coe_one, inv_one, one_mul, mul_one]
      exact hσ'.2)
    rw [z2, OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] at this
    exact (congrArg Matrix.trace (e ⟨_, (mem B _).1 ((B.weil.inW _ _ _ _ _ _ _ (weilAt B hσ)).2 c)⟩)).trans this
  · have y0 : y ∈ (Gal k).comap D.gal := by rw [Subgroup.mem_comap, hy]; exact t.2
    have g0 : y⁻¹ * g * y ∈ (Gal (E i)).comap D.gal := by rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hy]; exact ht
    have e1 := mul g ⟨y, y0⟩ t t ht
    have e2 := mul ⟨y, y0⟩ ⟨_, le g0⟩ t 1 (by
      rw [OneMemClass.coe_one, mul_one, hy, inv_mul_cancel]
      exact one_mem _)
    have e3 : g * ⟨y, y0⟩ = ⟨y, y0⟩ * ⟨_, le g0⟩ := Subtype.ext (by
      show g.1 * y = y * (y⁻¹ * g.1 * y)
      group)
    rw [e3, e2] at e1
    rw [eq_mul_inv_of_mul_eq e1.symm, Lift.trace_conj]
    exact (congrArg Matrix.trace (e ⟨_, g0⟩)).symm

theorem unique_global (h : IsGlobal D k f φ) (h' : IsGlobal D k f φ') : ∃ a : Lift.L k f, a.right = 1 ∧ ∀ z, φ' z = a * φ z * a⁻¹ :=
  s_shapiro s_unitary _ k s E _ φ φ' (fun g => Subtype.ext ((h.1 g).trans (h'.1 g).symm)) fun g i t ht => by
    rw [h.1] at ht
    obtain ⟨R, a, e⟩ := entry B cA hf h i
    obtain ⟨R', a', e'⟩ := entry B cA hf h' i
    obtain ⟨y, hy⟩ := D.onto t
    rw [e g t y hy ht, e' g t y hy ht]
    exact ((B.lawsA (E i)).inj _ _ _ _ _ _ a a').1 rfl _ ((mem B _).2 (by rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hy]; exact ht))

theorem lift_iff (GR : Lift.GrandRiemann) (h : IsGlobal D k f φ) {r : Lift.L k f →* U m}
    (hr : Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) {Y : Isob k} (a : IsAttachedParameter Y D ρ) (e : ∀ z : Grp D k, ρ z = (r (φ z)).val)
    (Y' : Isob k) : IsLift r Y' ↔ Y' = Y := by
  obtain ⟨-, ⟨l⟩, H⟩ := GR.2 k s E f hf
  obtain ⟨F, Y₀, -, -, -, -, o, -, -, -, -, -, -, u, -, f1, f2, f3, un⟩ := H m r hr
  obtain rfl : Y = Y₀ := un Y a.1 (.of_forall fun v => Artin.unique_sum (((o l F).2 rfl).1 v).2
    ⟨((s_small B.prerequisites₃ k Y).2 v).2.2 (cA k Y _ ρ a).temperedFin, fun g => by
      rw [← ((s_small B.prerequisites₃ k Y).2 v).2.1]
      exact character B cA h a e (ptV k v).max (l.isFin v) g⟩)
  refine ⟨fun ⟨u', F', o', g1, _⟩ => ?_, fun c => c ▸ ⟨u, F, o, f1, f2, f3⟩⟩
  obtain rfl : F' = F := (o l F').1 ((o' l F').2 rfl)
  exact un Y' u' (.of_forall g1)

end Global

open Global LocalLanglandsTheory in
theorem s_global : St_global := fun GR D hD k _ => by
  have B := Pairs.base hD
  have cA := (localGlobal.2 D hD).1
  refine ⟨unique_norm B, fun s E _ f hf => ⟨(GR.2 k s E f hf).2.1, exists_global B cA hf, fun _ _ => unique_global B cA hf, fun m r hr => ?_⟩⟩
  obtain ⟨φ₀, h₀⟩ := exists_global B cA hf
  obtain ⟨ρ₀, i₀, e₀⟩ := FunctorialityConsequences.isRep B k _ (comp_cont B h₀ hr)
  obtain ⟨Y, a₀⟩ := (B.lawsA k).aut m ρ₀ i₀
  have l₀ := lift_iff B cA hf GR h₀ hr a₀ e₀
  refine ⟨⟨Y, (l₀ Y).2 rfl, fun Y' => (l₀ Y').1⟩, fun Y' hY => ?_⟩
  obtain rfl := (l₀ Y').1 hY
  have c₀ := cA k _ _ _ a₀
  refine ⟨c₀.temperedFin, c₀.temperedInf, fun φ h => ?_, (bar m).comp r, fun a => ?_, (bar_cont m).comp hr, ?_⟩
  · have key : ∀ ρ : D.Z → LocalLanglandsTheory.Mat m, (∀ z : Grp D k, ρ z = (r (φ z)).val) → IsAttachedParameter Y' D ρ := fun ρ e => by
      obtain ⟨X, a⟩ := (B.lawsA k).aut m ρ (isRep B (comp_cont B h hr) e)
      exact (lift_iff B cA hf GR h hr a e Y').1 hY ▸ a
    obtain ⟨ρ, -, e⟩ := FunctorialityConsequences.isRep B k _ (comp_cont B h hr)
    exact ⟨fun ρ e => ⟨(key ρ e).2.1, cA k _ _ _ (key ρ e)⟩, (GlobalCorrespondence₂.irr B (key ρ e)).trans (irred B e), fun τ ν n => count_eq B (key ρ e) e n⟩
  · rw [map_inv]
    rfl
  · have hr' : Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × CharactersWithLocalConditions.Gal k => (bar m).comp r ⟨a.1, a.2⟩ := (bar_cont m).comp hr
    obtain ⟨ρ, i, e⟩ := FunctorialityConsequences.isRep B k _ (comp_cont B h₀ hr')
    refine (lift_iff B cA hf GR h₀ hr' ((B.lawsA k).dual m ρ₀ ρ Y' a₀ i fun g hg => ?_) e _).2 rfl
    rw [e ⟨g, (mem B g).1 hg⟩, e₀ ⟨g, (mem B g).1 hg⟩]
    exact bar_trace _

end MainClauses.ArithmeticGeometry.Transfer
