import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.TensorProduct
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.ExteriorPowers
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ParameterExponents
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Conductor

noncomputable section

open MeasureTheory Filter Topology NumberField FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Hodge FontaineMazurTheory.Local.Infinity FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Weights

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {w w' r : ℕ} {H : Subgroup Gal(Ω/ℚ)} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Θ Θ' : Multiset ℤ} {K : Type} [Group K] [TowerGroup K]
  {Λ : DepthSpace} {G : Ground Λ} {T : Tower K Ω G} {σ : PadicAlgCl ℓ →+* ℂ} {h : ℂˣ →* Pt K} {U : K → Matrix (Fin r) (Fin r) ℂ}

theorem hasAngles_mul : HasAngles T σ h w τ Θ → HasAngles T σ h w' τ' Θ' → HasAngles T σ h (w + w') (τ * τ') (sums Θ Θ') :=
  fun ⟨f, a, e⟩ ⟨f', b, e'⟩ => ⟨f * f', ⟨a.1.mul b.1, fun v p g => by simp [a.2 v p g, b.2 v p g, pow_add, div_mul_div_comm]⟩,
    fun z => (congrArg₂ (· * ·) (e z) (e' z)).trans (sum_map_sums (zpow_add₀ (by simp)) Θ Θ').symm⟩

theorem hasAngles_exteriorOn (has : HasAngles T σ h w τ Θ) (ar : Arith H w τ) (u : T.Realises σ H w τ U) (one : ∀ z, T.gal (h z).sheet = 1) (k : ℕ) :
    HasAngles T σ h (k * w) (exteriorOn H k τ) ((Θ.powersetCard k).map Multiset.sum) := by
  obtain ⟨f, a, e⟩ := has
  obtain rfl := a.unique (reads_trace u)
  have tr : IsTrace (H.comap T.gal) fun k => (U k).trace :=
    ⟨fun _ no => by simp [u.zero no], r, ⟨⟨fun k => U k, IsForm.realised_one u⟩, fun a b => u.map_mul a.2 b.2⟩, fun _ => rfl⟩
  refine ⟨_, ⟨continuous_exteriorOn tr (ar.isOpen.preimage T.continuous_gal) a.1 k, fun v p g => ?_⟩, fun z => ?_⟩
  · by_cases mem : T.gal (T.sheet v) ∈ H
    swap
    · simp [exteriorOn, res, mem]
    rw [exteriorOn, exteriorOn, res_of_mem mem, res_of_mem (H := H.comap T.gal) mem, exterior,
      eigenvalues_eq (Z := (eigenvalues τ (T.gal (T.sheet v))).map (σ · / (√(T.prime v) : ℝ) ^ w)) fun i => by
        simpa [ar.isTrace.apply_pow mem, map_multiset_sum, div_pow, Multiset.sum_map_div, pow_mul'] using u.trace_eq v p g 1 i]
    simp only [exterior, Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_div]
    refine congrArg _ (Multiset.map_congr rfl fun s m => ?_)
    simp [map_multiset_prod, (Multiset.mem_powersetCard.1 m).2, pow_mul']
  · have pow (i : ℕ) : (h z).sheet ^ i = (h (z ^ i)).sheet := by induction i <;> simp_all [pow_succ]
    rw [exteriorOn, res_of_mem (by simp [one]), exterior, eigenvalues_eq (Z := Θ.map fun k => ((z : ℂ) / ‖(z : ℂ)‖) ^ k) fun i => by
      rw [pow]
      refine (e _).trans ?_
      simp only [angleTrace, Units.val_pow_eq_pow_val, norm_pow, Complex.ofReal_pow, ← div_pow, Multiset.map_map, Function.comp_def]
      simp only [← zpow_natCast, ← zpow_mul, mul_comm]]
    simp only [angleTrace, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun s _ => s.induction (by simp) fun x s ih => by simpa [zpow_add₀] using .inl ih)

end

variable [IsAlgClosed Ω] {𝔔 : ∀ p, PrimeAbove Ω p} (𝒮 : Set (Parameter 𝔔)) {ι : Type}

structure Serves (σ : ι → PadicAlgCl ℓ →+* ℂ) (E : Subfield (PadicAlgCl ℓ)) (R : ι → ℕ → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ → Prop)
    (x : Entry Ω ℓ) : Prop extends x.IsServed E R where
  wedge : ∀ j Θ k, R j x.w x.τ Θ → R j (k * x.w) (exteriorOn x.H k x.τ) ((Θ.powersetCard k).map Multiset.sum)
  parameter : x.H = ⊤ → ∀ j Θ P, Belongs (σ j) 𝒮 x.w x.τ P → R j x.w x.τ Θ → P.angles = Θ

structure IsTensorial (σ : PadicAlgCl ℓ →+* ℂ) (Θ : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ) : Prop extends IsAngles Θ where
  product : ∀ {H w w' τ τ'}, Arith H w τ → Arith H w' τ' → Θ (τ * τ') = sums (Θ τ) (Θ τ')
  wedge : ∀ {H w τ} k, Arith H w τ → Θ (exteriorOn H k τ) = ((Θ τ).powersetCard k).map Multiset.sum
  parameter : ∀ {w τ P}, Arith ⊤ w τ → Belongs σ 𝒮 w τ P → P.angles = Θ τ

variable {𝒮} [Inputs.EllipticCurves] [Fintype ι] (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮) {σ : ι → PadicAlgCl ℓ →+* ℂ}
  {E : Subfield (PadicAlgCl ℓ)} (covers : Covers E σ) {bad : Finset ℕ} {Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (hΨ : Arch.IsGaussian bad Ψ)
  (values : HasTracesIn E Ψ)

include sys covers hΨ values

theorem exists_serves (s₀ : Finset (Entry Ω ℓ)) : ∃ R : ι → _, (∀ j, IsRelation (R j)) ∧
    (∀ j {w w' τ τ' Θ Θ'}, R j w τ Θ → R j w' τ' Θ' → R j (w + w') (τ * τ') (sums Θ Θ')) ∧ ∀ x ∈ s₀, Serves 𝒮 σ E R x := by
  classical
  obtain ⟨σ₀⟩ : Nonempty (PadicAlgCl ℓ →+* ℂ) := nonempty_complexEmbedding ..
  obtain ⟨s, mΨ, sub⟩ : ∃ s : Finset (Entry Ω ℓ), ⟨⟨_, hΨ.toIsArithmetic⟩, hΨ.one.trans Nat.cast_one.symm⟩ ∈ s ∧ s₀ ⊆ s :=
    ⟨insert _ s₀, Finset.mem_insert_self .., Finset.subset_insert ..⟩
  obtain ⟨bad', all⟩ : ∃ bad, ∀ x : s, IsArithmetic bad x.1.H x.1.w x.1.τ :=
    (eventually_all.2 fun x : s => (eventually_ge_atTop x.1.arith.choose).mono fun _ => x.1.arith.choose_spec.mono).exists
  obtain ⟨Λ, G, _, _, V, X, L, windows, towers⟩ := exists_towers (all ⟨_, mΨ⟩).ell_mem all (insert σ₀ (Finset.univ.image σ))
  obtain ⟨K₀, _, _, T₀, carries₀, sites₀, places₀, emb₀, -⟩ := towers σ₀ (Finset.mem_insert_self ..)
  choose K _ _ T carries sites places emb le M ex using fun j => towers (σ j) (by simp)
  replace ex j (x : s) : ∃ U : K j → Matrix (Fin x.1.r) (Fin x.1.r) ℂ, (T j).Realises (σ j) x.1.H x.1.w x.1.τ U := by
    obtain ⟨n, U, u⟩ := ex j x
    obtain rfl : n = x.1.r := Nat.cast_injective (u.rank_eq.symm.trans x.1.rank)
    exact ⟨U, u⟩
  choose U u using ex
  let C j : Charted T₀ (σ j) (Arch.gaussian Ω) Ψ := ⟨K j, T j, (NoPoles.nonempty_samePlaces sites₀ (sites j)).some, (places j).trans places₀.symm,
    (emb j).trans emb₀.symm, carries j, (sys _).logConductor (M j).some, _, isLine ((all ⟨_, mΨ⟩).mono (le j)) (u j ⟨_, mΨ⟩)⟩
  have detect (x : s) (small : x.1.H ≤ Arch.gaussian Ω) (irr : IsIrreducibleTrace x.1.H x.1.τ) (val : HasTracesIn E x.1.τ) :=
    eventually_imp_distrib_right.2 <| divides_of_exponents (places₀ ▸ windows) carries₀ covers C (fun _ => values) (fun _ => small)
      (fun _ m => not_isConj (small m)) x.1.arith irr val (U := (U · x)) (u · x)
  have here j := (C j).same.measurePreserving.quasiMeasurePreserving.ae <|
    ((sys _).ae_exists_chart (carries j) (M j).some hΨ (u j ⟨_, mΨ⟩)).and <| eventually_all.2 fun x : s => eventually_imp_distrib_left.2
      fun irr : IsIrreducibleTrace x.1.H x.1.τ => ae_hasExponents (C j).conductor (C j).line (fun _ _ => rfl) (all x) irr (u j x)
  obtain ⟨v, real, here, detect⟩ := (((frequently_ae_iff.2 carries₀.volume_ne_zero).mp carries₀.ae_isRealPlace).and_eventually <|
    (eventually_all.2 fun j => (ae_archMass_pos (C j).same (C j).places_eq (carries j)).and (here j)).and <|
    eventually_all.2 fun x => eventually_imp_distrib_left.2 fun a => eventually_imp_distrib_left.2 fun b =>
      eventually_imp_distrib_left.2 (detect x a b)).exists
  choose isReal h chart parameter using fun j => (here j).2.1 ((here j).1 real)
  choose a exps using fun j x irr => (here j).2.2 x irr (isReal j) (h j) (chart j)
  have one j z := (((chart j).mem_range _).1 ⟨z, rfl⟩).2
  have rel j := isRelation_hasAngles (σ := σ j) (le j (all ⟨_, mΨ⟩).ell_mem) (one j)
  have has j x irr := hasAngles_of_exponents (u j x) (exps j x irr)
  refine ⟨_, rel, fun _ => hasAngles_mul, fun x m => ⟨⟨fun irr j => ?_, fun top j Θ k b => ?_, fun small irr val bound => ?_⟩,
    fun j Θ k b => hasAngles_exteriorOn b x.arith (u j ⟨x, sub m⟩) (one j) k, fun top j Θ P belongs ⟨f, reads, eq⟩ => ?_⟩⟩
  · exact ⟨fun i => ⟨_, Nat.lt_succ_of_le ((exps j ⟨x, sub m⟩ irr).le i)⟩, has j ⟨x, sub m⟩ irr⟩
  · exact b.exterior (top ▸ x.arith.isTrace) (U := U j ⟨x, sub m⟩) (top ▸ u j ⟨x, sub m⟩) k
  · refine detect ⟨x, sub m⟩ small irr val ⟨real, fun j => ⟨h j, _, chart j, exps j ⟨x, sub m⟩ irr, fun i => ?_⟩⟩
    obtain ⟨Θ, b, l⟩ := bound j
    rw [(rel j).unique b (has j ⟨x, sub m⟩ irr)] at l
    have := abs_le.1 (le_sub_iff_add_le.2 (l _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))))
    dsimp only at this ⊢
    omega
  have whole : (T j).Realises (σ j) ⊤ x.w x.τ (U j ⟨x, sub m⟩) := top ▸ u j ⟨x, sub m⟩
  obtain rfl := reads.unique (reads_trace whole)
  rw [angleTrace_eq] at eq
  have := Member.parameterTrace_injective <| funext fun z =>
    ((parameter j (whole.hasCharacter (bad := bad') (top ▸ all ⟨x, sub m⟩)) belongs).1 z).symm.trans (eq z)
  simpa [Arch.complexOf, Parameter.angles, Multiset.map_bind] using congrArg (Multiset.map Prod.fst) this

theorem exists_isTensorial : ∃ Θ : ι → _, (∀ j, IsTensorial 𝒮 (σ j) (Θ j)) ∧ ∀ T ≤ Arch.gaussian Ω, Detects E T Θ := by
  classical
  choose R rel product served using exists_serves sys covers hΨ values
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Entry Ω ℓ)))
  have often (x : Entry Ω ℓ) : ∀ᶠ s in 𝒰, Serves 𝒮 σ E (R s) x :=
    le ((eventually_ge_atTop {x}).mono fun s m => served s x (m (Finset.mem_singleton_self x)))
  have listed {H w τ} (a : Arith H w τ) := often ⟨a, a.exists_rank.choose_spec⟩
  have limit j := IsRelation.eventually (rel · j) 𝒰
  choose Θ angles has using fun j => (limit j).exists_isAngles
    (fun a irr rank => Ultrafilter.eventually_exists_iff.1 ((often ⟨a, rank⟩).mono fun _ h => h.total irr j))
    fun k a has => has.mp ((listed a).mono fun _ h => h.exterior rfl j _ k)
  refine ⟨Θ, fun j => ⟨angles j, fun a b => ?_, fun k a => ?_, fun a belongs => ?_⟩, fun T small w τ a irr val bound => ?_⟩
  · exact (limit j).unique (has j (a.mul b)) (((has j a).and (has j b)).mono fun s k => product s j k.1 k.2)
  · exact (limit j).unique (has j (arith_exteriorOn a k)) ((has j a).mp ((listed a).mono fun _ h => h.wedge j _ k))
  · obtain ⟨s, h, k⟩ := ((listed a).and (has j a)).exists
    exact h.parameter rfl j _ _ belongs k
  obtain ⟨s, h, k⟩ := ((listed a).and (eventually_all.2 fun j => has j a)).exists
  exact h.divides small irr val fun j => ⟨_, k j, bound j⟩

end FontaineMazurTheory.Weights
