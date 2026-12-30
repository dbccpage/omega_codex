import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.RealisedAngles
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ArithmeticTraceDivisibility
import Gln.Reciprocity.FontaineMazur.Local.Towers.ListTower
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.ArchimedeanAction

noncomputable section

open MeasureTheory Filter Topology NumberField FontaineMazurTheory.Character FontaineMazurTheory.Local.Infinity FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Local.Hodge

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]

theorem kernel_eq {H : Type} [Group H] [SheetGroup H] [Subsingleton H] {Λ : DepthSpace} {G : Ground Λ} {P P' : PrimeDepths Λ} (e : P = P')
    {law : Cover.FrobeniusLaw H} {V : Cover.Places P law} {V' : Cover.Places P' law} {Q Q' κ κ' f} (h : Kernel.IsKernel G V Q κ)
    (h' : Kernel.IsKernel G V' Q' κ') (off : Kernel.Off f) : κ f = κ' f := by
  subst e
  refine h.comap h' (.id H) continuous_id Function.surjective_id ?_ off
  filter_upwards [NewPlaces.eventually_above_univ V, NewPlaces.eventually_above_univ V'] with p a b
  exact Subsingleton.set_cases (by simp [Cover.Places.above]) fun _ => b.trans a.symm

theorem ae_archMass_pos {K K' : Type} [Group K] [TowerGroup K] [Group K'] [TowerGroup K'] {Λ : DepthSpace} {G : Ground Λ}
    {T : Tower K Ω G} {T' : Tower K' Ω G} (same : NoPoles.SamePlaces T.toSites T'.toSites) (places : T'.places = T.places)
    (c' : T'.CarriesInfinity) : ∀ᵐ v, T.IsRealPlace v → 0 < T'.archMass (same.equiv v) := by
  let N : Level Ω := default
  have : Subsingleton Gal(N.Fixed/ℚ) := subsingleton_of_forall_eq 1 (N.res_surjective.forall.2 fun _ => N.res_eq_one.2 trivial)
  obtain ⟨V, Q, cover⟩ := T.galoisCover N
  obtain ⟨V', Q', cover'⟩ := T'.galoisCover N
  let t (u : ℝ) := max (1 - |u - 2|) 0
  have cont : Continuous t := by fun_prop
  have off : Kernel.Off fun x : Pt Gal(N.Fixed/ℚ) => t x.u := LieCover.off_mk (fun _ => le_max_right ..) (cont.comp Pt.continuous_u)
    (LieCover.hasCompactSupport_comp (f := t) (isProperMap_fst_of_compactSpace.comp (Pt.isometryProd (K := Gal(N.Fixed/ℚ))).toHomeomorph.isProperMap) <|
      .intro (isCompact_closedBall 2 1) fun u m => max_eq_right (sub_nonpos.2 (not_le.1 m).le))
    (((Pt.continuous_u.tendsto 1).eventually_le_const (u := 1) zero_lt_one).mono fun x k => by grind)
  have o : IsOff fun x : Pt K => t x.u := LieCover.isOff ⟨_, _, _, cover.continuous, cover.surjective, V, Q, cover.hasCurve⟩ off
  have o' : IsOff fun x : Pt K' => t x.u := LieCover.isOff ⟨_, _, _, cover'.continuous, cover'.surjective, V', Q', cover'.hasCurve⟩ off
  have eq := (kernel_eq (by rw [← T.places_primes, ← places, T'.places_primes]) cover.isKernel cover'.isKernel off).trans (same.chart_eq _)
  filter_upwards [(T.chart.eq_iff (T.integrable_kernel o) (same.measurePreserving.integrable_comp_of_integrable (T'.integrable_kernel o'))).1 eq,
    same.measurePreserving.quasiMeasurePreserving.ae c'.ae_archMass_pos] with v e pos real
  obtain ⟨φ, mem, two, -⟩ := real.exists_u_eq 2
  have : 0 < ∫ φ, t φ.u ∂T.kernel v := (integral_pos_iff_support_of_nonneg o.nonneg
    (Riesz.IsRadon.integrable ⟨(T.isLocalKernel v).1, (T.isLocalKernel v).2⟩ o)).2 <|
    (Measure.mem_support_iff_forall _).1 (mem.resolve_left fun one => by simp [one] at two) _
      (o.continuous.isOpen_support.mem_nhds (by simp [t, two]))
  obtain ⟨ψ, ne, m⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero (this.trans_eq e).ne').and_eventually Measure.support_mem_ae).exists
  exact pos ((same.prime_eq v).trans (by_contra fun n => real.pos.ne' (if_neg n))) ψ (.inr m) fun z => ne (by simp [t, z])

theorem not_isConj {c : Gal(Ω/ℚ)} (m : c ∈ Arch.gaussian Ω) (e : Ω →+* ℂ) : ¬ComplexEmbedding.IsConj e c := fun h => by
  obtain ⟨x, real⟩ := Complex.conj_eq_iff_real.1 ((h.eq (Arch.root Ω)).symm.trans (congrArg e (Arch.mem_gaussian.1 m)))
  have := congrArg e (Arch.root_sq Ω)
  rw [map_pow, real, map_neg, map_one] at this
  linarith [sq_nonneg x, show x ^ 2 = -1 from mod_cast this]

variable (Ω ℓ) in
structure Entry where
  {H : Subgroup Gal(Ω/ℚ)}
  {w r : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  arith : Arith H w τ
  rank : τ 1 = r

theorem Arith.exists_rank {H w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (a : Arith H w τ) : ∃ r : ℕ, τ 1 = r :=
  have := a.finiteIndex
  a.isTrace.exists_rank.imp fun _ => And.left

structure Entry.IsServed {ι : Type} (x : Entry Ω ℓ) (E : Subfield (PadicAlgCl ℓ))
    (R : ι → ℕ → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ → Prop) : Prop where
  total : IsIrreducibleTrace x.H x.τ → ∀ j, ∃ a : Fin x.r → Fin (x.w + 1), R j x.w x.τ (anglesOf x.w (a ·))
  exterior : x.H = ⊤ → ∀ j Θ k, R j x.w x.τ Θ → R j (k * x.w) (exterior k x.τ) ((Θ.powersetCard k).map Multiset.sum)
  divides : x.H ≤ Arch.gaussian Ω → IsIrreducibleTrace x.H x.τ → HasTracesIn E x.τ →
    (∀ j, ∃ Θ, R j x.w x.τ Θ ∧ ∀ k ∈ Θ, |k| + 2 ≤ x.w) → Divides 1 x.H x.τ

variable {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮)
  (conductor : ∀ (σ : PadicAlgCl ℓ →+* ℂ) {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G),
    T.CarriesInfinity → T.Members σ → T.LogConductor)
  {σ₀ : PadicAlgCl ℓ →+* ℂ} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {P : Parameter 𝔔} (ar : Arith ⊤ w τ) (belongs : Belongs σ₀ 𝒮 w τ P)

include sys conductor ar belongs

theorem exists_relations {Θ₀ : Multiset ℤ} (eq : Arch.complexOf P.real = Θ₀.map (·, 0)) {ι : Type} [Fintype ι] {σ : ι → _} {E}
    (covers : Covers E σ) {bad} {Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (hΨ : Arch.IsGaussian bad Ψ) (values : HasTracesIn E Ψ) (s₀ : Finset (Entry Ω ℓ)) :
    ∃ R : ι → _, (∀ j, IsRelation (R j)) ∧ (∀ j, σ j = σ₀ → R j w τ Θ₀) ∧ ∀ x ∈ s₀, x.IsServed E R := by
  classical
  obtain ⟨r, rank⟩ := ar.exists_rank
  obtain ⟨s, mτ, mΨ, sub⟩ : ∃ s : Finset (Entry Ω ℓ), ⟨ar, rank⟩ ∈ s ∧ ⟨⟨_, hΨ.toIsArithmetic⟩, hΨ.one.trans Nat.cast_one.symm⟩ ∈ s ∧ s₀ ⊆ s :=
    ⟨insert _ (insert _ s₀), Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      (Finset.subset_insert ..).trans (Finset.subset_insert ..)⟩
  obtain ⟨bad', all⟩ : ∃ bad, ∀ x : s, IsArithmetic bad x.1.H x.1.w x.1.τ :=
    (eventually_all.2 fun x : s => (eventually_ge_atTop x.1.arith.choose).mono fun _ => x.1.arith.choose_spec.mono).exists
  obtain ⟨Λ, G, _, _, V, X, L, windows, towers⟩ := exists_towers (all ⟨_, mτ⟩).ell_mem all (insert σ₀ (Finset.univ.image σ))
  obtain ⟨K₀, _, _, T₀, carries₀, sites₀, places₀, emb₀, -⟩ := towers σ₀ (Finset.mem_insert_self ..)
  choose K _ _ T carries sites places emb le M ex using fun j => towers (σ j) (by simp)
  replace ex j (x : s) : ∃ U : K j → Matrix (Fin x.1.r) (Fin x.1.r) ℂ, (T j).Realises (σ j) x.1.H x.1.w x.1.τ U := by
    obtain ⟨n, U, u⟩ := ex j x
    obtain rfl : n = x.1.r := Nat.cast_injective (u.rank_eq.symm.trans x.1.rank)
    exact ⟨U, u⟩
  choose U u using ex
  let C j : Charted T₀ (σ j) (Arch.gaussian Ω) Ψ := ⟨K j, T j, (NoPoles.nonempty_samePlaces sites₀ (sites j)).some, (places j).trans places₀.symm,
    (emb j).trans emb₀.symm, carries j, conductor _ _ (carries j) (M j).some, _, isLine ((all ⟨_, mΨ⟩).mono (le j)) (u j ⟨_, mΨ⟩)⟩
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
  have rel j := isRelation_hasAngles (σ := σ j) (le j (all ⟨_, mτ⟩).ell_mem) fun z => (((chart j).mem_range _).1 ⟨z, rfl⟩).2
  have has j x irr := hasAngles_of_exponents (u j x) (exps j x irr)
  refine ⟨_, rel, fun j e => ⟨_, reads_trace (u j ⟨_, mτ⟩), ?_⟩, fun x m => ⟨fun irr j => ?_, fun top j Θ k b => ?_, fun small irr val bound => ?_⟩⟩
  · rw [angleTrace_eq, ← eq]
    exact (parameter j ((u j ⟨_, mτ⟩).hasCharacter (all ⟨_, mτ⟩)) (e ▸ belongs)).1
  · exact ⟨fun i => ⟨_, Nat.lt_succ_of_le ((exps j ⟨x, sub m⟩ irr).le i)⟩, has j ⟨x, sub m⟩ irr⟩
  · exact b.exterior (top ▸ x.arith.isTrace) (U := U j ⟨x, sub m⟩) (top ▸ u j ⟨x, sub m⟩) k
  refine detect ⟨x, sub m⟩ small irr val ⟨real, fun j => ⟨h j, _, chart j, exps j ⟨x, sub m⟩ irr, fun i => ?_⟩⟩
  obtain ⟨Θ, b, l⟩ := bound j
  rw [(rel j).unique b (has j ⟨x, sub m⟩ irr)] at l
  have := abs_le.1 (le_sub_iff_add_le.2 (l _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))))
  dsimp only at this ⊢
  omega

theorem isPolygon_of_belongs [Inputs.EllipticCurves] {e : Multiset ℕ}
    (eq : Arch.complexOf P.real = (e.map fun a : ℕ => (2 * a - w : ℤ)).map (·, 0)) : IsPolygon τ e := by
  classical
  obtain ⟨bad, Ψ, hΨ⟩ := Arch.exists_isGaussian (Ω := Ω) (ℓ := ℓ)
  refine isPolygon_of_angles (σ₀ := σ₀) ar ⟨_, hΨ.toIsArithmetic⟩ fun E ι _ σ values covers => ?_
  choose R rel base served using exists_relations sys conductor ar belongs eq covers hΨ values
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Entry Ω ℓ)))
  have often (x : Entry Ω ℓ) : ∀ᶠ s in 𝒰, x.IsServed E (R s) :=
    le ((eventually_ge_atTop {x}).mono fun s m => served s x (m (Finset.mem_singleton_self x)))
  have limit j := IsRelation.eventually (rel · j) 𝒰
  choose Θ angles has using fun j => (limit j).exists_isAngles
    (fun a irr rank => Ultrafilter.eventually_exists_iff.1 ((often ⟨a, rank⟩).mono fun _ h => h.total irr j))
    fun k a has => has.mp ((often ⟨a, a.exists_rank.choose_spec⟩).mono fun _ h => h.exterior rfl j _ k)
  refine ⟨Θ, angles, fun j k => (limit j).unique (has j ar) (.of_forall (base · j k)), _, (Arch.isOpen_gaussian Ω).mem_nhds (one_mem _),
    fun T small w τ a irr val bound => ?_⟩
  obtain ⟨s, h, k⟩ := ((often ⟨a, a.exists_rank.choose_spec⟩).and (eventually_all.2 fun j => has j a)).exists
  exact h.divides small irr val fun j => ⟨_, k j, bound j⟩

end FontaineMazurTheory.Local.Hodge
