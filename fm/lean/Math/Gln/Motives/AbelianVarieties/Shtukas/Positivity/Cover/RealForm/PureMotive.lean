import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Statement
import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallIntegerTraces
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Comparison.MostPrimesBound
import Gln.Motives.AbelianVarieties.Weights.NumberField.FrobeniusReciprocity
import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Positive.Realise
open Filter Topology Polynomial Weights.Rep Weights.Field
open Weights.Statement (χ IsFrobenius IsInertia SmallRoots overClosure IsGaloisRep)

abbrev Qbar₂ := PadicAlgCl 2

def emb : Qbar₂ →+* ℂ := (Weights.Examples.exists_j 2).some

theorem χ_frobenius {p : ℕ} {σ : GalQ} (hp : p.Prime) (ne : p ≠ 2) (h : IsFrobenius p σ) : χ 2 σ = p := by
  obtain ⟨v, rfl⟩ := exists_below ℚ hp
  rw [← placeNorm_rat_eq_below]
  exact χ_frobeniusAt ne ((isFrobeniusAt_rat v σ).2 h)

theorem continuous_χ : Continuous (χ 2 : GalQ → _) :=
  continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[2])).comp (cyclotomicCharacter.continuous 2 ℚ (AlgebraicClosure ℚ)))

theorem roots_eq_iff {k L V : Type} [Field k] [Field L] [IsAlgClosed L] [CharZero L] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ι : k →+* L) (f : Module.End k V) (s : Multiset L) :
    (f.charpoly.map ι).roots = s ↔ ∀ j : ℕ, ι (LinearMap.trace k V (f ^ j)) = (s.map (· ^ j)).sum := by
  let b := Module.finBasis k V
  have e (j : ℕ) : ι (LinearMap.trace k V (f ^ j)) = ((f.charpoly.map ι).roots.map (· ^ j)).sum := by
    have := trace_eq_sum (((f.toMatrix b b).map ι).toLin' ^ j)
    rwa [eigs_pow, eigs, Matrix.charpoly_toLin', Matrix.charpoly_map, LinearMap.charpoly_toMatrix, ← Matrix.toLin'_pow,
      Matrix.trace_toLin'_eq, ← Matrix.map_pow, ← AddMonoidHom.map_trace, LinearMap.toMatrix_pow,
      ← LinearMap.trace_eq_matrix_trace] at this
  simp only [e]
  exact ⟨fun h _ => by rw [h], multiset_eq_of_sum_pow⟩

theorem aroots_eq {k : Type} [Field k] (j : k →+* ℂ) (P : ℤ[X]) : ((P.map (Int.castRingHom k)).map j).roots = P.aroots ℂ := by
  rw [Polynomial.map_map, aroots_def, Subsingleton.elim (j.comp _) (algebraMap ℤ ℂ)]

structure IsPoly {W : Type} [AddCommGroup W] [Module ℚ_[2] W] [FiniteDimensional ℚ_[2] W] (f : Module.End ℚ_[2] W) (p : ℕ)
    (P : ℤ[X]) : Prop where
  eq : f.charpoly = P.map (Int.castRingHom _)
  norm : ∀ z ∈ P.aroots ℂ, ‖z‖ = p

theorem exists_isPoly {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℚ_[2] W] [FiniteDimensional ℚ_[2] W]
    {ρ : Representation ℚ_[2] Γ W} (c : Γ →* ℚ_[2]) (dual : ∀ g, ρ.character g = c g ^ 2 * ρ.character g⁻¹) {g : Γ} {p : ℕ}
    (hg : c g = p) (h : SmallRoots (ρ g) p) : ∃ P, IsPoly (ρ g) p P := by
  obtain ⟨P, eq, le⟩ := h
  have roots : P.aroots ℂ = (eigs (overClosure ρ g)).map emb := by
    rw [← aroots_eq (emb.comp (algebraMap ℚ_[2] _)), ← eq, ← Polynomial.map_map, ← charpoly_overClosure]
    exact (IsAlgClosed.splits _).roots_map _
  have sym : eigs (overClosure ρ g) = (eigs (overClosure ρ g⁻¹)).map ((p : Qbar₂) ^ 2 * ·) := eigs_eq fun j => by
    simp only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
    rw [← character_pow, character_overClosure, character_overClosure, dual, inv_pow]
    simp [hg, ← pow_mul, mul_comm]
  refine ⟨P, eq, fun z hz => le_antisymm (le z (mem_aroots.1 hz).2) ?_⟩
  rw [roots, sym, eigs_inv, Multiset.map_map, Multiset.map_map] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  have a := le (emb y) (mem_aroots.1 (roots ▸ Multiset.mem_map_of_mem _ hy)).2
  have b : 0 < ‖emb y‖ := by simpa using ne_zero_of_mem_eigs hy
  simp only [Function.comp, map_mul, map_pow, map_natCast, map_inv₀, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  rw [le_mul_inv_iff₀ b, sq]
  gcongr

section
variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W] [FiniteDimensional ℚ_[2] W] {R : Representation ℚ_[2] GalQ W}

theorem charpoly_frobenius {p : ℕ} (hp : p.Prime) (unram : ∀ σ, IsInertia p σ → R σ = 1) {σ τ : GalQ} (f : IsFrobenius p σ)
    (f' : IsFrobenius p τ) : (R τ).charpoly = (R σ).charpoly := by
  obtain ⟨v, rfl, a⟩ := (AlgebraicPrime.isFrobenius_iff hp).1 f
  obtain ⟨w, e, b⟩ := (AlgebraicPrime.isFrobenius_iff hp).1 f'
  obtain ⟨g, rfl⟩ := AlgebraicPrime.exists_smul_eq e.symm
  rw [← mul_inv_cancel_left (g * σ * g⁻¹) τ, map_mul, unram _ ((a.conj g).isInertia b).isInertia, mul_one, map_mul, map_mul]
  exact LinearEquiv.charpoly_conj (LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom g)) (R σ)

theorem exists_poly (gal : IsGaloisRep R) (small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ →
      Weights.Statement.SmallTrace (R σ) (C * (p : ℝ) ^ (1 : ℝ))) (dual : ∀ σ, R.character σ = χ₁ 2 σ ^ 2 * R.character σ⁻¹)
    {p : ℕ} (good : Weights.Statement.Good 5 R p) : ∃ P : ℤ[X], (∀ z ∈ P.aroots ℂ, ‖z‖ = √p ^ 2) ∧
    ∀ σ, IsFrobenius p σ → (R σ).charpoly = P.map (Int.castRingHom _) := by
  obtain ⟨C, h⟩ := small
  obtain ⟨σ, f⟩ := exists_isFrobenius good.1
  have d := densityOne_of_eventually tendsto_primeVal ((tendsto_primeVal.eventually h).mono fun q h => h q.2)
  have := AbelianMotives.ModelBaseHypothesis.mostPrimesBoundEveryPrime_holds 2 5 W R 1 gal ⟨zero_le_one, C, d⟩ p σ good f
  rw [Real.rpow_one] at this
  obtain ⟨P, k⟩ := exists_isPoly (ρ := R) (g := σ) (p := p) (χ₁ 2) dual (by rw [coe_χ₁, χ_frobenius good.1 good.2.2.1 f]) this
  rw [Real.sq_sqrt p.cast_nonneg]
  exact ⟨P, k.norm, fun τ f' => (charpoly_frobenius good.1 good.2.2.2 f f').trans k.eq⟩

open GaussianFoundations.SlidingFunctions (SmallTraces InInertiaAt) in
theorem exists_found {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) (ρ : Representation ℚ_[2] H W)
    (cont : Weights.Statement.IsContinuous ρ)
    (unram : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : H, IsInertia q τ.1 → ρ τ = 1) {C θ : ℝ}
    (small : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : H, IsFrobenius q τ.1 → Weights.Statement.SmallTrace (ρ τ) (C * (q : ℝ) ^ θ)) :
    ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaussianFoundations.SlidingFunctions.System k 2), k.fixingSubgroup = H ∧
      S.r = Module.finrank ℚ_[2] W ∧ ∀ (σ : k.fixingSubgroup) (h : σ.1 ∈ H),
        (S.ρ σ).trace = LinearMap.trace _ _ (ρ ⟨σ, h⟩) ∧ (ρ ⟨σ, h⟩ = 1 → S.ρ σ = 1) := by
  obtain ⟨k, _, rfl⟩ := GaussianFoundations.SlidingFunctions.Systems.exists_field o
  have b := Module.finBasis ℚ_[2] W
  generalize Module.finrank ℚ_[2] W = d at b
  obtain ⟨A, hA⟩ : ∃ A : k.fixingSubgroup →ₜ* Matrix (Fin d) (Fin d) ℚ_[2], ∀ τ, A τ = LinearMap.toMatrix b b (ρ τ) :=
    ⟨⟨⟨⟨fun τ => LinearMap.toMatrix b b (ρ τ), by simp⟩, by simp [LinearMap.toMatrix_mul]⟩,
      continuous_matrix fun i j => (cont (b j) (b.coord i)).congr fun τ => (LinearMap.toMatrix_apply b b (ρ τ) i j).symm⟩,
      fun _ => rfl⟩
  have one (τ) (h : ρ τ = 1) : A τ = 1 := by rw [hA, h, LinearMap.toMatrix_one]
  have tr (τ) : (A τ).trace = LinearMap.trace ℚ_[2] W (ρ τ) := by rw [hA, LinearMap.trace_eq_matrix_trace _ b]
  have sm : SmallTraces A θ := by
    refine ⟨C, GaussianFoundations.SlidingFunctions.Systems.Densities.densityOne_iff.2 ((GaussianFoundations.SlidingFunctions.Systems.usual_of_eventually small).mono ?_)⟩
    rintro _ h 𝔮 rfl τ g
    rw [tr]
    exact h τ (GaussianFoundations.SlidingFunctions.Systems.isFrobenius_normOf g)
  have un : ∀ᶠ 𝔮 in cofinite, ∀ τ, InInertiaAt 𝔮 τ → A τ = 1 := by
    refine ((tendsto_below (K := k)).eventually unram).mono ?_
    rintro 𝔮 h τ ⟨𝔓, i, o, g⟩
    exact one τ (h (below_prime 𝔮) τ ⟨𝔓, i, by simpa using o.1.le (below_mem 𝔮), g⟩)
  obtain ⟨S, r, e⟩ := GaussianFoundations.Fourth.basics.semisimplify k 2 d A un ⟨θ, sm⟩
  exact ⟨k, ‹_›, S, rfl, r, fun σ _ => ⟨(e σ).1.trans (tr σ), fun h => (e σ).2.2 (one σ h)⟩⟩

theorem exists_nondeg (gal : IsGaloisRep R) {C θ : ℝ}
    (small : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ, IsFrobenius q τ → Weights.Statement.SmallTrace (R τ) (C * (q : ℝ) ^ θ)) :
    ∃ (d : ℕ) (ρ : GalQ →* Matrix (Fin d) (Fin d) ℚ_[2]), d = Module.finrank ℚ_[2] W ∧ Continuous ρ ∧
      (∀ x ∈ Submodule.span ℚ_[2] (Set.range ρ), (∀ g, (ρ g * x).trace = 0) → x = 0) ∧
      (∀ σ, (ρ σ).trace = R.character σ) ∧ ∀ σ, R σ = 1 → ρ σ = 1 := by
  obtain ⟨k, _, S, top, r, e⟩ := exists_found (H := ⊤) (C := C) (θ := θ) isOpen_univ (R.comp (⊤ : Subgroup GalQ).subtype)
    (fun v l => (gal.continuous v l).comp continuous_subtype_val) (gal.unramified.mono fun q h hq τ => h hq τ.1)
    (small.mono fun q h hq τ => h hq τ.1)
  have mem (σ : GalQ) : σ ∈ k.fixingSubgroup := top.ge trivial
  refine ⟨S.r, S.ρ.toMonoidHom.comp ((MonoidHom.id GalQ).codRestrict _ mem), r,
    (map_continuous S.ρ).comp (continuous_id.subtype_mk mem), fun x hx h => ?_,
    fun σ => (e ⟨σ, mem σ⟩ trivial).1, fun σ => (e ⟨σ, mem σ⟩ trivial).2⟩
  obtain ⟨a, rfl⟩ : x ∈ (GaussianFoundations.SlidingFunctions.Systems.alg S.ρ.toMonoidHom).toLinearMap.range := by
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨g, rfl⟩
    exact ⟨.single ⟨g, mem g⟩ 1, (GaussianFoundations.SlidingFunctions.Systems.alg_single ..).trans (one_smul ..)⟩
  exact (GaussianFoundations.SlidingFunctions.Systems.isSemisimple_iff (ρ := S.ρ.toMonoidHom)).1 S.semisimple a
    (GaussianFoundations.SlidingFunctions.Systems.entry_eq _ (fun _ _ => rfl) fun g => h g.1)

end

def index : Index := ⟨ℕ, hyperfilter ℕ, fun k => k + 1, fun k => by simp,
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left Nat.hyperfilter_le_atTop⟩

variable (m : Motive) {σ τ : GalQ} {p : ℕ}

open Classical in
def char (σ : GalQ) : ℚ_[2] := if σ ∈ m.V.G then m.tr (m.V.ρ σ) else 0

theorem char_mem (h : σ ∈ m.V.G) : char m σ = m.tr (m.V.ρ σ) := by simp [char, h]
theorem char_notMem (h : σ ∉ m.V.G) : char m σ = 0 := by simp [char, h]

theorem char_conj (h : τ ∈ m.V.G) (σ) : char m (τ * σ * τ⁻¹) = char m σ := by
  have e : τ * σ * τ⁻¹ ∈ m.V.G ↔ σ ∈ m.V.G := by rw [mul_mem_cancel_right (inv_mem h), mul_mem_cancel_left h]
  by_cases s : σ ∈ m.V.G
  · rw [char_mem m s, char_mem m (e.2 s), m.V.map_conj h s, m.V.tr_conj (m.small index).toIsTrace h]
  · rw [char_notMem m s, char_notMem m (mt e.1 s)]

abbrev Space := Fin m.character.choose → ℚ_[2]

def act : m.O →ₐ[ℤ_[2]] Module.End ℚ_[2] (Space m) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars ℤ_[2]).comp m.character.choose_spec.choose

theorem trace_act (x) : LinearMap.trace _ _ (act m x) = m.tr x :=
  (Matrix.trace_toLin'_eq _).trans (m.character.choose_spec.choose_spec x)

theorem act_eq_zero {x} (h : act m x = 0) : x = 0 := (m.small index).nondeg x fun y =>
  PadicInt.coe_eq_zero.1 (by simp [← trace_act, h])

attribute [irreducible] act

def rep : Representation ℚ_[2] m.V.G (Space m) where
  toFun g := act m (m.V.ρ g)
  map_one' := by simp [m.V.map_one]
  map_mul' g h := by simp [m.V.map_mul _ g.2 _ h.2]

theorem trace_rep (g) : LinearMap.trace _ _ (rep m g) = char m g := (trace_act ..).trans (char_mem m g.2).symm

theorem continuous_form (l : m.O →ₗ[ℤ_[2]] ℚ_[2]) : Continuous fun g : m.V.G => l (m.V.ρ g) := by
  have := (m.small index).free
  have := (m.small index).finite
  obtain ⟨C, le⟩ : ∃ C, ∀ x, ‖l x‖ ≤ C := by
    let b := Module.finBasis ℤ_[2] m.O
    refine ⟨∑ i, ‖l (b i)‖, fun x => ?_⟩
    rw [← b.sum_repr x, map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, Algebra.smul_def, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (b.repr x i).2
  refine Metric.continuous_iff'.2 fun g ε pos => ?_
  obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := 2))).mul_const
    C).eventually (gt_mem_nhds (by simpa using pos : 0 * C < ε))).exists
  filter_upwards [((m.V.isOpen_ker n).preimage (by fun_prop : Continuous fun h : m.V.G => g.1⁻¹ * h.1)).mem_nhds
    (x := g) (by simp)] with h k
  obtain ⟨y, e⟩ := (mem_mults ..).1 ((m.V.inv_mul_mem_ker g.2).1 k).2
  rw [dist_eq_norm, ← map_sub, ← e, map_smul, Algebra.smul_def, map_pow, map_natCast, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (le y) (by positivity)).trans_lt lt

abbrev Cosets := GalQ ⧸ m.V.G.subtype.range

instance : Fintype (Cosets m) :=
  have := Subgroup.quotient_finite_of_isOpen m.V.G.subtype.range (by simpa using m.V.isOpen_G)
  .ofFinite _

def ind : Representation ℚ_[2] GalQ (Cosets m → Space m) := Weights.Field.induce m.V.G.subtype_injective (rep m)

theorem trace_byZero (σ) : LinearMap.trace _ _ (byZero m.V.G.subtype (rep m) σ) = char m σ := by
  by_cases s : σ ∈ m.V.G
  · exact (congrArg _ (byZero_apply m.V.G.subtype_injective (rep m) ⟨σ, s⟩)).trans (trace_rep ..)
  · rw [byZero_of_notMem _ (by simpa using s), char_notMem m s, map_zero]

theorem character_ind (σ) : (ind m).character σ = ∑ c : Cosets m, char m (c.out⁻¹ * σ * c.out) :=
  (trace_induce ..).trans (by simp only [trace_byZero])

theorem exists_corner : ∃ l : Module.End ℚ_[2] (Cosets m → Space m) →ₗ[ℚ_[2]] ℚ_[2], ∀ σ, l (ind m σ) = char m σ := by
  obtain ⟨j, π, -, h⟩ := Weights.Field.exists_corner m.V.G.subtype_injective (rep m)
  exact ⟨LinearMap.trace _ _ ∘ₗ LinearMap.compRight _ π ∘ₗ LinearMap.lcomp _ _ j, fun σ =>
    (congrArg (LinearMap.trace _ _) (LinearMap.ext (h σ))).trans (trace_byZero m σ)⟩

theorem ind_inertia (hp : p.Prime) (hS : p ∉ m.V.S) (σ) (h : IsInertia p σ) : ind m σ = 1 := by
  obtain ⟨v, rfl, i⟩ := (AlgebraicPrime.isInertia_iff hp).1 h
  refine induce_eq_one _ _ fun y => ?_
  obtain ⟨a, b⟩ := m.V.unram (y • v) _ hS (i.conj y)
  exact ⟨⟨_, a⟩, rfl, (congrArg (act m) b).trans (map_one _)⟩

theorem eventually_notMem : ∀ᶠ p in atTop, p ∉ m.V.S := Nat.cofinite_eq_atTop ▸ m.V.S.eventually_cofinite_notMem

theorem continuous_rep : Weights.Statement.IsContinuous (rep m) := fun v l =>
  continuous_form m ((l ∘ₗ LinearMap.applyₗ v).restrictScalars ℤ_[2] ∘ₗ (act m).toLinearMap)

theorem rep_inertia (hp : p.Prime) (hS : p ∉ m.V.S) (σ) (h : IsInertia p σ) : ∃ s : σ ∈ m.V.G, rep m ⟨σ, s⟩ = 1 := by
  obtain ⟨v, rfl, i⟩ := (AlgebraicPrime.isInertia_iff hp).1 h
  obtain ⟨a, b⟩ := m.V.unram v _ hS i
  exact ⟨a, (congrArg (act m) b).trans (map_one _)⟩

theorem rep_unramified : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ τ : m.V.G, IsInertia q τ.1 → rep m τ = 1 :=
  (eventually_notMem m).mono fun _ n hp τ h => (rep_inertia m hp n τ h).2

theorem isGaloisRep : IsGaloisRep (ind m) :=
  ⟨isContinuous_induce _ _ m.V.isOpen_G.isOpenEmbedding_subtypeVal (continuous_rep m),
    (eventually_notMem m).mono fun _ n hp => ind_inertia m hp n⟩

theorem good (hp : p.Prime) (hS : p ∉ m.V.S) : Weights.Statement.Good 5 (ind m) p :=
  have two : p ≠ 2 := fun e => hS (e ▸ m.V.two)
  ⟨hp, hp.five_le_of_ne_two_of_ne_three two fun e => hS (e ▸ m.V.three), two, ind_inertia m hp hS⟩

theorem exists_algebraicPrime_frob (hp : p.Prime) (hS : p ∉ m.V.S) (h : IsFrobenius p σ) (s : σ ∈ m.V.G) :
    ∃ v : AlgebraicPrime, v.p = p ∧ v.frob ∈ m.V.G ∧ m.V.ρ σ = m.V.ρ v.frob := by
  obtain ⟨v, rfl, f⟩ := (AlgebraicPrime.isFrobenius_iff hp).1 h
  exact ⟨v, rfl, (m.V.isFrob_mem hS f (AlgebraicPrime.isFrob_frob hp)).1 s, m.V.isFrob_eq hS f (AlgebraicPrime.isFrob_frob hp) s⟩

theorem continuous_char : Continuous (char m) :=
  let ⟨l, e⟩ := exists_corner m
  (Galois.continuous_form (isGaloisRep m).continuous l).congr e

theorem char_dual (σ) : char m σ = χ₁ 2 σ ^ 2 * char m σ⁻¹ := by
  refine congrFun (Continuous.ext_on (s := {σ | char m σ = χ 2 σ ^ 2 * char m σ⁻¹})
    ((GaussianFoundations.SlidingFunctions.Systems.Densities.chebotarev (Q := fun p => ∀ σ, IsFrobenius p σ → char m σ = χ 2 σ ^ 2 * char m σ⁻¹)
      (GaussianFoundations.SlidingFunctions.Systems.usual_of_eventually ?_)).mono (by rintro σ ⟨_, -, e, f⟩; exact e σ f)) (continuous_char m)
    ((continuous_χ.pow 2).mul ((continuous_char m).comp continuous_inv)) fun _ h => by simpa using h) σ
  filter_upwards [eventually_notMem m] with p hS hp σ f
  by_cases s : σ ∈ m.V.G
  · obtain ⟨v, rfl, k, e⟩ := exists_algebraicPrime_frob m hp hS f s
    have := congr(m.V.ρ σ⁻¹ * $(m.frob v hp hS k))
    rw [← e, ← mul_assoc, m.V.inv_mul s, one_mul, ← Nat.cast_pow, ← nsmul_eq_mul'] at this
    rw [char_mem m s, char_mem m (inv_mem s), χ_frobenius hp (good m hp hS).2.2.1 f, ← m.tr_d (m.V.ρ σ), this, map_nsmul]
    simp
  · simp [char, s]

theorem char_small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ →
    ∃ a : ℤ, char m σ = a ∧ |(a : ℝ)| ≤ C * (p : ℝ) ^ (1 : ℝ) := by
  obtain ⟨C, h⟩ := m.traces
  refine ⟨|C|, ?_⟩
  filter_upwards [eventually_notMem m, tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with p hS le hp σ f
  by_cases s : σ ∈ m.V.G
  · obtain ⟨v, rfl, k, e⟩ := exists_algebraicPrime_frob m hp hS f s
    obtain ⟨u, a, b⟩ := h v hp le hS k
    exact ⟨u, by simp [char_mem m s, e, a], b.trans (by rw [Real.rpow_one]; gcongr; exact le_abs_self _)⟩
  · exact ⟨0, by simp [char, s], by rw [Int.cast_zero, abs_zero]; positivity⟩

theorem rep_small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ : m.V.G, IsFrobenius p σ.1 →
    Weights.Statement.SmallTrace (rep m σ) (C * (p : ℝ) ^ (1 : ℝ)) :=
  (char_small m).imp fun _ h => h.mono fun _ h hp σ f => (h hp σ f).imp fun _ k => ⟨(trace_rep m σ).trans k.1, k.2⟩

theorem poly_rep (hp : p.Prime) (hS : p ∉ m.V.S) (f : IsFrobenius p σ) (s : σ ∈ m.V.G) : ∃ P, IsPoly (rep m ⟨σ, s⟩) p P := by
  obtain ⟨C, h⟩ := rep_small m
  refine exists_isPoly ((χ₁ 2).comp m.V.G.subtype) (fun g => by simpa [Representation.character, trace_rep] using char_dual m g)
    (χ_frobenius hp (good m hp hS).2.2.1 f) ?_
  have := AbelianMotives.ModelBaseHypothesis.smallRoots_of_isOpen_of_eventually m.V.isOpen_G (rep m) (continuous_rep m) (rep_unramified m) h hp
    (good m hp hS).2.2.1 (rep_inertia m hp hS) (σ := ⟨σ, s⟩) f
  rwa [Real.rpow_one] at this

theorem ind_dual (σ) : (ind m).character σ = χ₁ 2 σ ^ 2 * (ind m).character σ⁻¹ := by
  simp only [character_ind, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [char_dual, map_mul, mul_comm (χ₁ 2 _), ← map_mul]
  simp [mul_assoc]

theorem ind_small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ →
    Weights.Statement.SmallTrace (ind m σ) (C * (p : ℝ) ^ (1 : ℝ)) := by
  obtain ⟨C, h⟩ := char_small m
  refine ⟨∑ _ : Cosets m, C, h.mono fun p h hp σ f => ?_⟩
  choose a e le using fun c : Cosets m => h hp _ (isFrobenius_conj f c.out⁻¹)
  refine ⟨∑ c, a c, (character_ind m σ).trans (by simp [← e]), ?_⟩
  rw [Int.cast_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => le c)

theorem poly_ind (hp : p.Prime) (hS : p ∉ m.V.S) : ∃ P : ℤ[X], (∀ z ∈ P.aroots ℂ, ‖z‖ = √p ^ 2) ∧
    ∀ σ, IsFrobenius p σ → (ind m σ).charpoly = P.map (Int.castRingHom _) :=
  exists_poly (isGaloisRep m) (ind_small m) (ind_dual m) (good m hp hS)

theorem char_one : char m 1 = Module.finrank ℚ_[2] (Space m) := (trace_rep m 1).symm.trans (rep m).char_one

instance : Nontrivial (Space m) := by
  have := (m.small index).nontrivial
  by_contra! h
  exact one_ne_zero (act_eq_zero m (Subsingleton.elim _ _))

theorem exists_semisimple : ∃ (d : ℕ) (ρ : GalQ →* Matrix (Fin d) (Fin d) ℚ_[2]), 0 < d ∧ Continuous ρ ∧
    (∀ x ∈ Submodule.span ℚ_[2] (Set.range ρ), (∀ g, (ρ g * x).trace = 0) → x = 0) ∧
    (∀ σ, (ρ σ).trace = (ind m).character σ) ∧ ∀ σ, ind m σ = 1 → ρ σ = 1 := by
  obtain ⟨C, h⟩ := ind_small m
  obtain ⟨d, ρ, e, k⟩ := exists_nondeg (isGaloisRep m) h
  exact ⟨d, ρ, e ▸ Module.finrank_pos, k⟩

end ShtukaTheory.Positive.Realise
