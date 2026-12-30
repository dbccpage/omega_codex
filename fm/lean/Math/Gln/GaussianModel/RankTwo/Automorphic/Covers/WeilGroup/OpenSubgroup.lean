import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusChoice
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.LieQuotients

noncomputable section
namespace Automorphic.Tower
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory MulAction MeasureTheory
open GaussianFoundations.Ideles (primeClass)
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open Maass.Legs hiding Splits
variable {F : Type} [Field F] [NumberField F] {Y : Flow} {G : Subgroup Y} (o : IsOpen (G : Set Y)) (index : G.index = Module.finrank ℚ F)
  {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {div : Place F → L.Div} {K : Cover Θ Y}
  (f : Factors Θ.primes div) {M : Cover Θ (.prod Motives.GalQ)} (true : Motives.TrueFrobenius M) (le : M.field ≤ K.field)
include o index f true le

theorem exists_elements (R : Realisation K L') (sees : Sees div K G 1) : ∃ Fr : Place F → G, (∀ 𝔭, Y.pos (Fr 𝔭) = Real.log (pnorm 𝔭)) ∧
    ∀ {H : Type} [Group H] [TopologicalSpace H] (ρ : G →ₜ* H), Galois.NoSmallSubgroups H →
      (∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∃ u : G, IsConj (ρ (Fr 𝔭)) (ρ u) ∧ u.1 ∈ K.act.periods x.2 ∧ Y.pos u = Real.log (pnorm 𝔭)) ∧
      ∀ᶠ p : Nat.Primes in cofinite, ∀ φ : H → ℂ, (∀ w s, φ (ρ (s * w * s⁻¹)) = φ (ρ w)) → ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j,
        ind (φ ∘ ρ) z = ∑ 𝔭 ∈ primesAbove F p, if degree 𝔭 ∣ j then degree 𝔭 * φ (ρ (Fr 𝔭 ^ (j / degree 𝔭))) else 0 := by
  obtain ⟨A, q, a, lieA, ker, val⟩ := sees
  have := q.isMulCommutative
  have := finiteIndex o
  obtain ⟨V, basis⟩ := (𝓝 (1 : Y)).exists_antitone_basis
  choose Z π lie small using fun k => exists_lie_hom (basis.mem k)
  choose θ conj ae using fun k => exists_frobenius R (π k) (lie k)
  obtain ⟨t, Fr, pow, pos, good⟩ := exists_choice o f val (fun k p u => IsConj (θ k p) (π k u)) conj
  refine ⟨Fr, pos, fun ρ lieH => ?_⟩
  obtain ⟨k, ta, tρ⟩ : ∃ k, Through (π k : Y →* Z k) a ∧ Through (π k : Y →* Z k) ρ := by
    obtain ⟨_, m, h⟩ := exists_through o a lieA
    obtain ⟨_, m', h'⟩ := exists_through o ρ lieH
    exact (basis.mem_iff.1 (inter_mem m m')).imp fun k s => ⟨h _ fun g e => (s (small k g e)).1, h' _ fun g e => (s (small k g e)).2⟩
  have onto : Function.Surjective (π k : Y →* Z k) := (π k).surjective'
  have sep {𝔭 𝔮} {u : Y} (w : G) (e : u ^ degree 𝔮 = w) (l : a (Fr 𝔭) = q.map (primeClass 𝔭)) (r : a w = q.map (primeClass 𝔮))
      (h : Alike G (π k : Y →* Z k) (t 𝔭) u) : 𝔭 = 𝔮 := by_contra fun ne => by
    have h := h.pow (degree 𝔭 * degree 𝔮)
    rw [pow_mul, pow, pow_mul', e] at h
    have : a (w ^ degree 𝔭) = _ := (ta.alike (fun w s => by simp [mul_comm' (a s)]) (Fr 𝔭 ^ degree 𝔮) h).2
    exact (degree_pos 𝔮).ne' (mod_cast (q.independent ker ne (m := degree 𝔮) (n := degree 𝔭) (by simpa [l, r] using this.symm)).1)
  have few := cycles_le_card_primesAbove (F := F) o true le <| by
    filter_upwards [conj k, tendsto_fst_likely.eventually (good k)] with x conj good u per p
    refine (card_le_fixed a (c := fun 𝔭 : Ones F x.1 => q.map (primeClass 𝔭.1.1)) (fun 𝔭 𝔮 e => Subtype.ext <| Subtype.ext <|
      by_contra fun ne => one_ne_zero (q.independent ker ne (m := 1) (n := 1) (by simpa)).1) fun 𝔭 => ?_).1
    obtain ⟨e, c⟩ := good _ (mem_primesAbove_of_eq 𝔭.2)
    obtain ⟨g, c⟩ := onto.exists.1 (isConj_iff.1 ((conj u per p).symm.trans c))
    obtain ⟨m, e'⟩ := ta (Fr 𝔭.1.1) (g * u * g⁻¹) (by simpa [← pow, degree, 𝔭.1.2] using c.symm)
    exact ⟨⟨_, m⟩, isConj_iff.2 ⟨g, rfl⟩, e'.trans e⟩
  have all : ∀ᶠ x in likely Θ.primes, ∃ u ∈ K.act.periods x.2, Y.pos u = Real.log x.1 ∧ IsConj (θ k x.1) (π k u) ∧
      Cycles (ι := primesAbove F x.1) G (π k : Y →* Z k) u (t ·) (degree ·.1) := by
    filter_upwards [K.exists_period, conj k, few, tendsto_fst_likely.eventually ((good k).and f.sum_logb)] with x ⟨u, per, p⟩ conj few ⟨good, sum⟩
    refine ⟨u, per, p, conj u per p, exists_cycles onto (fun 𝔭 => (conj u per p).symm.trans (good _ 𝔭.2).2) (fun _ => degree_pos _)
      (fun 𝔭 u e => (ta _ u (pow 𝔭 ▸ e)).1) (fun 𝔭 𝔮 h => Subtype.ext (sep _ (pow 𝔮) (good _ 𝔭.2).1 (good _ 𝔮.2).1 h)) (few u per p) ?_⟩
    rw [index, ← Nat.cast_inj (R := ℝ), ← sum, Finset.sum_coe_sort, Nat.cast_sum]
    exact Finset.sum_congr rfl fun 𝔭 m => by simp [pnorm_eq_pow m, Real.logb, x.1.2.log_pos.ne']
  constructor
  · filter_upwards [all, val.pow, tendsto_fst_likely.eventually (good k)] with x ⟨u, per, p, _, c⟩ val good 𝔭 s
    obtain ⟨m, val⟩ := val 𝔭 s u per p
    obtain ⟨𝔮, h⟩ := c.exists_alike onto (.refl _)
    obtain rfl := sep ⟨_, m⟩ rfl (good _ 𝔮.2).1 val h
    obtain ⟨g, e⟩ := pow 𝔮 ▸ h.pow (degree 𝔮.1)
    exact ⟨⟨_, m⟩, isConj_iff.2 ⟨ρ g, by simpa using (tρ (g * Fr 𝔮 * g⁻¹) _ e).2.symm⟩, (Square.periodGroup K _).pow_mem per _, by simp [p, pnorm_eq_pow s.mem]⟩
  filter_upwards [exists_of_likely all, ae k] with p ⟨_, u, _, _, c, h⟩ ae φ cl j pos
  exact (ae j pos).mono fun z e => (h.ind_eq onto (fun _ => degree_pos _) (pow ·.1) (tρ.comp φ) cl ((c.pow j).symm.trans e)).trans <| by
    rw [← Finset.sum_coe_sort (primesAbove F p)]; rfl

theorem exists_weil (sees : ∀ n ≠ 0, Sees div K G n) : ∃ V : Weil F G, (∀ g, V.pos g = Y.pos g) ∧
    ∀ {H : Type} [Group H] [TopologicalSpace H] (ρ : G →ₜ* H), Galois.NoSmallSubgroups H →
      ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → ∃ u : G, IsConj (ρ (V.Fr 𝔭)) (ρ u) ∧ u.1 ∈ K.act.periods x.2 ∧ Y.pos u = Real.log (pnorm 𝔭) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  have A := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  obtain ⟨_, r⟩ := Motives.GaloisCurveConstruction.exists_restricts K M le
  obtain ⟨S, H⟩ := (Motives.GaloisCurveConstruction.matches_of_true R true r).setting R.curve.crosses_total
  obtain ⟨W, posW, terms⟩ := index ▸ exists_lGroup H.crosses H.gives H.integral G o
  obtain ⟨Fr, pos, h⟩ := exists_elements o index f true le R (sees 1 one_ne_zero)
  refine ⟨⟨W, Fr, fun 𝔭 => (posW _).trans (pos 𝔭), fun {d φ} c => ?_, fun ψ => ?_⟩, posW, fun ρ lie => (h ρ lie).1⟩
  · obtain ⟨ρ, k, u, e⟩ := id c
    obtain rfl := funext e
    filter_upwards [Integers.eventually_prime (h ⟨ρ.codRestrict _ u, k.subtype_mk _⟩ Motives.Local.noSmall_unitary).2] with p h hp j pos
    refine (terms c hp pos).trans ((integral_congr_ae (h hp (·.1.trace) c.map_conj j pos)).trans (.trans ?_ (localSum_eq (p := ⟨p, hp⟩) _ pos).symm))
    rw [integral_const, Measure.real, slice_univ A.solved.choose_spec.full hp pos, ENNReal.toReal_ofReal hp.log_pos.le]; rfl
  obtain ⟨n, ne, k⟩ := exists_level ψ
  obtain ⟨B, q, a, lie, ker, val⟩ := sees n ne
  obtain ⟨χ, c, e⟩ := k B q ker
  refine ⟨_, c.comp a.1 a.2, eventually_primesAbove.1 ?_⟩
  filter_upwards [f.exists_selects ((h a lie).1.and val), eventually_primesAbove.2 e] with p h e 𝔭 m
  obtain ⟨v, -, s, h, val⟩ := h 𝔭 m ∅ (by simp)
  obtain ⟨u, k, per, p⟩ := h 𝔭 s
  exact (c.eq_of_isConj k).trans ((congrArg χ (val 𝔭 s u per p).2).trans (e 𝔭 m))

end Automorphic.Tower
