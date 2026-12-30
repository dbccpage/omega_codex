import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Place
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter MeasureTheory Set NumberField IsDedekindDomain
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

theorem basics : Basics where
  embedding _ _ := inferInstance
  semisimplify _ _ _ _ _ := Calculus.semisimplify
  good _ _ _ _ S := ⟨Links.eventually_good, S.eventually_goodAt, fun 𝔭 => ⟨_, Ideals.isFrobAt_frobAt 𝔭⟩⟩
  motives k _ _ _ S ι := by
    choose U e using fun u : {u // u ∈ pieces k.fixingSubgroup (S.char ι)} => Links.mem_pieces.1 u.2
    refine ⟨(pieces _ _).attach.map U, fun σ => ?_⟩
    have t u : ((U u).ρ σ).trace = u.1 σ := by rw [← e]; simp
    have h := congrFun (Characters.sum_pieces (S.isChar ι)) σ
    rw [Pi.multiset_sum_apply] at h
    simp only [Multiset.map_map, Function.comp_def, t]
    rw [Multiset.attach_map_val' _ fun u : GalQ → ℂ => u σ, h]
    simp [System.char, System.f]

theorem System.exists_basis (S : System k ℓ) (h : 0 < S.r) : ∃ (s : ℕ) (b : GalQ → Fin s → ℤ_[ℓ]), S.IsBasis b :=
  let ⟨_, o, _⟩ := Links.exists_coefs h
  ⟨_, _, Links.isBasis o⟩

namespace Tower
variable (T : Tower D Z)

theorem selects {p : Nat.Primes} {v τ} {𝔭 : HeightOneSpectrum (𝓞 k)} (e : primeOf 𝔭 = p) (l : Motives.inertia p ≤ k.fixingSubgroup)
    (s : Systems.Selects τ 𝔭) (i : τ⁻¹ * T.galois (T.θ (p, v)) ∈ Motives.inertia p) : ∃ g : T.above k, T.Selects (p, v) 𝔭 g := by
  have pow (n : ℕ) : (τ ^ n)⁻¹ * T.galois (T.θ (p, v) ^ n) ∈ Motives.inertia p := by
    rw [← QuotientGroup.eq] at i ⊢; rw [map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, i]
  have mem (n : ℕ) : T.galois (T.θ (p, v) ^ n) ∈ k.fixingSubgroup ↔ degOf 𝔭 ∣ n := by
    rw [← s.pow_mem, ← mul_mem_cancel_right (y := τ ^ n) (l (pow n)), mul_inv_cancel_left]
  exact ⟨⟨Z.phase (T.θ (p, v) ^ degOf 𝔭), Z.pos_phase _, (Packets.galois_phase T _).symm.subst (motive := (· ∈ k.fixingSubgroup)) ((mem _).2 dvd_rfl)⟩,
    degOf 𝔭, ⟨⟨Ideals.degOf_pos 𝔭, (mem _).2 dvd_rfl⟩, fun n h => Nat.le_of_dvd h.1 ((mem n).1 h.2)⟩, by rw [Ideals.normOf_eq, e], rfl, _, s.isFrobAt, pow _⟩

theorem forIdeals (k : IntermediateField ℚ Qbar) [NumberField k] : T.ForIdeals k := by
  have large {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ p : Nat.Primes in cofinite, Q p :=
    (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ h)).mono fun p h => h p.2
  have u := inertia_le_of_isOpen k.fixingSubgroup_isOpen
  refine ⟨fun σ => ?_, ?_, ?_, fun {ℓ _ S ι U w π} r => ?_⟩
  · obtain ⟨z, e⟩ := T.surjective σ
    rw [← Packets.galois_phase T] at e
    exact ⟨⟨Z.phase z, Z.pos_phase z, e.symm.subst (motive := (· ∈ k.fixingSubgroup)) σ.2⟩, e⟩
  · filter_upwards [large u] with p l
    filter_upwards [T.isFrobenius p] with v ⟨τ, f, i⟩
    obtain ⟨𝔭, a, s, -⟩ := Ideals.exists_selects (k := k) p.2 f l
    exact ⟨𝔭 1, T.selects ((a _).2 ⟨1, rfl⟩) l (s 1) (by simpa using i)⟩
  · filter_upwards [tendsto_primeOf.eventually u] with 𝔭 l
    have q : (primeOf 𝔭).Prime := Ideals.prime_primeOf 𝔭
    obtain ⟨τ, f⟩ := exists_isFrobenius q
    obtain ⟨𝔮, a, s, e⟩ := Ideals.exists_selects (k := k) q f (l q)
    obtain ⟨g, b⟩ := (a 𝔭).1 rfl
    refine ⟨⟨_, q⟩, (frequently_ae_iff.2 (Traces.measure_conjMod_pos T (p := ⟨_, q⟩) k.fixingSubgroup_isOpen (f.conj g⁻¹).mod).ne').mono ?_⟩
    rintro v ⟨h, m, i⟩
    refine T.selects rfl (l q) (b ▸ (e g (g * h⁻¹)).2 ⟨0, by simpa using inv_mem m⟩ ▸ s (g * h⁻¹)) (by simpa [mul_assoc] using i)
  · filter_upwards [r.roots, large (Links.eventually_good (S := S))] with p h good
    filter_upwards [h] with v h 𝔭 g σ ⟨n, least, norm, e, τ, f, i⟩ f'
    have at𝔭 : S.GoodAt 𝔭 := System.goodAt_iff.2 (by rwa [primeOf, norm, p.2.pow_minFac least.1.1.ne'])
    have G := (good.isGood ι).of_mem (S.isChar ι) U.char_mem
    have G' := ((System.goodAt_iff.1 at𝔭).isGood ι).of_mem (S.isChar ι) U.char_mem
    rw [h n g ⟨_, least.1.2⟩ e rfl, norm, Nat.cast_pow, ← eigen_char, ← eigen_char]
    congr 1
    exact eigen_congr fun j => (G.apply_pow i j).trans (G'.frobAt_pow U.isMotive.isChar.mem_classes f f' j)

end GaussianFoundations.SlidingFunctions.Tower
