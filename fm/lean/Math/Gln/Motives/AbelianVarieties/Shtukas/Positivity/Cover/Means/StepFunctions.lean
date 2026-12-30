import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.PlaceMeans
open MeasureTheory ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
open GaussianFoundations.Motives (IsPart)
open GaussianFoundations.Integers (PrimePlace placesOver)

variable {α : Type*} [Zero α] {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Zn : Zones L}

theorem isPart_congr {r : Nat.Primes} {U U' : Set L.Place} (h : IsPart D r U) (m : MeasurableSet U')
    (e : ∀ᵐ v ∂placesOver D r, v ∈ U ↔ v ∈ U') : IsPart D r U' := by
  obtain ⟨V, n, k⟩ := h.exists_div
  refine ⟨m, V, n, ?_⟩
  filter_upwards [k, (ae_withDensity_iff (Places.measurable_order _).ennreal_ofReal).1 e] with v k e
  rw [k]
  by_cases z : D.ord r v = 0
  · rw [Set.indicator_apply_eq_zero.2 fun _ => z, Set.indicator_apply_eq_zero.2 fun _ => z]
  · have := e fun o => z ((ENNReal.ofReal_eq_zero.1 o).antisymm (Places.order_nonneg ..))
    by_cases i : v ∈ U
    · rw [Set.indicator_of_mem i, Set.indicator_of_mem (this.1 i)]
    · rw [Set.indicator_of_notMem i, Set.indicator_of_notMem (mt this.2 i)]

theorem marks_indicator (S : Sites D) {m : PrimePlace L → α} (h : Marks D m) : Marks D (S.good.indicator m) := by
  refine ⟨⟨fun r => ((h.marks.finite r).insert 0).subset ?_, fun r U => ?_⟩,
    h.supp.imp fun T t x n => Set.indicator_apply_eq_zero.2 fun _ => t x n⟩
  · rintro _ ⟨v, rfl⟩
    by_cases i : (r, v) ∈ S.good <;> simp [i]
  · have p := h.marks.isPart r U
    have g : MeasurableSet {v | (r, v) ∈ S.good} := measurable_prodMk_left S.measurableSet
    refine isPart_congr p ?_ (((ae_allPlaces D).1 S.conull r).mono fun v i => by simp [i])
    convert (g.inter p.measurableSet).union (g.compl.inter (MeasurableSet.const (0 ∈ U))) using 1
    ext v
    by_cases i : (r, v) ∈ S.good <;> simp [i]

theorem isPart_prime_of_locConst (r : Nat.Primes) {P : AlgebraicPrime → Prop} (l : AlgebraicPrime.LocConst P) : IsPart Zn.D r {v | P (Zn.pri (r, v))} := by
  convert (Zn.marks (simple_oneOn (natOf r) (s := {u | P u}) l)).marks.isPart r {1} using 1
  ext v
  by_cases i : P (Zn.pri (r, v)) <;> simp [oneOn, i]

theorem simple_of_step {𝒲 : HeightedPlaceSystem} {S : Sites Zn.D} (I : 𝒲.In S) {X : Colours 𝒲}
    (frob : ∀ q : Nat.Primes, X.q₀ ≤ q.val → ∃ θ : L.Place → X.G, (∀ U, MeasurableSet U → IsPart Zn.primes q (θ ⁻¹' U)) ∧
      ∀ ω, 𝒲.char ω = q.val → X.g ω = θ (I.site ω).v)
    {f : 𝒲.Place → α} (h : X.Step f) : ∃ m : PrimePlace L → α, Marks Zn.D m ∧ f = fun ω => m (I.site ω).x := by
  classical
  obtain ⟨T, N, c, large, s, eq⟩ := h
  have un : Galois.Unram X.S N := fun v n σ => (s 0).unram v σ n
  have out {q} (m : q ∈ T) : q ∉ X.S := fun h => (X.lt q h).not_ge (large q m).2
  have this (r : Nat.Primes) (m : natOf r ∈ T) : ∃ θ : L.Place → X.G, (∀ U, MeasurableSet U → IsPart Zn.D r (θ ⁻¹' U)) ∧
      ∀ ω, 𝒲.char ω = natOf r → X.g ω = θ (I.site ω).v :=
    (frob ⟨_, (large _ m).1⟩ (large _ m).2).imp fun _ h => ⟨fun U u => ⟨(h.1 U u).1, (h.1 U u).2⟩, h.2⟩
  choose! θ part col using this
  refine ⟨fun x => if natOf x.1 ∈ T then c (natOf x.1) (θ x.1 x.2, (Zn.pri x).frob) else 0,
    ⟨⟨fun r => ((s (natOf r)).finite.insert 0).subset ?_, fun r t => ?_⟩, T.preimage natOf natOf_injective.injOn,
      fun x n => ite_eq_right (by simpa using n)⟩, funext fun ω => ?_⟩
  · rintro _ ⟨v, rfl⟩
    by_cases n : natOf r ∈ T <;> simp [n]
  · by_cases n : natOf r ∈ T; swap
    · by_cases z : 0 ∈ t <;> simp [n, z, IsPart.univ, IsPart.empty]
    simp only [n, ite_true]
    generalize e : natOf r = q at n
    have := N.quotient_finite_of_isOpen (s q).isOpen
    have loc (σ : GalQ ⧸ N) := un.locConst_mem (s q).isOpen (A := {τ | (τ : GalQ ⧸ N) = σ})
      (fun g h k n => (QuotientGroup.mk_mul_of_mem g n).trans h) (P := (· = q)) fun _ h => h ▸ ⟨(large q n).1, out n⟩
    have borel (σ) : MeasurableSet {γ | c q (γ, σ) ∈ t} := by
      convert ((s q).finite.inter_of_left t).measurableSet_biUnion fun a _ => (s q).measurable σ a
      ext γ
      simp only [Set.mem_iUnion₂]
      exact ⟨fun h => ⟨_, ⟨⟨_, rfl⟩, h⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.2⟩
    have same (γ) (σ : GalQ) : c q (γ, (σ : GalQ ⧸ N).out) = c q (γ, σ) := by
      obtain ⟨k, h⟩ := QuotientGroup.mk_out_eq_mul N σ
      rw [h, (s q).level _ _ _ k.2]
    convert IsPart.biUnion Set.finite_univ fun σ : GalQ ⧸ N => (isPart_prime_of_locConst r (loc σ)).inter (part r (e ▸ n) _ (borel σ.out)) using 1
    ext; simp [e, same]
  · have ch : 𝒲.char ω = natOf (I.site ω).x.1 := (I.char_site ω).trans (I.site ω).site_underlyingPrime_p
    beta_reduce
    rw [eq, ← ch]
    refine ite_congr rfl (fun m => ?_) fun _ => rfl
    have p := (large _ m).1
    have : (𝒲.pri ω).IsFrob (𝒲.frob ω) := (AlgebraicPrime.isFrob_frob (by rw [AlgebraicPrime.base_p (.inr p)]; exact p)).conj _
    rw [I.prime_site] at this
    rw [Colours.lab, col _ (ch ▸ m) ω ch]
    exact un.congr (f := fun σ => c _ (_, σ)) ((s _).level _) (I.char_site ω ▸ out m) this (AlgebraicPrime.isFrob_frob this.1)

end ShtukaTheory.Positive.PlaceMeans
