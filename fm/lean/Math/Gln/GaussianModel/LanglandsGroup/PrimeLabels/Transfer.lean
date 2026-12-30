import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass)
open Maass.Legs (primesAbove eventually_primesAbove covers)
open Automorphic.Tower (Through)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'} {E : Type}
  [Field E] [NumberField E] {α β : Place E → Multiset ℂ} {p : Nat.Primes} {S : Subgroup Z} {S' : Subgroup Z'} {f : Z' →ₜ* Z}

def HasCycles (φ : S → IdeleClasses E) (p : Nat.Primes) (θ : Z) : Prop := ∃ g : primesAbove E p → Z,
  Function.Bijective (fun x : Σ 𝔭 : primesAbove E p, Fin (primeDegree 𝔭.1) => (↑(θ ^ x.2.1 * g x.1) : Z ⧸ S)) ∧
    ∀ 𝔭, Takes φ ((g 𝔭)⁻¹ * θ ^ primeDegree 𝔭.1 * g 𝔭) (primeClass 𝔭.1)

theorem HasCycles.comap {Y : Type} [Group Y] {π : Z →* Y} {φ : S → IdeleClasses E} {φ' : S' → IdeleClasses E} {θ x : Z} {θ' : Z'}
    (h : HasCycles φ p θ) (onto : Function.Surjective f) (k : ∀ {z z' c}, π (f z') = π z → (Takes φ' z' c ↔ Takes φ z c))
    (e : π (f θ') = π (x * θ * x⁻¹)) : HasCycles φ' p θ' := by
  obtain ⟨g, b, t⟩ := h
  choose g' lift using fun 𝔭 => onto (x * g 𝔭)
  have mem {z z'} (e : π (f z') = π z) : z' ∈ S' ↔ z ∈ S := ⟨fun m => ((k e).1 ⟨⟨_, m⟩, rfl, rfl⟩).mem, fun m => ((k e).2 ⟨⟨_, m⟩, rfl, rfl⟩).mem⟩
  refine ⟨g', ⟨fun i j h => b.1 (QuotientGroup.eq.2 ((mem ?_).1 (QuotientGroup.eq.1 h))), QuotientGroup.mk_surjective.forall.2 fun z =>
    (b.2 ↑(x⁻¹ * f z)).imp fun i h => QuotientGroup.eq.2 ((mem ?_).2 (QuotientGroup.eq.1 h))⟩, fun 𝔭 => (k ?_).2 (t 𝔭)⟩
  all_goals simp only [map_mul, map_inv, map_pow, e, lift, conj_pow]; group

theorem takes_restrict {X : Type} {φ : S → X} {z c} : Takes (φ ∘ Automorphic.Tower.restrict f S) z c ↔ Takes φ (f z) c := by
  rw [takes_iff, takes_iff]; rfl

theorem Labels.Represents.congr {Λ : Labels N E} (h : Λ.Represents α) (e : ∀ᶠ 𝔭 in cofinite, α 𝔭 = β 𝔭) : Λ.Represents β :=
  have ⟨d, ρ, h⟩ := h; ⟨d, ρ, by filter_upwards [h, e] with 𝔭 h e using e ▸ h⟩

theorem Represents.congr (h : Represents Θ α) (e : ∀ᶠ 𝔭 in cofinite, α 𝔭 = β 𝔭) : Represents Θ β :=
  have ⟨Z, N, Λ, h⟩ := h; ⟨Z, N, Λ, h.congr e⟩

variable [Integers.Large L]

namespace Labels
variable (Λ : Labels N E)

noncomputable def comap (m : IsMorphism N' N f) (onto : Function.Surjective f) : Labels N' E where
  group := Λ.group.comap f.1
  isOpen := Λ.isOpen.preimage f.continuous
  index := (Subgroup.index_comap_of_surjective _ onto).trans Λ.index
  cls := Λ.cls.comp (Automorphic.Tower.restrict f _)
  cycles := by
    obtain ⟨Y, π, lie, t, -⟩ := exists_through Λ.isOpen Λ.cls Λ.cls lie_ideleClasses lie_ideleClasses
    filter_upwards [Λ.cycles, m.frobenius π lie] with p h conj θ k
    obtain ⟨x, e⟩ := conj _ θ (isFrobenius_frob N p) k
    exact HasCycles.comap (π := (π : Z →* Y)) (h _ (isFrobenius_frob N p)) onto
      (fun e => takes_restrict.trans ⟨(·.through t e), (·.through t e.symm)⟩) e

variable {Λ}

theorem represents_of_exists {d : ℕ} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (h : ∀ᶠ 𝔭 in cofinite, ∃ u, Λ.IsFrob 𝔭 u ∧ (ρ u).1.charpoly.roots = α 𝔭) : Λ.Represents α := ⟨d, ρ, by
  filter_upwards [h, Λ.eventually_conj ρ Motives.Local.noSmall_unitary] with 𝔭 ⟨u, f, e⟩ conj u' f'
  obtain ⟨g, c⟩ := conj u u' f f'
  rw [c, ← e, map_mul, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]⟩

theorem Represents.comap (h : Λ.Represents α) (m : IsMorphism N' N f) (onto) : (Λ.comap m onto).Represents α := by
  obtain ⟨d, ρ, h⟩ := h
  obtain ⟨Y, π, lie, a, b⟩ := exists_through Λ.isOpen Λ.cls ρ lie_ideleClasses Motives.Local.noSmall_unitary
  refine ⟨d, ρ.comp (Automorphic.Tower.restrict f _), eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_primesAbove.2 h, m.frobenius π lie] with p h conj 𝔭 mem u ⟨c, q, θ, n, k, pow⟩
  obtain rfl := eq_of_primesAbove mem n
  obtain ⟨x, e⟩ := conj _ θ (isFrobenius_frob N p) k
  replace e : π (f u) = π ((x * frob N p * x⁻¹) ^ primeDegree 𝔭) := by rw [pow, map_pow, map_pow, map_pow, e]
  obtain ⟨w, a⟩ := a ⟨f u, u.2⟩ _ e
  have := h 𝔭 mem ⟨_, w⟩ ⟨a.trans c, p, _, mem, (isFrobenius_frob N p).conj x, rfl⟩
  rwa [(b ⟨f u, u.2⟩ _ e).2] at this

theorem Represents.relabel (h : Λ.Represents α) (Λ' : Labels N E) : Λ'.Represents α := by
  obtain ⟨d, ρ, h⟩ := h
  obtain ⟨g, mem, same⟩ := Λ'.exists_conj Λ
  refine ⟨d, ρ.comp ⟨.mk' (fun u => ⟨_, (mem u).1 u.2⟩) fun _ _ => Subtype.ext (by simp), .subtype_mk (by fun_prop) _⟩, ?_⟩
  filter_upwards [h, same] with 𝔭 h same u f using h _ ((same u _ rfl).1 f)

end Labels

theorem Represents.eventually (h : Represents Θ α) : ∀ᶠ N in covers Θ, Nonempty (Labels N.2 E) ∧ ∀ Λ : Labels N.2 E, Λ.Represents α := by
  obtain ⟨Z, M, Λ, h⟩ := h
  filter_upwards [Maass.Legs.eventually_le_covers M] with N le
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts N.2 M le
  exact ⟨⟨Λ.comap (.of_restricts r) r.surjective⟩, (h.comap (.of_restricts r) r.surjective).relabel⟩

theorem of_eventually_covers {P : (Σ Z, Cover Θ Z) → Prop} (a : IsAbsolute N) (h : ∀ᶠ N in covers Θ, P N) : P ⟨Z, N⟩ :=
  (Maass.Legs.eventually_covers.1 h).elim fun M h => h _ (a.le M.2)

theorem Represents.absolute (h : Represents Θ α) (a : IsAbsolute N) : Nonempty (Labels N E) ∧ ∀ Λ : Labels N E, Λ.Represents α :=
  of_eventually_covers a h.eventually

theorem Represents.transfer [CountablyMany] [Integers.Large L'] (h : Represents Θ' α) (s : SameGroup Θ Θ') : Represents Θ α := by
  obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨Z', N', a'⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨⟨Λ⟩, h⟩ := h.absolute a'
  obtain ⟨e, m⟩ := s a a'
  exact ⟨Z, N, _, (h Λ).comap m e.surjective⟩

end LanglandsGroupTheory
