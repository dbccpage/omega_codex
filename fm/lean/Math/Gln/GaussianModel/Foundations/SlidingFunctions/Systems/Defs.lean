import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Statement.SlidingFunctions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology Set Polynomial NumberField IsDedekindDomain Module
open scoped Classical Kronecker

namespace Systems

section
variable {G K : Type} [Group G] [Field K]

def char {n : Type} [Fintype n] {H : Subgroup G} (ρ : H → Matrix n n K) (σ : G) : K := if h : σ ∈ H then (ρ ⟨σ, h⟩).trace else 0

def IsChar (H : Subgroup G) (f : G → K) : Prop := ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), char ρ = f

def IsIrr (H : Subgroup G) (u : G → ℂ) : Prop := ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ), IsIrreducible ρ ∧ char ρ = u

def pieces (H : Subgroup G) (f : G → ℂ) : Multiset (G → ℂ) :=
  if h : ∃ s : Multiset (G → ℂ), (∀ u ∈ s, IsIrr H u) ∧ s.sum = f then h.choose else 0

def parts (H : Subgroup G) (f : G → ℂ) : Finset (G → ℂ) := (pieces H f).toFinset

def mult (H : Subgroup G) (f u : G → ℂ) : ℕ := (pieces H f).count u

def dim (f : G → ℂ) : ℕ := ⌊(f 1).re⌋₊

def eigen (f : G → ℂ) (σ : G) : Multiset ℂ := if h : ∃ s : Multiset ℂ, ∀ j : ℕ, f (σ ^ j) = (s.map (· ^ j)).sum then h.choose else 0

def unit (H : Subgroup G) : G → K := indicator H 1

def dual (f : G → K) (σ : G) : K := f σ⁻¹

def conjugate (g : G) (f : G → K) (σ : G) : K := f (g⁻¹ * σ * g)

def reps (H H' : Subgroup G) : Finset G :=
  if h : (range fun x : H' ⧸ H.subgroupOf H' => x.out.1).Finite then h.toFinset else ∅

def induce (H H' : Subgroup G) (f : G → K) : G → K := ∑ g ∈ reps H H', conjugate g f

def kernel {X : Type} (f : G → X) : Subgroup G where
  carrier := {τ | ∀ σ, f (σ * τ) = f σ}
  one_mem' := by simp
  mul_mem' h k σ := by rw [← mul_assoc, k, h]
  inv_mem' h σ := by rw [← h, inv_mul_cancel_right]

def translates (H : Subgroup G) (f : G → K) : Submodule K (G → K) := .span K ((fun g σ => f (σ * g)) '' H)

variable (K) in
def classes (H : Subgroup G) : Submodule K (G → K) where
  carrier := {x | (∀ σ ∉ H, x σ = 0) ∧ ∀ g ∈ H, ∀ σ, x (g * σ) = x (σ * g)}
  zero_mem' := by simp
  add_mem' h k := ⟨fun σ m => by simp [h.1 σ m, k.1 σ m], fun g m σ => by simp [h.2 g m, k.2 g m]⟩
  smul_mem' a x h := ⟨fun σ m => by simp [h.1 σ m], fun g m σ => by simp [h.2 g m]⟩

def convolve (c : G →₀ K) (x : G → K) (σ : G) : K := c.sum fun g a => a * x (g * σ)

variable (G) in
class Characters : Prop where
  sum_pieces {H : Subgroup G} {f} : IsChar H f → (pieces H f).sum = f
  pieces_sum {H : Subgroup G} {s : Multiset _} : (∀ u ∈ s, IsIrr H u) → pieces H s.sum = s
  independent (H : Subgroup G) : LinearIndepOn ℂ id {u | IsIrr H u}
  separate {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} (A : Matrix (Fin d) (Fin d) ℂ) (s : Finset (G → ℂ)) : IsIrreducible ρ →
    ∃ c : G →₀ ℂ, ↑c.support ⊆ (H : Set G) ∧ convolve c (char ρ) = char (fun σ => ρ σ * A) ∧ ∀ u ∈ s, IsIrr H u → u ≠ char ρ → convolve c u = 0
  span_eq_top {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} : IsIrreducible ρ → Submodule.span ℂ (range ρ) = ⊤
  mem_pieces_iff_hom {H : Subgroup G} {d r} {π : H →* Matrix (Fin d) (Fin d) ℂ} {ρ : H →* Matrix (Fin r) (Fin r) ℂ} : IsIrreducible π →
    IsSemisimple ρ → (char π ∈ pieces H (char ρ) ↔ ∃ A : Matrix (Fin r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, ρ σ * A = A * π σ)
  mem_translates_char {K : Type} [Field K] [CharZero K] {H : Subgroup G} {r x} {ρ : H →* Matrix (Fin r) (Fin r) K} : IsSemisimple ρ →
    (x ∈ translates H (char ρ) ↔ ∃ A : Matrix (Fin r) (Fin r) K, x = char fun σ => ρ σ * A)
  mem_pieces_iff {H H' : Subgroup G} {f u} : IsChar H f → H ≤ H' → (u ∈ pieces H f ↔ IsIrr H u ∧ u ∈ translates H' f)
  translates_eq {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → translates H' f = ⨆ u ∈ pieces H f, translates H' u
  inf_classes {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → translates H' f ⊓ classes ℂ H = .span ℂ (parts H f)
  finrank_translates {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → H.relIndex H' ≠ 0 →
    FiniteDimensional ℂ (translates H' f) ∧ finrank ℂ (translates H' f) = H.relIndex H' * ∑ u ∈ parts H f, dim u ^ 2

variable (G) in
class Products : Prop where
  translates_mul {H : Subgroup G} {f f' : G → ℂ} : IsChar H f → IsChar H f' → translates H (f * f') = translates H f * translates H f'
  mult_mul_dual {H : Subgroup G} {f u} : IsChar H f → IsIrr H u → mult H (f * dual u) (unit H) = mult H f u
  mult_induce {H H' : Subgroup G} [H.FiniteIndex] {f v} : IsChar H f → H ≤ H' → IsIrr H' v →
    mult H' (induce H H' f) v = mult H (f * dual v) (unit H)

end

def usual : Filter ℕ := .comk (fun s => (fun x : ℕ => ({p ∈ s | p.Prime ∧ p ≤ x}.ncard : ℝ)) =o[atTop] fun x => x / Real.log x)
  (by simp) (fun _ h _ l => Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun x => by
    simp only [Real.norm_natCast, Nat.cast_le]
    exact ncard_le_ncard (fun p m => by exact ⟨l m.1, m.2⟩) ((finite_Iic x).subset fun _ m => by exact m.2.2)) h)
  fun s h t k => (Asymptotics.isBigO_of_le _ fun x => by
    simp only [← Nat.cast_add, Real.norm_natCast, Nat.cast_le, mem_union, or_and_right]; exact ncard_union_le ..).trans_isLittleO (h.add k)

def primeOf {k : Type} [Field k] [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := (normOf 𝔭).minFac

def degOf {k : Type} [Field k] [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := Nat.log (primeOf 𝔭) (normOf 𝔭)

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : k.fixingSubgroup := Classical.epsilon (IsFrobAt 𝔭)

def idealsOver (k : Type) [Field k] [NumberField k] (p : ℕ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  if h : {𝔭 : HeightOneSpectrum (𝓞 k) | primeOf 𝔭 = p}.Finite then h.toFinset else ∅

structure Selects (τ : GalQ) (𝔭 : HeightOneSpectrum (𝓞 k)) : Prop where
  isFrobenius : IsFrobenius (primeOf 𝔭) τ
  pow_mem {j : ℕ} : τ ^ j ∈ k.fixingSubgroup ↔ degOf 𝔭 ∣ j
  isFrobAt : IsFrobAt 𝔭 ⟨τ ^ degOf 𝔭, pow_mem.2 dvd_rfl⟩

variable (k) in
class Ideals : Prop where
  prime_primeOf (𝔭 : HeightOneSpectrum (𝓞 k)) : (primeOf 𝔭).Prime
  degOf_pos (𝔭 : HeightOneSpectrum (𝓞 k)) : 0 < degOf 𝔭
  normOf_eq (𝔭 : HeightOneSpectrum (𝓞 k)) : normOf 𝔭 = primeOf 𝔭 ^ degOf 𝔭
  natCast_mem {p : ℕ} {𝔭 : HeightOneSpectrum (𝓞 k)} : p.Prime → ((p : 𝓞 k) ∈ 𝔭.asIdeal ↔ primeOf 𝔭 = p)
  mem_idealsOver {p 𝔭} : 𝔭 ∈ idealsOver k p ↔ primeOf 𝔭 = p
  sum_degOf_le (p) : ∑ 𝔭 ∈ idealsOver k p, degOf 𝔭 ≤ finrank ℚ k
  isFrobAt_frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : IsFrobAt 𝔭 (frobAt 𝔭)
  isFrobAt_conj {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → ∀ g, IsFrobAt 𝔭 (g * σ * g⁻¹)
  isFrobAt_exists_conj {𝔭} {σ τ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobAt 𝔭 τ → ∃ g, InInertiaAt 𝔭 ((g * σ * g⁻¹)⁻¹ * τ)
  inInertiaAt_inInertia {𝔭} {σ : k.fixingSubgroup} : InInertiaAt 𝔭 σ → InInertia (primeOf 𝔭) σ
  exists_inInertiaAt {p : ℕ} {σ : k.fixingSubgroup} : p.Prime → InInertia p σ → ∃ 𝔭, primeOf 𝔭 = p ∧ InInertiaAt 𝔭 σ
  isFrobAt_exists_pow {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → inertia (primeOf 𝔭) ≤ k.fixingSubgroup →
    ∃ τ, Selects τ 𝔭 ∧ (τ ^ degOf 𝔭)⁻¹ * σ ∈ inertia (primeOf 𝔭)
  exists_selects {p : ℕ} {τ} : p.Prime → IsFrobenius p τ → inertia p ≤ k.fixingSubgroup → ∃ 𝔭 : GalQ → HeightOneSpectrum (𝓞 k),
    (∀ 𝔮, primeOf 𝔮 = p ↔ ∃ g, 𝔭 g = 𝔮) ∧ (∀ g, Selects (g⁻¹ * τ * g) (𝔭 g)) ∧ ∀ g g', 𝔭 g = 𝔭 g' ↔ ∃ j : ℕ, g⁻¹ * τ ^ j * g' ∈ k.fixingSubgroup
  induce_pow {p : ℕ} {τ x} : p.Prime → IsFrobMod p τ → inertia p ≤ k.fixingSubgroup → x ∈ classes ℂ k.fixingSubgroup → inertia p ≤ kernel x →
    ∀ j : ℕ, induce k.fixingSubgroup ⊤ x (τ ^ j) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * x ((frobAt 𝔭).1 ^ (j / degOf 𝔭))

class Densities : Prop where
  densityOne_iff {k : IntermediateField ℚ Qbar} [NumberField k] {s : Set (HeightOneSpectrum (𝓞 k))} :
    DensityOne s ↔ ∀ᶠ p in usual, ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ s
  most_iff {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Q : ℕ → Prop} :
    Integers.HoldsForMostPlaces D (fun ω => Q ω.1) ↔ ∀ᶠ p in usual, Q p
  chebotarev {Q : ℕ → Prop} : (∀ᶠ p in usual, Q p) → Dense {σ | ∃ p, p.Prime ∧ Q p ∧ IsFrobenius p σ}
  dense_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {Q} :
    Integers.HoldsForMostPlaces D Q → Dense {σ | ∃ ω, Q ω ∧ T.galois (T.θ ω) = σ}
  integral_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H : Subgroup GalQ}
    {p : Nat.Primes} {x τ} : IsOpen (H : Set GalQ) → x ∈ classes ℂ H → inertia p ≤ kernel x → IsFrobMod p τ →
      MeasureTheory.Integrable (fun v => x (T.galois (T.θ (p, v)))) (Integers.placesOver D p) ∧
        ∫ v, x (T.galois (T.θ (p, v))) ∂Integers.placesOver D p = induce H ⊤ x τ / H.index

def _root_.GaussianFoundations.SlidingFunctions.System.char (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (σ : GalQ) : ℂ := ι (S.f σ)

abbrev _root_.GaussianFoundations.SlidingFunctions.Motive.char {S : System k ℓ} {ι} (U : Motive S ι) : GalQ → ℂ := Systems.char U.ρ

variable (ι : ℚ_[ℓ] →+* ℂ)

def IsSystem (H : Subgroup GalQ) (f : GalQ → ℂ) : Prop :=
  ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : System k ℓ), k.fixingSubgroup = H ∧ S.char ι = f

def IsMotive (H : Subgroup GalQ) (u : GalQ → ℂ) : Prop := ∃ f, IsSystem ι H f ∧ u ∈ pieces H f

variable (ℓ) in
structure IsGood {X : Type} (f : GalQ → X) (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  le : inertia p ≤ kernel f

def adic : Subalgebra ℂ (GalQ → ℂ) := Algebra.adjoin ℂ {y | ∃ x : GalQ → ℚ_[ℓ], Continuous x ∧ y = fun σ => ι (x σ)}

class Operations : Prop where
  zero {H : Subgroup GalQ} : IsOpen (H : Set GalQ) → IsSystem ι H 0
  one : IsSystem ι ⊤ 1
  cyclo : IsSystem ι ⊤ (cyclo ι)
  add {H f f'} : IsSystem ι H f → IsSystem ι H f' → IsSystem ι H (f + f')
  mul {H f f'} : IsSystem ι H f → IsSystem ι H f' → IsSystem ι H (f * f')
  restrict {H H' : Subgroup GalQ} {f} : IsSystem ι H' f → H ≤ H' → IsOpen (H : Set GalQ) → IsSystem ι H (unit H * f)
  conjugate {H H' f} : IsSystem ι H f → ∀ g, (∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) → IsSystem ι H' (conjugate g f)
  induce {H H' f} : IsSystem ι H f → H ≤ H' → IsSystem ι H' (induce H H' f)
  part {H f} : IsSystem ι H f → ∀ (P : Finset (GalQ → ℂ)) (C : ℕ),
    (∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, ∑ u ∈ P, mult H f u * u σ = a ∧ |a| ≤ p ^ C) → IsSystem ι H (∑ u ∈ P, mult H f u • u)
  small {H f} : IsSystem ι H f → ∃ C : ℕ, ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, f σ = a ∧ |a| ≤ p ^ C
  isGood_cyclo {p : ℕ} : p.Prime → p ≠ ℓ → IsGood ℓ (SlidingFunctions.cyclo ι) p
  cyclo_frob {p : ℕ} {σ} : p.Prime → p ≠ ℓ → IsFrobMod p σ → SlidingFunctions.cyclo ι σ = p

class Links (S : System k ℓ) : Prop where
  mem_pieces {ι : ℚ_[ℓ] →+* ℂ} {u} : u ∈ pieces k.fixingSubgroup (S.char ι) ↔ ∃ U : Motive S ι, U.char = u
  semisimple_map (ι : ℚ_[ℓ] →+* ℂ) : IsSemisimple fun σ => (S.ρ σ).map ι
  good_iff {p} : S.Good p ↔ inertia p ≤ k.fixingSubgroup ∧ IsGood ℓ S.f p
  eventually_good : ∀ᶠ p : ℕ in atTop, p.Prime → S.Good p
  exists_central {x} : x ∈ translates ⊤ S.f ⊓ classes ℚ_[ℓ] k.fixingSubgroup → ∃ c : GalQ →₀ ℚ_[ℓ], ↑c.support ⊆ (k.fixingSubgroup : Set GalQ) ∧
    convolve c S.f = x ∧ ∀ ι, ∀ u ∈ pieces k.fixingSubgroup (S.char ι), ∃ a : ℂ, convolve (c.mapRange ι (map_zero ι)) u = a • u
  finrank_entries (ι : ℚ_[ℓ] →+* ℂ) : finrank ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range fun (i : Fin S.r × Fin S.r) σ => S.ρ σ i.1 i.2)) =
    ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2
  exists_tensor (S' : System k ℓ) : ∃ (T : System k ℓ) (e : Fin S.r × Fin S'.r ≃ Fin T.r), ∀ σ, T.ρ σ = (S.ρ σ ⊗ₖ S'.ρ σ).reindex e e
  exists_restrict {k' : IntermediateField ℚ Qbar} [NumberField k'] (l : k'.fixingSubgroup ≤ k.fixingSubgroup) :
    ∃ (T : System k' ℓ) (e : Fin S.r ≃ Fin T.r), ∀ σ, T.ρ σ = (S.ρ (Subgroup.inclusion l σ)).reindex e e
  exists_coefs : 0 < S.r → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0
  exists_coefs_of_basis {s} {b : GalQ → Fin s → ℤ_[ℓ]} : 0 < S.r → S.IsBasis b → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 ∧ M.s = s ∧ HEq (M.form 0) b
  isBasis {M : Coefs ℓ} : M.IsModuleOfSystem S → S.IsBasis (M.form 0)
  r_pos {M : Coefs ℓ} : M.IsModuleOfSystem S → 0 < S.r
  coefs_good {M : Coefs ℓ} : M.IsModuleOfSystem S → ∀ {p}, M.Good p ↔ S.Good p
  s_eq {M : Coefs ℓ} : M.IsModuleOfSystem S → ∀ ι, M.s = k.fixingSubgroup.index * ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2

class Calculus : Prop where
  [characters (G : Type) [Group G] : Characters G]
  [products (G : Type) [Group G] : Products G]
  [ideals (k : IntermediateField ℚ Qbar) [NumberField k] : Ideals k]
  [densities : Densities]
  [operations {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) : Operations ι]
  [links {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) : Links S]
  semisimplify {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) → (∃ β, SmallTraces ρ β) →
      ∃ S : System k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1)
  of_finite {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (range ρ).Finite → (∀ σ, ∃ a : ℤ, (ρ σ).trace = a) → IsSemisimple ρ ∧ (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) ∧ SmallTraces ρ 0
  countable (ℓ : ℕ) [Fact ℓ.Prime] : {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : System k ℓ), S.f = f}.Countable

attribute [instance] Calculus.characters Calculus.products Calculus.ideals Calculus.densities Calculus.operations Calculus.links

end GaussianFoundations.SlidingFunctions.Systems
