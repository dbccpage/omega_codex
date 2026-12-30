import Gln.GaussianModel.Varieties.Contraction.OrdinaryClasses
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.Ideal

noncomputable section
namespace GaussianVarieties.Contract.Ord
open Filter Module RamanujanBound Finsupp

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar]

section
variable {S : Blocks} {X : Variety A} [e : Embedded X S] [Jets.Base X] (𝒩 : Ultrafilter ℕ) (s : S.ι → ℕ)

def ideal (J : (S.ι → ℕ) → Ideal X.A) : Ord X := ⟨[], fun u => {f | f () ∈ J u}⟩

variable (X) in
def unit : Ord X := ⟨[], fun _ => .univ⟩

def hilbert (E : Ord X) (d : ℕ) : ℝ := limUnder 𝒩 fun n : ℕ => finrank A (Submodule.span A (E.deg (n • s) d)) / S.vol (fun k => (n • s) k) ^ (E.word.length + 1)

def jet (d : ℕ) : End ℝ (Ord X →₀ ℝ) :=
  (∏ k, (S.factor k).d.factorial : ℝ) • linearCombination ℝ fun E : Ord X => E.hilbert 𝒩 s d • single (unit X) 1 - single (E.omega d) 1

def jets (D : List ℕ →₀ ℝ) : End ℝ (Ord X →₀ ℝ) := linearCombination ℝ (fun w : List ℕ => (w.map (jet 𝒩 s)).prod) D

structure IsMeanOfLongWords (a : ℕ) (D : List ℕ →₀ ℝ) : Prop where
  letters : ∀ w ∈ D.support, ∀ d ∈ w, a ≤ d
  long : ∀ w ∈ D.support, a ≤ w.length
  sum : (D.sum fun _ c => c) = 1

end

variable {P : Factor} {m : ℕ} (X : Variety A) [e : Embedded X (P.power m)] [Jets.Base (X.prod X)]

def graphIdeal (σ : Equiv.Perm (Fin m)) (c : ℝ) (t : Fin m → ℝ) (n : ℕ) : Ideal (X.prod X).A :=
  .span {∏ k, (e.two.system (.inl k)).val 0 ^ ⌈t k * n⌉₊} * e.graph 1 σ ^ ⌈c * n⌉₊

def graph (σ : Equiv.Perm (Fin m)) (t : Fin m → ℝ) : (ℝ →₀ ℝ) →ₗ[ℝ] Ord (X.prod X) →₀ ℝ :=
  linearCombination ℝ fun c => single (ideal fun u => graphIdeal X σ 0 t (⨅ k, u k)) 1 - single (ideal fun u => graphIdeal X σ c t (⨅ k, u k)) 1

structure Thins (d : ℕ) (r : ℝ →₀ ℝ) : Prop where
  mem : ∀ c ∈ r.support, c ∈ Set.Ioc (0 : ℝ) 1
  sum : (r.sum fun c x => x * c ^ d) = d.factorial

end GaussianVarieties.Contract.Ord
