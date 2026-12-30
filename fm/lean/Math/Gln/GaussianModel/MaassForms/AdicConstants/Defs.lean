import Gln.GaussianModel.MaassForms.AdicConstants.Scale
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.Foundations.Classes.Main
import Gln.GaussianModel.Foundations.Sites.Main

noncomputable section
namespace Maass
open Filter Topology Matrix GaussianFoundations Set Adic
open scoped Kronecker

variable {σ : Scale} {ι κ : σ → Type}

abbrev Scale.BasisConfiguration (σ : Scale) (i : σ) := Site → Fin (σ.base i)

structure Chart (ι : σ → Type) where
  sites : Finset Site
  Copy : σ → Type
  emb (i) : ι i → Copy i → σ.BasisConfiguration i
  inj {i u v c d} : EqOn (emb i u c) (emb i v d) sites → u = v ∧ c = d

namespace Chart
variable (R : Chart ι) (R' : Chart κ)

@[simps sites] def comap (e : ∀ i, κ i ↪ ι i) : Chart κ := ⟨R.sites, R.Copy, fun i u => R.emb i (e i u), fun h => (R.inj h).imp_left ((e _).injective ·)⟩

@[simps sites] def move (g : Equiv.Perm Site) : Chart ι :=
  ⟨R.sites.image g, R.Copy, fun i u c s => R.emb i u c (g.symm s), fun h => R.inj fun s m => by simpa using @h (g s) (by simpa)⟩

@[simps sites] def tens (d : Disjoint R.sites R'.sites) : Chart fun i => ι i × κ i where
  sites := R.sites ∪ R'.sites
  Copy i := R.Copy i × R'.Copy i
  emb i u c := R.sites.piecewise (R.emb i u.1 c.1) (R'.emb i u.2 c.2)
  inj {i u v c e} h := by
    have a : u.1 = v.1 ∧ c.1 = e.1 := R.inj fun s (m : s ∈ R.sites) => by simpa [m] using @h s
    have b : u.2 = v.2 ∧ c.2 = e.2 := R'.inj fun s (m : s ∈ R'.sites) => by simpa [m, Finset.disjoint_right.1 d m] using @h s
    exact ⟨Prod.ext a.1 b.1, Prod.ext a.2 b.2⟩

def Links {i : σ} (u v : ι i) (x y : σ.BasisConfiguration i) : Prop :=
  EqOn x y (↑R.sites)ᶜ ∧ ∃ c, EqOn x (R.emb i u c) R.sites ∧ EqOn y (R.emb i v c) R.sites

open Classical in
def kernel {A : Type*} [Zero A] (a : ∀ i, Matrix (ι i) (ι i) A) (i : σ) (x y : σ.BasisConfiguration i) : A :=
  if h : ∃ p : ι i × ι i, R.Links p.1 p.2 x y then a i h.choose.1 h.choose.2 else 0

variable (σ) in
@[simps sites] def unit : Chart fun _ : σ => Unit := ⟨∅, fun _ => Unit, fun i _ _ _ => ⟨0, σ.base_pos i⟩, fun _ => ⟨rfl, rfl⟩⟩

end Chart

structure Matrices (σ : Scale) (A : Type) [CommRing A] (Adm : ∀ {ι : σ → Type}, (∀ i, Matrix (ι i) (ι i) A) → Prop) (L : Lin) [Sited L] where
  act : (∀ i, σ.BasisConfiguration i → σ.BasisConfiguration i → A) → L.Map Unit Unit
  act_unit : act ((Chart.unit σ).kernel fun _ => 1) = 1
  act_congr {ι : σ → Type} (R : Chart ι) {a b} : Adm a → Adm b → (∀ᶠ i in σ.𝒰, a i = b i) → act (R.kernel a) = act (R.kernel b)
  act_add {ι : σ → Type} (R : Chart ι) {a b} : Adm a → Adm b → act (R.kernel fun i => a i + b i) = act (R.kernel a) + act (R.kernel b)
  act_mul {ι : σ → Type} [∀ i, Fintype (ι i)] (R : Chart ι) {a b} : Adm a → Adm b → act (R.kernel fun i => a i * b i) = act (R.kernel a) * act (R.kernel b)
  act_tens {ι κ : σ → Type} (R : Chart ι) (R' : Chart κ) (d) {a b} : Adm a → Adm b →
    act ((R.tens R' d).kernel fun i => a i ⊗ₖ b i) = act (R.kernel a) * act (R'.kernel b)
  perm_act {ι : σ → Type} (R : Chart ι) (g) {a} : Adm a → perm g (act (R.kernel a)).graph = (act ((R.move g).kernel a)).graph

structure Adic (σ : Scale) (E : Type) [NormedField E] (k : Lin) [Sited k] extends Matrices σ E Bounded k where
  act_null {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) E} : (Null fun i (p : ι i × ι i) => a i p.1 p.2) → act (R.kernel a) = 0

namespace Adic
variable {E : Type} [NormedField E] {k : Lin} [Sited k] (𝒜 : Adic σ E k) (R : Chart ι)

abbrev Cond (E : Type) (ι : σ → Type) := (∀ i, ι i → E) → Prop

def Within (Y : ∀ i, Submodule E (ι i → E)) (P : Cond E ι) : Prop := ∀ x, Moderate x → (∀ i, x i ∈ Y i) → P x

open Classical in
def op (a : ∀ i, Matrix (ι i) (ι i) E) : k.Map Unit Unit := if Bounded a then 𝒜.act (R.kernel a) else 0

open Classical in
def top : k.Sub Unit := (𝒜.op R fun _ => 1).range

variable [∀ i, Fintype (ι i)]

def Kills {α : σ → Type*} (a : ∀ i, Matrix (α i) (ι i) E) : Cond E ι := fun x => Null fun i => a i *ᵥ x i

def IsCond (P : Cond E ι) : Prop := ∃ a : ∀ i, Matrix (ι i) (ι i) E, Bounded a ∧ ∀ x, Moderate x → (P x ↔ Kills a x)

def share (P : Cond E ι) : ℝ := ⨆ Y : {Y // Within Y P}, limUnder (σ.𝒰 : Filter σ) fun i => (Module.finrank E (Y.1 i) / Fintype.card (ι i) : ℝ)

structure IsProj {n : Type} [Fintype n] (Y : Submodule E (n → E)) (p : Matrix n n E) : Prop where
  norm_le (u v) : ‖p u v‖ ≤ 1
  mem (x) : p *ᵥ x ∈ Y
  fix : ∀ x ∈ Y, p *ᵥ x = x

def sub (Y : ∀ i, Submodule E (ι i → E)) : k.Sub Unit := (𝒜.op R fun i => Classical.epsilon (IsProj (Y i))).range

def ker [Complete k] (P : Cond E ι) : k.Sub Unit := ⨆ (Y) (_ : Within Y P), 𝒜.sub R Y

end Adic
end Maass
