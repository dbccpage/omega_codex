import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.JacobiQuarticGroupLaw
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
variable {R ι : Type} [CommRing R] [Fintype ι] (P : ι → Pt R) {a b d e : ι →₀ ℕ}

def mono (a d : ι →₀ ℕ) : R := ∏ j, (P j).x₀ ^ (a j - d j) * (P j).x₁ ^ d j

@[simp] theorem mono_zero : mono P 0 0 = 1 := by simp [mono]

theorem mono_add (h : d ≤ a) (k : e ≤ b) : mono P (a + b) (d + e) = mono P a d * mono P b e := by
  rw [mono, mono, mono, ← Finset.prod_mul_distrib]; congr! 1 with j
  rw [Finsupp.add_apply, Finsupp.add_apply, ← tsub_add_tsub_comm (h j) (k j)]; ring

@[simp] theorem mono_single (j n i) : mono P (.single j n) (.single j i) = (P j).x₀ ^ (n - i) * (P j).x₁ ^ i := by
  rw [mono, Fintype.prod_eq_single j] <;> simp +contextual

inductive IsCoord (Q : Pt R) : ℕ → R → Prop
  | x₀ : IsCoord Q 1 Q.x₀
  | x₁ : IsCoord Q 1 Q.x₁
  | η : IsCoord Q 2 Q.η

@[simps] def piPt {X : Type} {R : X → Type} (Q : ∀ x, Pt (R x)) : Pt (∀ x, R x) := ⟨fun x => (Q x).x₀, fun x => (Q x).x₁, fun x => (Q x).η⟩

@[simp] theorem mono_piPt {X : Type} {R : X → Type} [∀ x, CommRing (R x)] (Q : ι → ∀ x, Pt (R x)) (x) :
    mono (fun j => piPt (Q j)) a d x = mono (Q · x) a d := by simp [mono]

@[simp] theorem segreTensorMatrix_piPt {ι X : Type} {R : X → Type} [∀ x, CommRing (R x)] (Q : Bool → ι → ∀ x, Pt (R x)) {m} (p : Fin m → Pencil ι) (i r c x) :
    segreTensorMatrix i (fun f j => piPt (Q f j)) p r c x = segreTensorMatrix (i x) (Q · · x) p r c :=
  (Finset.prod_apply ..).trans (Finset.prod_congr rfl fun _ _ => Pt.segre_map (Pi.evalRingHom R x) ..)

variable {S X M U α : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [AddCommGroup U] [Module S U]

variable (S M) in
@[simps] def act (g : X → ℂ) : (X → M) →ₗ[S] X → M where
  toFun Φ x := g x • Φ x
  map_add' _ _ := by ext; simp
  map_smul' r _ := by ext; simp [smul_comm r]

def comb [Fintype α] (f : U →ₗ[S] X → M) (g : α → X → ℂ) : (α → U) →ₗ[S] X → M := ∑ a, act S M (g a) ∘ₗ f ∘ₗ .proj a

@[simp] theorem comb_apply [Fintype α] (f : U →ₗ[S] X → M) (g : α → X → ℂ) (u x) : comb f g u x = ∑ a, g a x • f (u a) x := by simp [comb]

theorem comb_eq [Fintype α] (f : U →ₗ[S] X → M) (g : α → X → ℂ) (u) : comb f g u = ∑ a, act S M (g a) (f (u a)) := by ext; simp

theorem range_comb [Fintype α] (f : U →ₗ[S] X → M) (g : α → X → ℂ) : (comb f g).range = ⨆ a, f.range.map (act S M (g a)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun a => ?_)
  · rintro _ ⟨u, rfl⟩; exact comb_eq f g u ▸ Submodule.sum_mem_iSup fun a => ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨Pi.single a u, by rw [comb_eq, Fintype.sum_eq_single a] <;> simp +contextual⟩
