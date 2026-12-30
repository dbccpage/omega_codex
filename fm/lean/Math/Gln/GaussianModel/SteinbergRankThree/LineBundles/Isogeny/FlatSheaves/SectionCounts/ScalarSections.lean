import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.LineDivision
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.ProductOfCurves
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Matrix Function
open scoped UpperHalfPlane ComplexConjugate
variable {S M ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {F : Sheaf S M ι τ}
  {A : Bool → Matrix ι ι ℂ} {c : Bool → ι → ℂ} {K : Matrix ι ι ℂ} {a a' : ι → ℂ} {g g' : (ι → ℂ) → ℂ} {f : Bool} {Φ : (Bool → ι → ℂ) → M}

namespace Counts

def turns (τ : ℍ) : Submonoid ℂ where
  carrier := {r | ∃ n : ℤ, conj r * r = n ∧ ∀ d c, ∀ g ∈ Sec τ d c, (fun y => g (r * y)) ∈ Sec τ (n * d) (conj r * c)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨m, a, h⟩ ⟨n, b, k⟩ => ⟨m * n, by simp [← a, ← b]; ring, fun d c g p => by
    simpa [mul_assoc, mul_left_comm] using k _ _ _ (h d c g p)⟩

theorem int_mem_turns {τ : ℍ} (n : ℤ) : (n : ℂ) ∈ turns τ := ⟨n ^ 2, by simp [sq], fun _ _ _ h => by simpa using Sec.scale h n⟩

theorem I_mem_turns {τ : ℍ} (h : τ = .I) : .I ∈ turns τ := ⟨1, by simp, fun _ _ _ k => by simpa using Sec.turn k (h ▸ rfl)⟩

def form (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec (star v) v

structure IsScalar (τ : ℍ) (K : Matrix ι ι ℂ) (a : ι → ℂ) (g : (ι → ℂ) → ℂ) : Prop where
  mem : g ∈ Axial (fun _ => τ) K a
  int (i) : ∃ d : ℤ, K i i = d

theorem isScalar_dot {τ : ℍ} {v : ι → ℂ} (h : ∀ i, v i ∈ turns τ) {d : ℤ} {c g} (m : g ∈ Sec τ d c) :
    IsScalar τ ((d : ℂ) • form v) (c • star v) fun x => g (v ⬝ᵥ x) := by
  choose n e k using h
  have e i : ((d : ℂ) • form v) i i = (n i * d : ℤ) := by simp [form, vecMulVec_apply, e, mul_comm (d : ℂ)]
  refine ⟨⟨m.1.comp (by unfold dotProduct; fun_prop), fun i x p => ?_⟩, fun i => ⟨_, e i⟩⟩
  rw [e]
  convert (k i _ _ _ (Sec.shift m (v ⬝ᵥ x))).2 p 0 using 1
  · simp [add_comm]
  · rw [multiplier_eq_axisFactor, smul_eq_mul]
    congr 2 <;> simp [form, smul_mulVec, vecMulVec_mulVec]
    ring

theorem IsScalar.line {τ : ℍ} (h : IsScalar τ K a g) {i} {d : ℤ} (e : K i i = d) (x) :
    (fun y : ℂ => g (x + Pi.single i y)) ∈ Sec τ d ((K *ᵥ x) i + a i) := by
  convert Sec.shift (Axial.line h.mem e x) (x i) using 2
  · rw [mulVec_update, e]; ring
  · simp [update_eq_add]

theorem IsScalar.axis (h : IsScalar (τ f) K a g) (A : Twist ι) (c : Bool → ι → ℂ) (f' i) (x : Bool → ι → ℂ) :
    ∃ d b, (fun y => g ((x + Pi.single f' (Pi.single i y) :) f)) ∈ Sec (τ f') d b ∧ ⌊((A + Pi.single f K :) f' i i).re⌋ = ⌊(A f' i i).re⌋ + d ∧
      ((A + Pi.single f K :) f' *ᵥ x f') i + (c + Pi.single f a :) f' i = (A f' *ᵥ x f') i + c f' i + b := by
  obtain rfl | n := eq_or_ne f f'
  · obtain ⟨d, e⟩ := h.int i
    exact ⟨d, (K *ᵥ x f) i + a i, by simpa using h.line e (x f), by simp [e], by simp [add_mulVec]; ring⟩
  · exact ⟨0, 0, by simp [n, n.symm, Sec.const]⟩

end Counts
open Counts

theorem Sheaf.smul_mem_sections (h : IsScalar (τ f) K a g) (m : Φ ∈ F.sections A c) :
    (fun x => g (x f) • Φ x) ∈ F.sections (A + Pi.single f K) (c + Pi.single f a) := fun f' i x => by
  obtain ⟨d, b, p, e, k⟩ := h.axis A c f' i x
  exact Line.cast ((F.flat f' (by simp)).mul p (m f' i x)) e.symm k.symm

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem Sheaf.mem_sections_iff (h : IsScalar (τ f) K a g) (h' : IsScalar (τ f) K a' g') (z : ∀ x, g x ≠ 0 ∨ g' x ≠ 0) :
    Φ ∈ F.sections A c ↔ (fun x => g (x f) • Φ x) ∈ F.sections (A + Pi.single f K) (c + Pi.single f a) ∧
      (fun x => g' (x f) • Φ x) ∈ F.sections (A + Pi.single f K) (c + Pi.single f a') := by
  refine ⟨fun m => ⟨smul_mem_sections h m, smul_mem_sections h' m⟩, fun m f' i x => ?_⟩
  obtain ⟨d, b, p, e, k⟩ := h.axis A c f' i x
  obtain ⟨d', b', p', e', k'⟩ := h'.axis A c f' i x
  exact (F.flat f' (by simp)).of_pencil p p' (fun _ => z _) (Line.cast (m.1 f' i x) e k) (Line.cast (m.2 f' i x) e' k')

instance [HasDim S] [FinMod S M] : FinDim (F.sections A c) := by
  choose y ap _ using fun k : Bool × ι => exists_apart (τ k.1) (Fin ⌊(A k.1 k.2 k.2).re⌋.toNat) Set.countable_empty
  refine .of_map (.funLeft S M fun (p : ∀ k : Bool × ι, Fin ⌊(A k.1 k.2 k.2).re⌋.toNat) f i => y (f, i) (p (f, i))) fun Φ m z => ?_
  suffices ∀ (s : Finset (Bool × ι)) x, (∀ k ∉ s, ∃ j, y k j = x k.1 k.2) → Φ x = 0 from funext fun x => this .univ x (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro x h
    choose p e using fun k => h k (by simp)
    simpa [e] using congrFun z p
  | insert k s _ ih =>
    intro x h
    simpa using congrFun ((F.flat k.1 (by simp)).eq_zero (m k.1 k.2 x) ((ap k).add_const (-x k.1 k.2)) (by simp) fun j => ih _ fun l n => by
      obtain rfl | e := eq_or_ne l k
      · exact ⟨j, by simp⟩
      refine (h l (by simp [e, n])).imp fun j q => ?_
      simp only [Pi.add_apply, Pi.single_apply, ite_apply]
      aesop) 0
