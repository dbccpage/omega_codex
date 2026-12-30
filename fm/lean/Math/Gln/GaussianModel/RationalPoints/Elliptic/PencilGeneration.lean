import Gln.GaussianModel.RationalPoints.Elliptic.Point
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExtensionToPoint
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.PositiveExponents

noncomputable section
namespace GaussianFoundations.Points
open Variety
variable {k : Type} [Field k] [Ground k] {X V : Type} [Variety k X] [AddCommGroup V] [Module k V]

def pencilSection (j : Idx X) (a : Fin 2) : X → k := fun p => pen (proj p j) a

variable (X V) in
structure Graded where
  N : (Idx X →₀ ℕ) → Submodule k ((X → k) →ₗ[k] V)
  null {d} {φ : (X → k) →ₗ[k] V} : (∀ f, IsForm d f → φ f = 0) → φ ∈ N d
  mul {d e g φ} : IsForm e g → φ ∈ N (d + e) → φ ∘ₗ .mulLeft k g ∈ N d
  left (j m) {d u} : u ∈ N (d + .single j m) → (∀ a f, IsForm d f → u (pencilSection j a ^ m * f) = 0) → ∀ f, IsForm (d + .single j m) f → u f = 0
  middle (j) {d a b} : a ∈ N (d + .single j 1) → b ∈ N (d + .single j 1) → (∀ f, IsForm d f → a (pencilSection j 1 * f) = b (pencilSection j 0 * f)) →
    ∃ u ∈ N (d + .single j 1 + .single j 1), ∀ f, IsForm (d + .single j 1) f → a f = u (pencilSection j 0 * f) ∧ b f = u (pencilSection j 1 * f)
  right (j) {d φ} : φ ∈ N d → ∃ a ∈ N (d + .single j 1), ∃ b ∈ N (d + .single j 1), ∀ f, IsForm d f → φ f = a (pencilSection j 0 * f) + b (pencilSection j 1 * f)

def Graded.Gives (F : Graded X V) (P : VPoint X V) : Prop :=
  ∀ ⦃ι α : Type⦄ [Finite ι] [Fintype α] ⦃E : X → Submodule k (ι → k)⦄ ⦃d⦄ ⦃u : α → X → ι → k⦄, Subbundle E → (∀ b i, IsForm d (u b · i)) →
    (∀ p, E p = .span k (.range (u · p))) → ∀ x, x ∈ P E ↔ ∃ φ : α → (X → k) →ₗ[k] V, (∀ b, φ b ∈ F.N d) ∧ ∀ i, x i = ∑ b, φ b (u b · i)

theorem Graded.exists_point [Subsingleton (Idx X)] (F : Graded X V) : ∃ P, F.Gives P := by
  open Pencils in
  let G : Mod X (Dual X V) := ⟨fun d => (F.N d).toAddSubgroup, Pencils.null V, F.mul, smul_null⟩
  have x : G.Exact := fun j => by
    refine ⟨.pen j 0, .pen j 1, fun d u m s t => F.left j 1 m ?_, fun d a b ha hb z => ?_, fun d v m => ?_⟩
    · simp only [pow_one]; exact Fin.forall_fin_two.2 ⟨s, t⟩
    · obtain ⟨u, m, e⟩ := F.middle j ha hb fun f h => sub_eq_zero.1 (z f h)
      exact ⟨u, m, fun f h => sub_eq_zero.2 (e f h).1, fun f h => sub_eq_zero.2 (e f h).2⟩
    · obtain ⟨a, ha, b, hb, e⟩ := F.right j m
      exact ⟨b, hb, -a, neg_mem ha, fun f h => sub_eq_zero.2 (((e f h).trans (add_comm ..)).trans (sub_neg_eq_add ..).symm)⟩
  obtain ⟨P, h⟩ := G.exists_point x (z := rfl) <| .of_forall fun m => by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Idx X)
    · obtain rfl := Subsingleton.elim m 0
      exact ⟨_, _, _, G, .id, x, ⟨by simp, by simp⟩, fun _ v h => ⟨v, by simpa⟩, by simp⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = .single j n := ⟨m j, by ext l; simp [Subsingleton.elim l j]⟩
    have q := (x j).pow n
    rw [Finsupp.smul_single_one] at q
    exact ⟨_, _, _, q.exists_shift x fun d u m s t => F.left j n m (Fin.forall_fin_two.2 ⟨s, t⟩)⟩
  refine ⟨P, fun ι α _ _ E d u b hu e x => ?_⟩
  have := Fintype.ofFinite ι
  obtain rfl : E = fun p => (Matrix.of fun i b => u b p i).mulVecLin.range := funext fun p => (e p).trans (Matrix.range_mulVecLin _).symm
  rw [h (A := fun p => .of fun i b => u b p i) ⟨fun i b => hu b i, b.rank_eq⟩, Mod.mem_image']
  exact exists_congr fun φ => .and .rfl (eq_comm.trans funext_iff)

end GaussianFoundations.Points
