import Gln.GaussianModel.RationalPoints.Elliptic.Point
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks

noncomputable section
namespace GaussianFoundations.Points.VPoint
variable {k : Type} [Field k] {ι κ μ ν X Y V : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] [AddCommGroup V] [Module k V]
  {P : VPoint X V} {Q : VPoint Y V} {B : Submodule k (μ → V)}

theorem Commute.symm (h : P.Commute Q) : Q.Commute P := ⟨h.right, h.left⟩

theorem Flat.reindex (h : P.Flat B) (e : μ ≃ ν) {B' : Submodule k (ν → V)} (q : ∀ x, x ∈ B' ↔ (fun i => x (e i)) ∈ B) : P.Flat B' := by
  intro ι κ _ _ f E F b b' i y m
  simp only [mem_tensor, q] at m ⊢
  obtain ⟨x, hx, r⟩ := h f b b' i (fun a => y (a.1, e a.2)) (by simp [m])
  exact ⟨fun a => x (a.1, e.symm a.2), by simp [mem_tensor.1 hx], by simp [r]⟩

variable [Ground k]

protected theorem Flat.tensor (h : P.Flat B) {G : X → Submodule k (ι → k)} (c : Subbundle G) : P.Flat (tensor B (P G)) := by
  intro α β _ _ f E F b b' i y m
  have e p : (tensor (E p) (G p)).map (actₗ k (kroneckerOneRight ι f)) = tensor (F p) (G p) := by
    have := Fintype.ofFinite α
    have e (v : α → k) (w : ι → k) : act (kroneckerOneRight ι f) (fun i => v i.1 * w i.2) = fun i => act f v i.1 * w i.2 := by
      rw [act_kroneckerOneRight]; simp [act_apply, Finset.sum_mul, mul_assoc]
    rw [le_antisymm_iff, Submodule.map_le_iff_le_comap, tensor_le, tensor_le, ← i]
    refine ⟨fun v hv w hw => ?_, ?_⟩
    · rw [Submodule.mem_comap, actₗ_apply, e]; exact mul_mem_tensor ⟨v, hv, rfl⟩ hw
    · rintro _ ⟨v, hv, rfl⟩ w hw; exact ⟨_, mul_mem_tensor hv hw, e v w⟩
  simp only [mem_tensor, Prod.forall] at m
  obtain ⟨x, hx, r⟩ := h _ (b.tensor c) (b'.tensor c) e (fun a => y (a.1.1, a.2, a.1.2)) (by simp [P.tensor_eq b' c, m])
  simp only [P.tensor_eq b c, mem_tensor, Prod.forall, act_kroneckerOneRight] at hx r
  exact ⟨fun a => x ((a.1, a.2.2), a.2.1), by simp [hx], by simp [r]⟩

def _root_.GaussianFoundations.Points.PrePoint.twist (P : PrePoint X V) (B : Submodule k (μ → V)) : PrePoint X (μ → V) where
  base := .pi .univ (fun _ => P.base) ⊓ B
  pull E := (tensor (P E) B).comap (.pi fun i => LinearMap.proj i.2 ∘ₗ LinearMap.proj (φ := fun _ => μ → V) i.1)
  junk n := by rw [P.junk n, eq_bot_iff]; intro x; simp +contextual [funext_iff]
  mem_top := by simp [forall_and, forall_comm (α := μ)]
  bot := by intros; rw [eq_bot_iff]; intro x; simp +contextual [funext_iff]
  maps {ι _} _ _ f E F b b' l x m := by
    have := Fintype.ofFinite ι
    simp at m ⊢
    exact ⟨fun a => by simpa [act_eq] using P.maps f b b' l (m.1 a), fun a => act_apply f x a ▸ B.sum_smul_mem _ fun i _ => m.2 i⟩
  inter {ι _} _ _ f E G F b b' c e x m m' := by
    have := Fintype.ofFinite ι
    simp at m m' ⊢
    exact ⟨fun a => P.inter f b b' c e (m.1 a) (by simpa [act_eq] using m'.1 a), m.2⟩

@[simp] theorem _root_.GaussianFoundations.Points.PrePoint.mem_twist (P : PrePoint X V) {E : X → Submodule k (ι → k)} {x} :
    x ∈ P.twist B E ↔ (∀ a, (x · a) ∈ P E) ∧ ∀ i, x i ∈ B := mem_tensor

def Flat.point (h : P.Flat B) : VPoint X (μ → V) where
  toPrePoint := P.twist B
  onto {ι _} _ _ f E F b b' e y m := by
    have := Fintype.ofFinite ι
    obtain ⟨x, hx, r⟩ := h f b b' e _ m
    exact ⟨fun i a => x (i, a), hx, by ext a b; simpa [act_eq] using r a b⟩

@[simp] theorem Flat.mem_point (h : P.Flat B) {E : X → Submodule k (ι → k)} {x} : x ∈ h.point E ↔ (∀ a, (x · a) ∈ P E) ∧ ∀ i, x i ∈ B := mem_tensor

end GaussianFoundations.Points.VPoint
