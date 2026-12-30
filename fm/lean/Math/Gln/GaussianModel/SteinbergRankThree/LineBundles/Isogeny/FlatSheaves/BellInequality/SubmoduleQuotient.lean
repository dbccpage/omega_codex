import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open scoped UpperHalfPlane
variable {S M N ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [AddCommGroup N] [Module S N] [Module ℂ N] [Fintype ι]
  {A : Submodule S M} {g : M →ₗ[S] N} {d : ℤ} {c : ℂ} {φ : ℂ → M} {f f' : Bool} {s t : ι → ℤ}

section
variable {τ : ℍ} {Γ : Line S M} {Γ' : Line S N}

def Line.Invariant (Γ : Line S M) (A : Submodule S M) : Prop := ∀ c z, A ≤ A.comap (Γ.T c z)

def Line.IsHom (Γ : Line S M) (Γ' : Line S N) (g : M →ₗ[S] N) : Prop := ∀ ⦃d c φ⦄, φ ∈ Γ d c → (fun z => g (φ z)) ∈ Γ' d c

theorem Line.IsHom.map_T (m : Γ.IsHom Γ' g) (h : IsFlat τ Γ) (k : IsFlat τ Γ') (c z : ℂ) (w : M) : g (Γ.T c z w) = Γ'.T c z (g w) := by
  simpa [h.T_zero] using (k.T_apply (m (h.T_mem c w)) z).symm

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem IsFlat.mem_of_nodes (h : IsFlat τ Γ) (i : Γ.Invariant A) {d : ℕ} {y : Fin d → ℂ} (m : φ ∈ Γ d c) (ap : Apart τ y)
    (k : ∀ j, φ (y j) ∈ A) (z : ℂ) : φ z ∈ A := by
  rw [h.eq_sum_lagrangeBasis m ap (by simp)]
  exact sum_mem fun j _ => A.smul_of_tower_mem _ (i _ _ (k j))

theorem IsFlat.part (h : IsFlat τ Γ) (i : Γ.Invariant A) : IsFlat τ fun d c => (Γ d c).comap (A.subtype.compLeft ℂ) where
  automorphic m p y := Subtype.ext (h.automorphic m p y)
  shift m a := h.shift m a
  mul p m := h.mul p m
  eval c w ap := by
    obtain ⟨φ, ⟨m, e⟩, u⟩ := h.eval c (fun j => (w j).1) ap
    exact ⟨fun z => ⟨φ z, h.mem_of_nodes i m ap (by simp [e]) z⟩, ⟨m, fun j => Subtype.ext (e j)⟩,
      fun ψ p => funext fun z => Subtype.ext (congrFun (u _ ⟨p.1, fun j => congrArg Subtype.val (p.2 j)⟩) z)⟩

theorem IsFlat.quotient (h : IsFlat τ Γ) (i : Γ.Invariant A) : IsFlat τ fun d c => (Γ d c).map (A.mkQ.compLeft ℂ) where
  automorphic := by rintro d c _ ⟨φ, m, rfl⟩ p y; exact congrArg A.mkQ (h.automorphic m p y)
  shift := by rintro d c _ ⟨φ, m, rfl⟩ a; exact ⟨_, h.shift m a, rfl⟩
  mul := by rintro d c d' c' _ g p ⟨φ, m, rfl⟩; exact ⟨_, h.mul p m, rfl⟩
  eval c w ap := by
    obtain ⟨w, rfl⟩ := A.mkQ_surjective.comp_left w
    obtain ⟨φ, ⟨m, e⟩, -⟩ := h.eval c w ap
    refine ⟨_, ⟨⟨φ, m, rfl⟩, by simp [e]⟩, ?_⟩
    rintro _ ⟨⟨ψ, n, rfl⟩, k⟩
    exact funext fun z => (Submodule.Quotient.eq A).2 (h.mem_of_nodes i (sub_mem n m) ap (fun j => by simpa [e, Submodule.Quotient.eq] using k j) z)

end

namespace Sheaf
variable {τ : Bool → ℍ} {F : Sheaf S M ι τ} {G : Sheaf S N ι τ}

def Preserves (F : Sheaf S M ι τ) (A : Submodule S M) : Prop := ∀ f ⦃s⦄, s ≠ 0 → (F.Γ f s).Invariant A

def IsHom (F : Sheaf S M ι τ) (G : Sheaf S N ι τ) (g : M →ₗ[S] N) : Prop := ∀ f ⦃s⦄, s ≠ 0 → (F.Γ f s).IsHom (G.Γ f s) g

theorem IsHom.map_T (m : F.IsHom G g) (n : s ≠ 0) (c z : ℂ) (w : M) : g ((F.Γ f s).T c z w) = (G.Γ f s).T c z (g w) :=
  (m f n).map_T (F.flat f n) (G.flat f n) c z w

theorem Preserves.comap {B : Submodule S N} (i : G.Preserves B) (m : F.IsHom G g) : F.Preserves (B.comap g) :=
  fun f s n c z w h => by simpa [m.map_T n] using i f n c z h

theorem Preserves.sSup {C : Set (Submodule S M)} (i : ∀ A ∈ C, F.Preserves A) : F.Preserves (sSup C) :=
  fun f _ n c z => sSup_le fun A m => (i A m f n c z).trans (Submodule.comap_mono (le_sSup m))

theorem Preserves.hull [HasDim S] (i : F.Preserves A) : F.Preserves (hull A) := fun f _ n c z => hull_le_comap _ (i f n c z)

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

def Preserves.part (i : F.Preserves A) : Sheaf S A ι τ where
  Γ f s d c := (F.Γ f s d c).comap (A.subtype.compLeft ℂ)
  flat f _ n := (F.flat f n).part (i f n)
  scale a b m := F.scale a b m
  exists_plane {f s f' t} k c c' w := by
    obtain ⟨Φ, m, e⟩ := F.exists_plane k c c' w
    refine ⟨fun y z => ⟨Φ y z, ?_⟩, m, Subtype.ext e⟩
    rw [← (F.flat f' k.right).T_apply (m.2 y), ← (F.flat f k.left).T_apply (m.1 0), e]
    exact i f' k.right _ _ (i f k.left _ _ w.2)
  diagonal {_ _ _ _ _ Φ} k m := F.diagonal (Φ := fun y z => Φ y z) k m

def Preserves.quotient (i : F.Preserves A) : Sheaf S (M ⧸ A) ι τ where
  Γ f s d c := (F.Γ f s d c).map (A.mkQ.compLeft ℂ)
  flat f _ n := (F.flat f n).quotient (i f n)
  scale a b := by rintro ⟨φ, m, rfl⟩; exact ⟨_, F.scale a b m, rfl⟩
  exists_plane k c c' w := by
    obtain ⟨w, rfl⟩ := A.mkQ_surjective w
    obtain ⟨Φ, m, rfl⟩ := F.exists_plane k c c' w
    exact ⟨fun y z => A.mkQ (Φ y z), ⟨fun z => ⟨_, m.1 z, rfl⟩, fun y => ⟨_, m.2 y, rfl⟩⟩, rfl⟩
  diagonal {f s t c c' Φ} k m := by
    obtain ⟨w, e⟩ := A.mkQ_surjective (Φ 0 0)
    obtain ⟨Ψ, n, rfl⟩ := F.exists_plane k c c' w
    have a := (F.flat f k.left).quotient (i f k.left)
    have b := (F.flat f k.right).quotient (i f k.right)
    refine ⟨_, F.diagonal k n, funext fun y => ?_⟩
    rw [← b.T_apply (m.2 y), ← a.T_apply (m.1 0), ← e]
    exact ((congrArg _ (a.T_apply ⟨_, n.1 0, rfl⟩ y)).trans (b.T_apply ⟨_, n.2 y, rfl⟩ y)).symm

theorem Preserves.isHom_subtype (i : F.Preserves A) : i.part.IsHom F A.subtype := fun _ _ _ _ _ _ m => m

theorem Preserves.isHom_mkQ (i : F.Preserves A) : F.IsHom i.quotient A.mkQ := fun _ _ _ _ _ _ m => ⟨_, m, rfl⟩

end Sheaf
