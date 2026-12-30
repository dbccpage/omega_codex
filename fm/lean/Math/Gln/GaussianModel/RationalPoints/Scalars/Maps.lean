import Gln.GaussianModel.RationalPoints.Scalars.Basic
import Gln.GaussianModel.Foundations.Classes.LinearEmbeddings

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points
variable {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {L L' L'' : Lin}
  [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] [Module k L''.M] [Linear k L'']

variable (L) in
def Points.entries (f : Matrix κ ι k) : L.Sub (ι ⊕ ι × κ) :=
  inter fun p : ι × κ => (scalar L (f p.2 p.1)).comap (.pull (Sum.map (fun _ => p.1) fun _ => p))

theorem Points.mem_entries {f : Matrix κ ι k} {x} : x ∈ entries L f ↔ ∀ i a, x (.inr (i, a)) = f a i • x (.inl i) := by simp [entries]

private theorem sum_entries {f : Matrix κ ι k} {x} (h : x ∈ entries L f) : ((Mat.sumFst ι).comp .snd).app x = act f (Mat.fst.app x) := by
  have := Fintype.ofFinite ι
  simp [act_eq, mem_entries.1 h]

private theorem exists_entries (f : Matrix κ ι k) (x : ι → L.M) : ∃ y ∈ entries L f, Mat.fst.app y = x :=
  ⟨Sum.elim x fun p => f p.2 p.1 • x p.1, by simp [mem_entries], by simp⟩

theorem Lin.Sub.scalarMap_eq_map_entries (f : Matrix κ ι k) (X : L.Sub ι) : X.scalarMap₂ f = (entries L f ⊓ X.comap .fst).map ((Mat.sumFst ι).comp .snd) := by
  refine ext fun y => ⟨?_, fun ⟨x, h, e⟩ => ⟨_, h.2, (sum_entries h.1).symm.trans e⟩⟩
  rintro ⟨x, m, rfl⟩
  obtain ⟨x, h, rfl⟩ := exists_entries f x
  exact ⟨x, ⟨h, m⟩, sum_entries h⟩

theorem Lin.Sub.scalarComap_eq_entries (f : Matrix κ ι k) (Y : L.Sub κ) : Y.scalarComap f = (entries L f ⊓ Y.comap ((Mat.sumFst ι).comp .snd)).map .fst := by
  refine ext fun x => ⟨fun m => ?_, ?_⟩
  · obtain ⟨x, h, rfl⟩ := exists_entries f x
    exact ⟨x, ⟨h, mem_comap.2 (sum_entries h ▸ m)⟩, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact mem_scalarComap.2 (sum_entries h.1 ▸ h.2)

namespace Class
variable (P Q : Class L) [P.HasScalars k] {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] (A : ∀ g, L.Sub (σ g))

instance [Q.HasScalars k] : (P ⊓ Q).HasScalars k := ⟨fun a => ⟨P.scalar a, Q.scalar a⟩⟩
instance : (P ⊔ Q).HasScalars k := .mono ‹_› le_sup_left
instance {I : Sort*} (P : I → Class L) [∀ i, (P i).HasScalars k] : (⨅ i, P i).HasScalars k := ⟨fun a => iInf_apply.2 fun i => (P i).scalar a⟩
instance : (P.adjoin A).HasScalars k := .mono ‹_› (P.le_adjoin A)
instance [Ranked L] : P.closure.HasScalars k := .mono ‹_› P.le_closure
instance [Ranked L] : (P.span A).HasScalars k := .mono ‹_› (P.le_span A)
instance (φ : Hom L' L) [φ.KeepsScalars k] : (P.preimage φ).HasScalars k := ⟨fun a => by simpa using P.scalar a⟩
instance (φ : Hom L L') [φ.KeepsScalars k] : (P.image φ).HasScalars k := ⟨fun a => ⟨_, P.scalar a, by simp⟩⟩

variable {f : Matrix κ ι k}

protected theorem entries (e : ∀ a i, Q (scalar L (f a i))) : Q (entries L f) := Q.inter fun _ => Q.comap (e ..)
theorem scalarMap_of_entries (e : ∀ a i, Q (scalar L (f a i))) {X} (h : Q X) : Q (X.scalarMap₂ f) := by have := Q.entries e; rw [scalarMap_eq_map_entries]; in_class
theorem kcomap_of_entries (e : ∀ a i, Q (scalar L (f a i))) {X} (h : Q X) : Q (X.scalarComap f) := by have := Q.entries e; rw [scalarComap_eq_entries]; in_class

end Class

instance (ψ : Lax L' L'') (φ : Lax L L') [ψ.KeepsScalars k] [φ.KeepsScalars k] : (ψ.comp φ).KeepsScalars k := ⟨fun h => ψ.le_scalarComap (φ.le_scalarComap h)⟩
instance (ψ : Hom L' L'') (φ : Hom L L') [ψ.KeepsScalars k] [φ.KeepsScalars k] : (ψ.comp φ).KeepsScalars k := ⟨fun h => ψ.le_scalarComap (φ.le_scalarComap h)⟩
instance : (Hom.id L).KeepsScalars k := ⟨id⟩

theorem Lax.keepsScalars_of_scalarMap_le (φ : Lax L L')
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (X : L.Sub ι), (φ X).scalarMap₂ f ≤ φ (X.scalarMap₂ f)) : φ.KeepsScalars k :=
  ⟨fun l => scalarMap_le_iff_le_scalarComap.1 ((h ..).trans (φ.mono (scalarMap_le_iff_le_scalarComap.2 l)))⟩

theorem Lax.keepsScalars_of_entries (φ : Lax L L') (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) (X : L.Sub ι),
    entries L' f ⊓ (φ X).comap .fst ≤ φ (entries L f ⊓ X.comap .fst)) : φ.KeepsScalars k :=
  φ.keepsScalars_of_scalarMap_le fun f X => by rw [scalarMap_eq_map_entries, scalarMap_eq_map_entries]; exact (map_mono _ (h f X)).trans (φ.map_le ..)

theorem Lax.keepsScalars_of_comp (χ : Lax L' L'') (φ : Hom L L') (ψ : Lax L L'') [φ.KeepsScalars k] [ψ.KeepsScalars k] (s : φ.Surjective)
    (e : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), χ (φ X) = ψ X) : χ.KeepsScalars k :=
  χ.keepsScalars_of_scalarMap_le fun f X => by obtain ⟨X, rfl⟩ := s X; rw [← φ.map_scalarMap, e, e]; exact ψ.scalarMap_map_le ..

@[simp] theorem Hom.onMap_ofScalar (φ : Hom L L') [φ.KeepsScalars k] (a : k) : φ.onMap (.ofScalar a) = .ofScalar a :=
  Lin.Map.graph_injective (by rw [← φ.map_graph, Lin.Map.graph_ofScalar]; simp)

section
variable [Ranked L] [Ranked L'] [Ranked L'']

instance (ψ : Emb L' L'') (φ : Emb L L') [ψ.KeepsScalars k] [φ.KeepsScalars k] : (ψ.comp φ).KeepsScalars k := ⟨fun h => ψ.le_scalarComap (φ.le_scalarComap h)⟩
instance : (Emb.id L).KeepsScalars k := ⟨id⟩
instance (φ : Emb L L') [h : φ.KeepsScalars k] : φ.toSpec.KeepsScalars k := h

theorem rk_entries_inf (f : Matrix κ ι k) (X : L.Sub ι) : rk (entries L f ⊓ X.comap .fst) = rk X := by
  rw [← rk_map_eq (f := .fst), map_inf_comap, inf_eq_right.2 fun x _ => exists_entries f x]
  intro x h z
  simp_all [funext_iff, mem_entries]

theorem Spec.keepsScalars (φ : Spec L L') (h : ∀ a : k, φ (scalar L a) = scalar L' a) : φ.KeepsScalars k :=
  φ.keepsScalars_of_entries fun f X => (eq_of_le_of_rk_le (le_inf (fun x m => mem_inter.2 fun p =>
    h _ ▸ φ.le_comap (fun y m => mem_inter.1 (mem_inf.1 m).1 p) m) (φ.le_comap inf_le_right)) (by simp [rk_entries_inf])).ge

end

namespace PHom
variable {P : Class L} (φ : PHom P L') {f : Matrix κ ι k} {X : L.Sub ι} {Y : L.Sub κ}

def Keeps (a : k) : Prop := P (scalar L a) ∧ φ (scalar L a) = scalar L' a

theorem map_entries (e : ∀ a i, φ.Keeps (f a i)) : φ (entries L f) = entries L' f := by
  rw [entries, φ.map_inter fun _ => P.comap (e ..).1]; simp only [φ.map_comap _ (e ..).1, (e _ _).2, entries]

theorem map_scalarMap_of_entries (e : ∀ a i, φ.Keeps (f a i)) (h : P X) : φ (X.scalarMap₂ f) = (φ X).scalarMap₂ f := by
  have := P.entries fun a i => (e a i).1
  simp (disch := in_class) only [scalarMap_eq_map_entries, map_map, map_inf, map_comap, φ.map_entries e]

theorem map_kcomap_of_entries (e : ∀ a i, φ.Keeps (f a i)) (h : P Y) : φ (Y.scalarComap f) = (φ Y).scalarComap f := by
  have := P.entries fun a i => (e a i).1
  simp (disch := in_class) only [scalarComap_eq_entries, map_map, map_inf, map_comap, φ.map_entries e]

variable (k) in
class KeepsScalars : Prop where
  keeps (a : k) : φ.Keeps a

theorem KeepsScalars.hasScalars (h : φ.KeepsScalars k) : P.HasScalars k := ⟨fun a => (h.keeps a).1⟩

theorem keepsScalars_of_fixed (φ : PHom P L) (C : Class L) [C.HasScalars k] (l : C ≤ P) (h : ∀ G : L.Sub (Unit ⊕ Unit), C G → φ G = G) :
    φ.KeepsScalars k := ⟨fun a => ⟨l (C.scalar a), h _ (C.scalar a)⟩⟩

instance (φ : Hom L L') [φ.KeepsScalars k] [P.HasScalars k] : (φ.toPHom P).KeepsScalars k := ⟨fun a => ⟨P.scalar a, φ.map_scalar a⟩⟩
instance [Ranked L] [Ranked L'] (φ : Emb L L') [φ.KeepsScalars k] [P.HasScalars k] : (φ.toPartialRankEmbedding P).KeepsScalars k :=
  ⟨fun a => ⟨P.scalar a, φ.map_scalar a⟩⟩
instance [P.HasScalars k] : (PHom.id P).KeepsScalars k := ⟨fun a => ⟨P.scalar a, rfl⟩⟩

variable [φ.KeepsScalars k]

@[simp] theorem map_scalar (a : k) : φ (scalar L a) = scalar L' a := (KeepsScalars.keeps a).2
@[simp] theorem map_scalarMap_of_class (f : Matrix κ ι k) (h : P X) : φ (X.scalarMap₂ f) = (φ X).scalarMap₂ f := φ.map_scalarMap_of_entries (fun _ _ => KeepsScalars.keeps _) h
@[simp] theorem map_kcomap (f : Matrix κ ι k) (h : P Y) : φ (Y.scalarComap f) = (φ Y).scalarComap f := φ.map_kcomap_of_entries (fun _ _ => KeepsScalars.keeps _) h

instance : φ.range.HasScalars k := ⟨fun a => ⟨_, KeepsScalars.keeps (φ := φ) a⟩⟩
instance {Q : Class L} [Q.HasScalars k] (l : Q ≤ P) : (φ.restrict l).KeepsScalars k := ⟨fun a => ⟨Q.scalar a, φ.map_scalar a⟩⟩
instance {Q : Class L'} (ψ : PHom Q L'') [ψ.KeepsScalars k] (m) : (ψ.comp φ m).KeepsScalars k := ⟨fun a => ⟨(KeepsScalars.keeps (φ := φ) a).1, by simp⟩⟩

end PHom

namespace PartialRankEmbedding
variable [Ranked L] [Ranked L'] [Ranked L''] {P : Class L} (φ : PartialRankEmbedding P L') [h : φ.KeepsScalars k]

instance : φ.symm.KeepsScalars k := ⟨fun a => ⟨φ.range.scalar a, by rw [← φ.map_scalar, symm_apply_apply _ (h.keeps a).1]⟩⟩
instance {Q : Class L} [Q.HasScalars k] (l : Q ≤ P) : (φ.restrict l).KeepsScalars k := ⟨fun a => ⟨Q.scalar a, φ.map_scalar a⟩⟩
instance {Q : Class L'} (ψ : PartialRankEmbedding Q L'') [ψ.KeepsScalars k] (m) : (ψ.comp φ m).KeepsScalars k := ⟨fun a => ⟨(h.keeps a).1, by simp⟩⟩
instance (ψ : Emb L' L'') [ψ.KeepsScalars k] : (ψ.compPEmb φ).KeepsScalars k := ⟨fun a => ⟨(h.keeps a).1, by simp⟩⟩

end PartialRankEmbedding
end GaussianFoundations
