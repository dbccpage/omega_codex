import Gln.GaussianModel.Foundations.Galois.Action
import Gln.GaussianModel.Foundations.Defs.FactorExchange
import Gln.GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub
variable {K L : Lin} {ι : Type} [Finite ι]

def turn (Θ : L.Sub (Unit ⊕ Unit)) (X : L.Sub ι) : L.Sub ι := pack (packAlong ι Θ) (X.left Unit)

@[simp] theorem map_turn (φ : Hom K L) (Θ) (X : K.Sub ι) : φ (turn Θ X) = turn (φ Θ) (φ X) := by simp [turn]

theorem mem_turn {Θ} {X : L.Sub ι} {y} : y ∈ turn Θ X ↔ ∃ x ∈ X, ∀ i, Sum.elim (fun _ => x i) (fun _ => y i) ∈ Θ := by
  simp only [turn, mem_pack, mem_packAlong, mem_left]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, h (), e⟩, fun ⟨x, h, e⟩ => ⟨fun p => x p.1, fun _ => h, e⟩⟩

namespace SubField
variable [Sited K] [Sited L] {k k' F F' : SubField L}

def HasPackings (k : SubField L) : Prop := ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ

def Swaps (k F : SubField L) : Prop :=
  ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ∀ ε > 0,
    ∃ Θ : L.Sub (Unit ⊕ Unit), k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ dist (turn Θ X) (perm g X) < ε

structure Rich (F : SubField L) : Prop where
  packings : F.HasPackings
  swaps : F.Swaps F

theorem HasPackings.mono (h : k.HasPackings) (l : k ≤ k') : k'.HasPackings := fun ι _ _ => (h ι).imp fun _ m => ⟨m.1, l m.2⟩

theorem Swaps.mono (h : k.Swaps F) (l : k ≤ k') (l' : F' ≤ F) : k'.Swaps F' :=
  fun g R c f _ _ _ x ε p => (h g R c f (l' x) ε p).imp fun _ m => ⟨l m.1, m.2⟩

theorem Swaps.of_hasSwaps (h : k.toClass.HasSwaps) : k.Swaps F := by
  intro g R c f ι _ X _ ε p
  obtain ⟨θ, Θ, Y, m, o, e, y, d⟩ := h g R c f X ε p
  refine ⟨Θ, m, o, ⟨⟨⊤, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact Lin.Sub.ext fun x => iff_of_true ⟨Sum.elim x fun _ => θ (x ()), (e _).2 rfl, by simp⟩ (by simp)
  · exact top_unique fun x _ => ⟨Sum.elim (fun _ => θ.symm (x ())) x, (e _).2 (by simp), by simp⟩
  · refine bot_unique fun x => ?_
    simp +contextual [e, funext_iff, Unique.forall_iff]
  · refine bot_unique fun x => ?_
    simp +contextual [e, funext_iff, Unique.forall_iff]
  · convert d; ext z
    simp only [mem_turn, e, Sum.elim_inr, Sum.elim_inl]
    exact ⟨fun ⟨x, h, q⟩ => funext q ▸ (y x).1 h, fun h => ⟨fun i => θ.symm (z i), by simpa [y] using h, by simp⟩⟩

theorem Rich.of_hasSwaps (p : k.HasPackings) (h : k.toClass.HasSwaps) (l : k ≤ F) : F.Rich :=
  ⟨p.mono l, (Swaps.of_hasSwaps h).mono l le_rfl⟩

variable [Complete L] (σ : SitedFieldEmbedding L K)

theorem HasPackings.image (h : k.HasPackings) : (k.image σ).HasPackings :=
  fun ι _ _ => let ⟨Φ, p, m⟩ := h ι; ⟨σ Φ, p.hom σ.toHom, Φ, m, rfl⟩

theorem Swaps.image (h : k.Swaps F) : (k.image σ).Swaps (F.image σ) := by
  rintro g R c f ι _ _ ⟨X, x, rfl⟩ ε p
  obtain ⟨Θ, m, o, q, d⟩ := h g R c f x ε p
  exact ⟨σ Θ, ⟨Θ, m, rfl⟩, σ.on o, q.hom σ.toHom, by rwa [← map_turn, ← σ.map_perm, σ.dist_eq]⟩

theorem Rich.image (h : F.Rich) : (F.image σ).Rich := ⟨h.1.image σ, h.2.image σ⟩

omit [Complete L] in
theorem isPacking_of_emb {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking (σ Φ)) : IsPacking Φ :=
  ⟨⟨packBase Φ, σ.eq_iff.1 (by simpa using h.packs.map_fst)⟩, σ.eq_iff.1 (by simpa using h.target),
    σ.eq_iff.1 (by simpa using h.functional), σ.eq_iff.1 (by simpa using h.injective)⟩

theorem HasPackings.of_image (h : (k.image σ).HasPackings) : k.HasPackings := fun ι _ _ => by
  obtain ⟨_, p, Φ, m, rfl⟩ := h ι; exact ⟨Φ, isPacking_of_emb σ p, m⟩

theorem Swaps.of_image (h : (k.image σ).Swaps (F.image σ)) : k.Swaps F := by
  intro g R c f ι _ X x ε p
  obtain ⟨_, ⟨Θ, m, rfl⟩, o, q, d⟩ := h g R c f ⟨X, x, rfl⟩ ε p
  exact ⟨Θ, m, σ.on_iff.1 o, isPacking_of_emb σ q, by rwa [← map_turn, ← σ.map_perm, σ.dist_eq] at d⟩

theorem Rich.of_image (h : (F.image σ).Rich) : F.Rich := ⟨h.1.of_image σ, h.2.of_image σ⟩

end SubField
end GaussianFoundations.Galois
