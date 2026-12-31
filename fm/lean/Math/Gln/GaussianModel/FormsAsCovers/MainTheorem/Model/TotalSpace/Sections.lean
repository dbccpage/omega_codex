import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Filter
open Grand.Variety (late ev od emb)
open scoped Pointwise

namespace Source
variable {d : ℕ} {W : Source d}

theorem eventually_thin_mono [NeZero d] {ψ a} (m : W.monos.Mono ψ a) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ i in late, W.Thin δ {(-ψ, a i)} := by
  obtain ⟨c, units, -, -, σ⟩ := W.𝓚.exists_sizes W.𝓢 W.dim (NeZero.pos d) (ℚ ∙ ψ).subtype.toAddMonoidHom (W.scalars.scalar · ·.1) (adjoins _)
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  refine (σ.cauchy (Set.finite_singleton (-⟨ψ, Submodule.mem_span_singleton_self ψ⟩, a)) ?_ pos).mono fun i h => ⟨Set.finite_singleton _, ?_⟩
  · rintro _ rfl; change W.monos.Mono (- -ψ) a; rwa [neg_neg]
  simpa only [Set.image_singleton, tiny, units, units_subtype, Submodule.coe_neg] using h

theorem Piece.Narrows.tendsto {A : W.Piece} {t : ℕ → Set W.Term} (h : A.Narrows (.range t)) (mem : ∀ i, ∀ p ∈ t i, p.1 ∈ A.V)
    (thin : ∀ δ > 0, ∀ᶠ i in late, W.Thin δ (t i)) : Tendsto (Powers.term W.x '' t ·) late (A.chart.variety.sections 0) := fun _ u =>
  let ⟨δ, p, k⟩ := h.sections u; (thin δ p).mono fun i => k _ ⟨i, rfl⟩ (mem i)

end Source

namespace Counted
variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P}

theorem eventually_negligible {N : ℕ → Set (Op W.Ω)} (h : ∀ δ > 0, ∀ᶠ i in late, W.𝓚.smallness.TinySet δ (N i)) :
    ∀ᶠ A in W.models, ∀ n, Tendsto (emb _ W.F '' N ·) late ((A.piece n).chart.variety.sections 0) :=
  (W.eventually_narrows (Set.countable_range fun i => (0, ·) '' N i)).mono fun _ k n =>
    ((k n).tendsto (fun _ => Set.forall_mem_image.2 fun _ _ => zero_mem _) fun δ p => (h δ p).mono fun _ => Source.thinFor_zero).congr fun _ => Source.term_zero _

theorem eventually_quot {ψ a} (m : W.monos.Mono ψ a) :
    ∀ᶠ A in W.models, ∀ n, ψ ∈ (A.piece n).V → Tendsto (fun i => {W.x (-ψ) * emb (Op W.Ω) W.F (a i)}) late ((A.piece n).chart.variety.sections 0) :=
  (W.eventually_narrows (Set.countable_range fun i => {(-ψ, a i)})).mono fun _ k n i =>
    ((k n).tendsto (by rintro _ _ rfl; exact neg_mem i) fun _ => Source.eventually_thin_mono m).congr fun _ => Set.image_singleton (f := Powers.term W.x)

namespace Atlas
variable {A : W.Atlas} (Y : A.model.Over)

def lim : (ℕ → W.F) →+* Y.Ring := (Pi.constRingHom ..).comp ((UltraPower.map late Y.change.hom).toRingHom.comp (UltraPower.mk late))

def matrix (a : ℕ → Op W.Ω) : Y.Ring := lim Y (emb _ _ ∘ a)

theorem lim_mem {n Q} (q : IsPolytope Q) {s : ℕ → W.F} (m : UltraPower.mk late s ∈ (A.piece n).chart.variety.𝒜 Q) : lim Y s ∈ Y.all.sec (Q ∘ A.model.val n) :=
  Y.mem_of_chart q (((A.piece n).chart.change Y.change).mem (A.piece n).chart.axioms m)

theorem x_mem {n ψ} (m : ψ ∈ (A.piece n).V) : (lim Y fun _ => W.x ψ) ∈ Y.all.sec (W.val · ψ) :=
  lim_mem Y (Q := fun G : Val (A.piece n).V => G ⟨ψ, m⟩) (by fun_prop) ((A.piece n).x ⟨ψ, m⟩ ▸ (A.piece n).chart.variety.unit_mem fun _ => le_rfl)

end Atlas

theorem eventually_matrix_mem {ψ a} (m : W.monos.Mono ψ a) : ∀ᶠ A in W.models, ∀ Y : A.model.Over, Atlas.matrix Y a ∈ Y.all.sec (W.val · ψ) := by
  filter_upwards [eventually_quot m, W.eventually_mem ψ] with A h k Y
  obtain ⟨n, i⟩ := k.exists
  let X := (A.piece n).chart.variety
  have := X.𝒜_mono (add_zero _).le (X.mul_mem (X.unit_mem (φ := ⟨ψ, i⟩) fun _ => le_rfl) (X.mk_mem_iff.2 (h n i)))
  refine Atlas.lim_mem Y (Q := fun G : Val (A.piece n).V => G ⟨ψ, i⟩) (by fun_prop) (Set.mem_of_eq_of_mem (.trans (congrArg _ (funext fun j => ?_)) (map_mul ..)) this)
  change _ = (A.piece n).chart.x _ * _
  simp [Source.Piece.x, ← mul_assoc, ← AddChar.map_add_eq_mul]

end Counted
end FormsAsCovers.Summit
