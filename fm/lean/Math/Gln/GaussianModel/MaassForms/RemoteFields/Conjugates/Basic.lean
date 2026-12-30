import Gln.GaussianModel.MaassForms.RemoteFields.Conjugates.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Constants
variable {K F E Ω : Lin} [Tensor K] [Tensor F] [Tensor E] [Tensor Ω] {f : SitedFieldEmbedding K F}

theorem exists_imitation (h : FlatExt f) {R : Set Site} (c : R.Countable) (r : R.Infinite) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)), Nonempty (Imitation f (udiag 𝒰 K) R) := by
  obtain ⟨I, 𝒰, u, K', _, _, Λ, _, ⟨φ⟩⟩ := h.exists_imitation c r
  let σ := Λ.fEmb (FieldUltraproduct.ultra 𝒰 fun _ => K) fun _ => .id K
  exact ⟨I, 𝒰, u, ⟨σ.compPEmb φ.toPartialRankEmbedding, c, fun x g => (congrArg (σ ·) (φ.map_perm x g)).trans (σ.map_perm ..),
    fun x => (congrArg (σ ·) (φ.const x)).trans (Λ.fEmb_lim _ _ (by simp))⟩⟩

variable [Complete K] [Complete F] [Complete E] [Complete Ω]

theorem isRich_of_isClosure {k N : SubField Ω} (h : IsClosure k N) (r : k.Rich) : IsRich N.lin := (h.1.rich_of_intermediate r h.1.le le_rfl).isRich_lin

theorem isClosure_lin {k N : SubField Ω} (h : IsClosure k N) (r : k.Rich) : IsClosure (⊤ : SubField N.lin) ⊤ :=
  .of_image (j := N.incl) (by rw [← SitedFieldEmbedding.range, N.range_incl]; exact h.self r) (isRich_of_isClosure h r).out

theorem separablyClosed (h : IsClosure (⊤ : SubField K) ⊤) : SeparablyClosed K :=
  fun M g _ _ _ => M.j.range_apply.1 (h.2 _ M.j ⊤ g.top trivial)

variable [IsRich E]

theorem exists_over (j : SitedFieldEmbedding E Ω) : ∃ (M : Over E) (σ : SitedFieldEmbedding M.Ω Ω), σ.comp M.j = j ∧ σ.range = old j.range :=
  let ⟨M, σ, e, r, s⟩ := exists_extension_hasNoNewConstants IsRich.out j
  have : IsRich M.Ω := ⟨s.rich IsRich.out⟩
  ⟨⟨M.Ω, M.j⟩, σ, e, r⟩

omit [IsRich E] in
theorem range_le_exchangeable_of_sameConstants (s : HasNoNewConstants f) {τ : SitedFieldEmbedding F Ω} {j : SitedFieldEmbedding E Ω} {e : SitedFieldEmbedding K E} (h : τ.comp f = j.comp e) : τ.range ≤ old j.range :=
  (s.range_le_of_hasNoNewConstants τ).trans (auxiliary_comparison (h ▸ (SitedFieldEmbedding.range_le _).2 fun _ _ X => le_baseConstantPart (j.range_self (e X))))

omit [IsRich E] in
theorem Over.exists_lift (M : Over E) {σ : SitedFieldEmbedding M.Ω Ω} (r : σ.range = old (σ.comp M.j).range) (s : HasNoNewConstants f) {τ : SitedFieldEmbedding F Ω} (e : SitedFieldEmbedding K E)
    (h : τ.comp f = (σ.comp M.j).comp e) : ∃ τ' : SitedFieldEmbedding F M.Ω, σ.comp τ' = τ ∧ τ'.comp f = M.j.comp e := by
  obtain ⟨τ, rfl⟩ := exists_fEmb_lift σ τ fun _ _ X => σ.range_apply.1 (r.ge (range_le_exchangeable_of_sameConstants s h (τ.range_self X)))
  exact ⟨τ, rfl, SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 (fEmb_congr h X)⟩

theorem exists_amalgam (h : FlatExt f) (s : HasNoNewConstants f) (e : SitedFieldEmbedding K E) :
    ∃ (M : Over E) (τ : SitedFieldEmbedding F M.Ω), τ.comp f = M.j.comp e ∧ FlatExt M.j ∧ HasNoNewConstants M.j :=
  let ⟨M, τ, c, h, s⟩ := Extension.IsFlat.amalgam (E := ⟨F, f⟩) ⟨h, s⟩ e IsRich.out
  have : IsRich M.Ω := ⟨s.rich IsRich.out⟩
  ⟨⟨M.Ω, M.j⟩, τ, c, h, s⟩

end Maass.Remote
