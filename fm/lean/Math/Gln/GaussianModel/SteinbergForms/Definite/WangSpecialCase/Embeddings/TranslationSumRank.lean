import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.Pairing
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.LaminationComparison
import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Parameters

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter MeasureTheory Minors Descent Cyc

def whole (G : DimGroup) : OpenHom G G := ⟨.id G, .id, rfl, Measure.comap_id _⟩

theorem exists_whole {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (S : SteinbergForms.Variety Ω G P) :
    ∃ (n : _) (e : ((whole G).variety S n).Ext S), e.emb = .id Ω := by
  have := (S.exists_frame Width.pos_one).nonempty
  have push (ψ) : (whole G).push ψ = ψ := Cell.ext fun _ _ => (whole G).apply_mem_push
  obtain ⟨r, h⟩ := ((whole G).frame_injective (Ω := Ω) (P := P)).hasLeftInverse
  refine ⟨fun g _ => ⟨g, rfl⟩, ⟨.id Ω, ⟨(whole G).pt, fun _ _ => rfl⟩, r, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  iterate 7 (rintro _ ⟨T, m, rfl⟩; rw [h]; rotate_left)
  · rintro _ _ ⟨T, m, rfl⟩ ⟨U, k, rfl⟩ d ψ; rw [h, h, OpenHom.frame_D, push]; rfl
  exacts [m, rfl, rfl, fun g => by rw [OpenHom.frame_translate, h]; rfl, fun g => h (T.move g), rfl, fun _ ψ => congrArg (T.K _) (push ψ).symm]

variable [Datum] {e : LeafGroup → ℝ} {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : SteinbergForms.Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} {τ : SteinbergForms.Model.IsLimitOfLamination 𝓜 𝔊 X}
  {H J : Type} [Group H] [TopologicalSpace H] [Fintype J] {φ : H →* 𝔰.Sym} {u : J → H} {t : J → 𝔾} {r R : ℕ} {c : Equiv.Perm (Fin (r + 1)) → ℝ}

theorem rank_le (apt : IsApt C X) (int : Integrable e) {B : Basis 𝓜 e} {ρ} (rep : B.Represents φ ρ) (one : ∀ i, (φ (u i)).1.1.2 = 1)
    (moves : ∀ i, Moves τ (φ (u i)) (t i)) (acts : Count.Acts (R + 1) c) (h : Adically X (translates τ.hom t e) (crossing c)) : (∑ i, ρ (u i)).rank ≤ R := by
  have := SteinbergForms.Variety.Smooth.of_scalars apt.scalars
  have := τ.like.smooth
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det B.matrix _ B.det_ne.isUnit]
  refine not_lt.1 fun lt => ?_
  obtain ⟨p, i⟩ := Far.exists_rows (d := R + 1) lt
  obtain ⟨q, j⟩ := Far.exists_rows (d := R + 1) (A := (((∑ i, ρ (u i)) * B.matrix).submatrix p id).transpose) (by rw [Matrix.rank_transpose, i.rank_matrix]; simp)
  refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 j)).ne_zero
    ((Matrix.det_transpose (((∑ i, ρ (u i)) * B.matrix).submatrix p q)).trans ?_)
  have sum := integrable_translates τ.hom int t
  obtain ⟨N, _, _, _, i, h⟩ := exists_twisted apt moves sum h B.toTower
  replace h := (h.limit sum B.𝒰 (fun _ => .refl _) (fun _ => rfl) fun _ _ _ _ => rfl).congr (k := (i.upow B.𝒰).compPartialFieldEmb B.base)
    fun _ => (ulim_const_eq_ultrapowerDiagonal ..).trans (by simp)
  have ext (i) : B.Extends (φ (u i)) (.id _) := SitedFieldEmbedding.ext fun _ _ _ => by simp [one]
  obtain ⟨v, a, b⟩ := ((eventually_all.2 fun i => Bundles.eventually (rep.isBundle · (ext i))).and B.bundles.eventually).exists
  have k := agrees (j := B.base) (i.upow B.𝒰)
  refine .trans (congrArg _ (Matrix.ext fun x y => ?_)) (Twisted.det_eq_zero (σ := fun i => 𝓜.sym (φ (u i))) h acts int (fun i => push_app (moves i).scale (moves i).aut)
    (y := fun x => (B.y (p x)).map (i.upow B.𝒰)) (fun i x => (a i (p x)).map k) (fun x => (b (p x)).map k) fun x => (b (q x)).map k)
  simp only [Matrix.submatrix_apply, Finset.sum_mul, Matrix.sum_apply, ← rep.gram_eq (ext _), gram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => ((a i (p x)).pair_map (b (q y)) k).symm

end SteinbergForms.Definite.Wang.FrameExtension
