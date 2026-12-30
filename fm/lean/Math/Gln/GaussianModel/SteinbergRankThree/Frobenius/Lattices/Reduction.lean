import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPointInvariants
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Basis
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

namespace RankTwoForms.IsScalingEmbedding
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ] {σ : SitedFieldEmbedding K K'} {c : ℝ}
  (h : IsScalingEmbedding σ c) {M : K.Mod ι} {E : K.Sub κ} (b : Basis M E)

@[simps] def basis : Basis (h.mod M) (σ E) where
  rel := σ b.rel
  source := by rw [← Hom.map_map, b.source]
  kernel := by rw [← Hom.map_comap, b.kernel, Lax.map_bot]
  image := by rw [← h.mod_relImage, b.image]

theorem down_basis (Y : K.Mod ι) : (h.basis b).down (h.mod Y) = h.mod (b.down Y) := by simp [ValuedField.Basis.down]

end RankTwoForms.IsScalingEmbedding

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {X Y : η.Metric} {U V : Sys η.Ω.Res} {N : K.Sub Unit} {A : 𝓕.Fn.Sub Unit} {Λ : η.L.Mod Unit}

theorem red_kernel {L : Lin} [Tensor L] [ValuedField L] {S} {N A N' A' : L.Sub Unit} (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A')
    (l : A ≤ N) (l' : A' ≤ N') : red N ⊓ red N' ⊓ red (A ⊔ A') = red (A ⊓ N' ⊔ N ⊓ A') := by
  have e : A ⊓ N' ⊔ N ⊓ A' = N ⊓ N' ⊓ (A ⊔ A') := by
    rw [inf_comm N N', inf_assoc, inf_comm N (_ ⊔ _), sup_inf_assoc_of_le _ l, ← inf_sup_assoc_of_le _ (inf_le_left.trans l')]; ac_rfl
  rw [e]
  refine (eq_of_le_of_rk_le (le_inf (le_inf ?_ ?_) ?_) ?_).symm
  iterate 3 gcongr; order
  have u := excess_inf_sup_of_on_compl₂ n a n' a'
  have v := excess_inf_sup_of_on_compl₂ (red.on n) (red.on a) (red.on n') (red.on a')
  rw [excess_of_ge₂ l, excess_of_ge₂ l', excess_eq_rank_sub_rank_inf₂] at u
  rw [excess_of_ge₂ (show red A ≤ red N by gcongr), excess_of_ge₂ (show red A' ≤ red N' by gcongr), excess_eq_rank_sub_rank_inf₂] at v
  have w : rk (red N ⊓ red N') = rk (N ⊓ N') := by rw [← red.map_inf_of_indep (by sites), Spec.rk_eq]
  rw [red.map_sup_of_indep (by sites)]
  simp only [Spec.rk_eq] at v ⊢; linarith

namespace Metric

theorem exists_isRed (X : η.Metric) : ∃ V, X.IsRed V := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis Λ
  exact ⟨_, N, A, Λ, _, E, b, h, rfl, inf_eq_right.2 (by gcongr; exact (η.scales.basis b).relPreimage_le _)⟩

theorem red_copy {E : η.L.Sub Unit} {b : Basis Λ E} {A'} (e : red (η.incl E) ⊓ A' = red ((η.incl b.rel).relPreimage (η.emb A))) (g) :
    red (η.incl (perm g E)) ⊓ perm g A' = red ((η.incl (b.copy g rfl rfl).rel).relPreimage (η.emb (perm g A))) := by
  simp only [ValuedField.Basis.copy_rel, SitedFieldEmbedding.map_perm, ← Hom.map_relPreimage, Galois.Point.map_perm, ← Hom.map_inf, e]

theorem IsRed.exists_basis (r : X.IsRed V) (h : X.IsRepresentedBy₃ N A Λ) : ∃ (A' : _) (E : η.L.Sub Unit) (b : Basis Λ E), sys (red (η.incl E)) A' = V ∧
    red (η.incl E) ⊓ A' = red ((η.incl b.rel).relPreimage (η.emb A)) := by
  obtain ⟨_, _, _, A', E, b, k, rfl, e⟩ := r
  obtain ⟨g, rfl, rfl, rfl⟩ := k.exists_perm h
  exact ⟨_, _, _, by simp, red_copy e g⟩

theorem IsRed.rank_eq (r : X.IsRed V) : V.rank = X.rank := by
  obtain ⟨N, A, Λ, A', E, b, h, rfl, e⟩ := r
  have c : core Λ = ⊥ := core_eq_bot (h.comm.1.trans (lat_within_ball _ _))
  have p := (η.scales.basis b).rk_relPreimage (η.emb A)
  have q := b.rk_eq
  simp only [IsScalingEmbedding.basis_rel, IsScalingEmbedding.span_mod, IsScalingEmbedding.core_mod, freeRk, c, h.span_eq, ← η.emb_const, ← Hom.map_inf] at p q
  rw [Sys.rank_sys, h.rank_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e, inf_comm]; simp [p, q, -Hom.map_inf]

protected theorem IsRed.over (r : X.IsRed V) : V.Over η.scales.res.range ⊤ := by
  have p := r.rank_eq ▸ X.rank_pos
  obtain ⟨N, A, Λ, A', E, b, h, rfl, e⟩ := r
  exact Sys.over_sys.2 ⟨η.scales.res_red E ▸ SitedFieldEmbedding.range_self _ _, trivial, by simpa using p⟩

theorem IsRepresentedBy₃.isRed (h : X.IsRepresentedBy₃ N A (lat (η.old N))) : X.IsRed (sys (red (η.emb (𝓕.const N))) (red (η.emb (𝓕.const N ⊓ A)))) := by
  have i {L : Lin} (E Y : L.Sub Unit) : (relOfMat 1 ⊓ E.comap .fst).relImage Y = E ⊓ Y := by ext; simp [and_comm]
  have p {L : Lin} (E Y : L.Sub Unit) : (relOfMat 1 ⊓ E.comap .fst).relPreimage Y = E ⊓ Y := by ext; simp [and_comm]
  refine ⟨N, A, _, _, η.old N, ⟨relOfMat 1 ⊓ (η.old N).comap .fst, ?_, ?_, ?_⟩, h, by rw [η.emb_const], ?_⟩
  · rw [← relPreimage_top, p, inf_top_eq]
  · rw [← relPreimage_bot, p, inf_bot_eq]
  · simp [i, lat]
  · simp only [Hom.map_inf, Hom.map_relOfMat, Hom.map_comap, p, η.emb_const, inf_eq_right]; gcongr; simp

theorem isRed_plain {V : LocalActionSystems 𝒞 x} (e : V.1 = sys (𝓕.const N) A) : (η.plain V).IsRed (sys (red (η.emb (𝓕.const N))) (red (η.emb (𝓕.const N ⊓ A)))) :=
  (η.is_plain e).isRed

theorem IsRed.one : (1 : η.Metric).IsRed 1 := by
  simpa [Sys.one_def] using IsRepresentedBy₃.isRed (X := (1 : η.Metric)) (N := ⊤) (A := ⊥) (by simpa using IsRepresentedBy₃.one)

theorem IsRed.mul (r : X.IsRed U) (s : Y.IsRed V) : (X * Y).IsRed (U * V) := by
  have off {X : η.Metric} {V} (r : X.IsRed V) {S : Set Site} (c : S.Countable) : ∃ (N A Λ A' : _) (E : η.L.Sub Unit) (b : Basis Λ E) (T : Set Site),
      T.Countable ∧ Disjoint S T ∧ (On T N ∧ On T A ∧ Lies T Λ ∧ On T A' ∧ On T E ∧ On T b.rel) ∧ X.IsRepresentedBy₃ N A Λ ∧ sys (red (η.incl E)) A' = V ∧
      red (η.incl E) ⊓ A' = red ((η.incl b.rel).relPreimage (η.emb A)) := by
    obtain ⟨N, A, Λ, A', E, b, h, rfl, e⟩ := r
    obtain ⟨T, t, n, a, l, a', u, v⟩ := Site.exists_large ((eventually_on N).and <| (eventually_on A).and <| (eventually_lies Λ).and <|
      (eventually_on A').and <| (eventually_on E).and (eventually_on b.rel))
    obtain ⟨g, d⟩ := Site.exists_disjoint t c
    exact ⟨_, _, _, _, _, b.copy g rfl rfl, _, t.image g, d, ⟨On.image n g, On.image a g, Lies.image l g, On.image a' g, On.image u g, On.image v g⟩,
      h.copy g, by simp, red_copy e g⟩
  obtain ⟨N, A, Λ, B, E, b, S, cs, -, ⟨_, a, _, o, u, v⟩, h, rfl, e⟩ := off r Set.countable_empty
  obtain ⟨N', A', Λ', B', E', c, T, -, d, ⟨_, a', _, o', u', v'⟩, k, rfl, e'⟩ := off s cs
  clear off
  have i : Indep b.rel c.rel := by sites
  have := η.emb.on a; have := η.emb.on a'; have := η.incl.on u; have := η.incl.on u'; have := η.incl.on v; have := η.incl.on v'
  have j : Indep (η.scales.basis b).rel (η.scales.basis c).rel := by simp only [IsScalingEmbedding.basis_rel]; sites
  have m : η.incl (b.mul c i).rel = ((η.scales.basis b).mul (η.scales.basis c) j).rel := by
    simp [ValuedField.Basis.mul, ValuedField.Basis.smul, ValuedField.Basis.rename, ValuedField.Basis.product, Lin.Sub.tens]
  have n : red (η.incl (E ⊓ E')) = red (η.incl E) ⊓ red (η.incl E') := by rw [Hom.map_inf, red.map_inf_of_indep (by sites)]
  refine ⟨_, _, _, B ⊔ B', _, b.mul c i, h.mul k S, by rw [n, sys_mul_of_disjoint d (by sites) o (by sites) o'], ?_⟩
  rw [n, m, Hom.map_sup, ValuedField.Basis.relPreimage_mul _ _ (by simp only [IsScalingEmbedding.basis_rel]; sites),
    ← RankTwoForms.inf_inf_sup (S := S) (by sites) o (by sites) (by sites), e, e', ← red.map_sup_of_indep (by sites)]
  have l := (η.scales.basis b).relPreimage_le (η.emb A); have l' := (η.scales.basis c).relPreimage_le (η.emb A')
  simp only [IsScalingEmbedding.basis_rel] at l l' ⊢
  have p : On S ((η.incl b.rel).relPreimage (η.emb A)) := by sites
  have p' : On T ((η.incl c.rel).relPreimage (η.emb A')) := by sites
  exact red_kernel (S := S) (by sites) p (by sites) (by sites) l l'

theorem IsRed.pow (r : X.IsRed V) : ∀ m : ℕ, (X ^ m).IsRed (V ^ m)
  | 0 => by simpa using IsRed.one
  | m + 1 => by simpa only [pow_succ] using (r.pow m).mul r

end Metric

end
end SteinbergRankThree.Frobenius.Valuation
