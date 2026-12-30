import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Basic
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality

namespace RankTwoForms.Descent.Sides
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField Image

theorem avoids_point {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (x : Galois.Point L L') :
    Sites.Avoids u X → Sites.Avoids u (x X) := fun ⟨_, n, o⟩ => ⟨_, n, x.on o⟩

scoped macro "apart" : tactic => `(tactic| (intros; sites using [← avoids_emb, ← avoids_point]))

section
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {N N' Z A B : K.Sub Unit} {R : K.Sub (Unit ⊕ Unit)} {T F W : Set Site} {Λ σ r : ℝ}

theorem hull_add_rankModulo_le (z : Z ≤ N) (l : 0 ≤ Λ) (J) (A : P → K.Sub Unit) : w.hull Λ N A + exc Z J ≤ w.hull Λ Z A + exc N J + Λ * w.share A J := by
  have : exc N (Z ⊔ J) = exc N J - exc Z J := by simp only [exc, ← sup_assoc, sup_eq_left.2 z]; ring
  linarith [w.hull_le_add_excess Λ N (Z ⊔ J) A, w.hull_sup_le Z J A l, w.hull_le_mul Λ J A]

theorem hull_mul_le (F : Samp K P) {G : Samp K P} (s : G.size ≤ σ) (k : G.RankLE w r) (p : 0 < σ) (l : 0 ≤ Λ) (r0 : 0 ≤ r) :
    (F * G).hull w (σ * Λ) ≤ σ * F.hull w (r * Λ) := by
  rw [← div_le_iff₀' p]
  refine Samp.le_hull_of_forall_isSub_for_cost fun L i => (div_le_iff₀' p).2 ?_
  have := (i.mul_right G).cost_hull_le_of_isSub₂ (Λ := σ * Λ) w
  rw [Samp.size_mul, Samp.size_mul, Samp.rank_mul'] at this
  have := sub_nonneg.2 i.size_le
  linear_combination ‹(F * G).hull _ _ ≤ _› + (F.size - L.size) * s + σ * Λ * k.mean_mul_le (f := fun z => L.rank z) (by simp)

theorem relImage_sup_le (h : GraphIso R ⊥ N ⊥ N') (r : On T R) (a : On T A) (b : On Tᶜ B) : R.relImage (A ⊔ B) ≤ R.relImage A ⊔ B := by
  have e := relImage_inf_pow h (Z := B) (by sites) ⊤
  have k := inf_inf_sup (N := N) (N' := ⊤) (h.source ▸ Class.map _ r) a (by sites) b
  rw [pow_unit, top_inf_eq] at e
  rw [inf_top_eq, top_inf_eq] at k
  rw [← relImage_source_inf h, ← k, relImage_source_inf h, h.relImage_sup inf_le_left, e, relImage_source_inf h]
  exact sup_le_sup_left inf_le_right _

theorem relImage_le (h : GraphIso R ⊥ N ⊥ N') (A) : R.relImage A ≤ N' := (relImage_mono le_rfl le_top).trans (by rw [relImage_top, h.target])
theorem relImage_source (h : GraphIso R ⊥ N ⊥ N') : R.relImage N = N' := by rw [← inf_top_eq N, relImage_source_inf h, relImage_top, h.target]
theorem relImage_inf (h : GraphIso R ⊥ N ⊥ N') (i : Indep R Z) : R.relImage (N ⊓ Z) = N' ⊓ Z := by
  simpa only [pow_unit, relImage_source h] using relImage_inf_pow h i N

theorem relImage_le_of_indep (h : GraphIso R ⊥ N ⊥ N') (i : Indep R Z) (l : A ≤ Z) : R.relImage A ≤ Z := by
  simpa only [pow_unit, inf_eq_left.2 l, left_eq_inf] using relImage_inf_pow h i A

theorem excess_relImage_le (R : K.Sub (Unit ⊕ Unit)) (A B) : exc (R.relImage A) (R.relImage B) ≤ exc A B := by grw [exc_relImage_le₂]; simp

theorem exists_clear (t : T.Countable) (c : F.Countable) (w : W.Countable) (d : Disjoint F T) :
    ∃ (g : Equiv.Perm Site) (T' : Set Site), (∀ s ∈ T, g s = s) ∧ T'.Countable ∧ Disjoint F T' ∧ T ⊆ T' ∧ g '' W ⊆ T' := by
  obtain ⟨g, fix, off⟩ := exists_copy t (w.mono (Set.sdiff_subset (t := T))) c Set.disjoint_sdiff_right
  refine ⟨g, T ∪ g '' (W \ T), fix, t.union ((w.mono Set.sdiff_subset).image _), Set.disjoint_union_right.2 ⟨d, off⟩, Set.subset_union_left, ?_⟩
  rintro _ ⟨s, m, rfl⟩
  by_cases h : s ∈ T
  exacts [.inl ((fix s h).symm ▸ h), .inr ⟨s, ⟨m, h⟩, rfl⟩]

end

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w : Weight Q.P} {N : K.Sub Unit} {A : (Fun K).Sub Unit} {L : Samp K Q.P} {T F : Set Site}

omit [ValuedField K] in
theorem fnOver_sup (A B : Ω.Sub Unit) : fnOver S f (A ⊔ B) = fnOver S f A ⊔ fnOver S f B := by simp only [← fnEmb_apply, Hom.map_sup]

theorem place_values (e : Q.Evaluates w (sys (Fun.const K N) A) L) (n : On T N) (a : On T A) (t : T.Countable) (c : F.Countable) (d : Disjoint F T) :
    ∃ (T' : Set Site) (b : _), T'.Countable ∧ Disjoint F T' ∧ T ⊆ T' ∧ (∀ z, On T' (b z)) ∧ Q.Values w A b ∧ sampledSystem₂ N b = L := by
  obtain ⟨b, _, v, rfl⟩ := Sample.evaluates_iff.1 e
  obtain ⟨W, k, -, o⟩ := exists_common_sites N b
  obtain ⟨g, T', fix, t, d, sub, l⟩ := exists_clear t c k d
  exact ⟨T', fun z => perm g (b z), t, d, sub, fun z => On.mono (On.image (o z) g) l, On.fixed a fix ▸ Tracks.copy v g, by
    rw [← sampled_perm g N b, On.fixed n fix]⟩

theorem place_lattice (e : Q.IsLattice w (sys (Fun.const K N) A) L) (n : On T N) (a : On T A) (t : T.Countable) (c : F.Countable) (d : Disjoint F T) :
    ∃ (T' : Set Site) (b N' R : _), T'.Countable ∧ Disjoint F T' ∧ T ⊆ T' ∧ (∀ z, On T' (b z)) ∧ On T' R ∧ GraphIso R ⊥ N ⊥ N' ∧ Q.Values w A b ∧
      sampledSystem₂ N' (fun z => R.relImage (b z)) = L := by
  obtain ⟨_, e, j⟩ := e
  obtain ⟨b, _, v, rfl⟩ := Sample.evaluates_iff.1 e
  obtain ⟨N', R, i, rfl⟩ := Samp.iso_iff.1 j
  obtain ⟨W₀, k₀, -, o⟩ := exists_common_sites N b
  obtain ⟨W, k, le, r⟩ := Site.exists_large ((Site.eventually_subset k₀).and (eventually_on R))
  obtain ⟨g, T', fix, t, d, sub, l⟩ := exists_clear t c k d
  refine ⟨T', fun z => perm g (b z), perm g N', perm g R, t, d, sub, fun z => On.mono (On.image (On.mono (o z) le) g) l, On.mono (On.image r g) l, ?_,
    On.fixed a fix ▸ Tracks.copy v g, by simpa using sampled_perm g N' fun z => R.relImage (b z)⟩
  simpa [On.fixed n fix] using i.hom (perm g).toHom

end RankTwoForms.Descent.Sides
