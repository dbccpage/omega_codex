import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology Set

variable {k L Ω : Lin} [Tensor k] [Complete k] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding k L} {S : Set Site} {Y : L.Sub Unit}
  (h : HasPrecompactConjugates j Y) (rich : Rich k) (closed : SeparablyClosed k) (flat : FlatExt j)
include h rich closed flat

namespace HasPrecompactConjugates

theorem eq {σ τ : SitedFieldEmbedding L Ω} (e : σ.comp j = τ.comp j) : σ Y = τ Y := by
  let D (π : TypeOverField k (SumIndex (ElementIndices L) (ElementIndices L))) := TermValueList.gap π (.var (.inr (.inl (toFin Y)))) (.var (.inr (.inr (toFin Y))))
  have on {Ω : Lin} [Sited Ω] (i : SitedFieldEmbedding k Ω) (B B') : onPair D i B B' = dist (B _ (toFin Y)) (B' _ (toFin Y)) := Family.gap_type ..
  have fin {Ω : Lin} [Sited Ω] (A B : Ω.Sub Unit) : dist (toFin A) (toFin B) ≤ dist A B := dist_comap_le ..
  have c : IsCompactInvariant (typeOver j (.all L)) D := by
    refine ⟨(TermValueList.continuous_gap ..).continuousOn, by simp [on], by simp [on, dist_comm], by simp [on, dist_triangle], fun ε pos => ?_⟩
    obtain ⟨N, h⟩ := h ε pos
    refine ⟨N, fun E n B t p => le_of_not_gt fun l => ?_⟩
    choose σ e f using fun a => exists_fEmb_over (t a).symm
    obtain ⟨a, b, ne, d⟩ := h E.Ω E.j (fun a => σ (a.castLE l.le)) fun _ => e _
    refine (p ((Fin.castLE_injective l.le).ne ne)).not_ge ?_
    rw [on, ← f, ← f]; simpa using (fin ..).trans d
  have := Imaginaries.eq_zero theorem89Closed rich closed (flat.family _) c
    ⟨⟨Ω, σ.comp j⟩, (Family.all L).image σ, (Family.all L).image τ, typeOver_image .., by simp only [e, typeOver_image], rfl⟩
  simpa [toFin_inj] using (on ..).symm.trans this

theorem rk_inf_le (i : SitedFieldEmbedding L Ω) {τ : SitedFieldEmbedding L (MatrixExtension Ω)} (e : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), τ (j X) = MatrixExtension.scalar Ω (i (j X)))
    (A : L.Sub Unit) : rk (MatrixExtension.scalar Ω (i A) ⊓ τ Y) ≤ rk (A ⊓ Y) := by
  let α (b : Bool) : SitedFieldEmbedding L (MatrixExtension Ω) := cond b τ ((MatrixExtension.scalar Ω).comp i)
  have m : IsModule (τ.comp j) (membersOf α) := by
    refine ⟨isCommutative_membersOf α ?_, rich.packings, fun X => ⟨true, j X, rfl⟩⟩
    rintro (_ | _) (_ | _) n ι κ _ _ S X Z x z <;> try exact (n rfl).elim
    · exact (MatrixExtension.free_scalar (i X) ⟨S, (α false).on x, τ.on z⟩).trans (by simp)
    · rw [← Lin.Sub.tens_comm, rk_reindex]
      exact (MatrixExtension.free_scalar (i Z) (Indep.symm ⟨S, τ.on x, (α false).on z⟩)).trans (by simp [mul_comm])
  have := Spectral.rk_inf_le (V := fun _ => Empty) (B := fun _ => Empty.elim) (W := univ) (ε := rk (A ⊓ Y)) m (fun _ => nofun) ⟨false, A, rfl⟩
    ⟨true, Y, rfl⟩ .univ fun Ω' _ _ φ r _ => by
      choose σ s using fun b => exists_fEmb_of_point r (α b) fun X => ⟨b, X, rfl⟩
      rw [← s, ← s, h.eq rich closed flat (σ := σ true) (τ := σ false) (SitedFieldEmbedding.ext fun _ _ X => by simp [s, α, e]), ← Hom.map_inf, Emb.rk_eq]
  simpa [α] using this

theorem exists_near (o : On S Y) {T : Set Site} (c : T.Countable) (F : Finset (L.Sub Unit)) {ε : ℝ} (pos : 0 < ε) :
    ∃ Z : k.Sub Unit, On (S ∪ Tᶜ) Z ∧ (∀ A ∈ F, rk (A ⊓ j Z) ≤ rk (A ⊓ Y) + ε) ∧ ∀ C, j C ∈ F → rk (j C ⊓ Y) ≤ rk (C ⊓ Z) + ε := by
  obtain ⟨U, u, t, y, f⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on Y).and (F.eventually_all.2 fun A _ => eventually_on A)))
  obtain ⟨r, inj, new⟩ := Site.exists_new ℕ u
  have off : U ⊆ (range r)ᶜ := fun _ m ⟨n, e⟩ => new n (e ▸ m)
  replace y := On.mono y off
  replace f A m := On.mono (f A m) off
  obtain ⟨I, 𝒰, _, k', _, _, Λ, _, ⟨e⟩⟩ := flat.exists_imitation (countable_range r) (infinite_range_of_injective inj)
  obtain ⟨τ, q, b⟩ := e.exists_fEmb
  obtain ⟨Ω, _, _, Λ', _⟩ := exists_fUltra 𝒰 fun _ => L
  obtain ⟨Z, p, z, lim⟩ := Λ.exists_lim_on_sites (e.on y o)
  let m := Λ.fEmb Λ' fun _ => j
  have t₁ (A : L.Sub Unit) : Tendsto (fun i => rk (A ⊓ j (Z i))) 𝒰 (𝓝 (rk (Λ'.diagonal A ⊓ m (e Y)))) := by
    have a : Families.supported (fun _ : I => L) fun _ => A := by simp
    have p' := supported_fEmb (fun _ => j) p
    rw [← lim, Λ.fEmb_lim _ _ p, SitedUltraproduct.diagonal_apply, ← Λ'.lim_inf a p']
    exact Λ'.tendsto_rk ((Families.supported _).inf a p')
  have le A (a : A ∈ F) : rk (Λ'.diagonal A ⊓ m (e Y)) ≤ rk (A ⊓ Y) := by
    refine le_trans (le_of_eq ?_) (h.rk_inf_le rich closed flat Λ'.diagonal (τ := (MatrixExtension.map m).comp τ) (fun X => ?_) A)
    · rw [← (MatrixExtension.toMatrixOnSites (range r)).rk_eq, Hom.map_inf, MatrixExtension.bury_eq_scalar_of_on_compl (Λ'.diagonal.on (f A a)), SitedFieldEmbedding.comp_apply, b y]
      simp [MatrixExtension.map_apply, MatrixExtension.toMatrixOnSites]
    · simp [m, show τ (j X) = _ from fEmb_congr q X, SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim]
  have eq C (a : j C ∈ F) : rk (Λ'.diagonal (j C) ⊓ m (e Y)) = rk (j C ⊓ Y) := by
    rw [← e.rk_eq (Class.inf _ (f _ a) y), e.map_inf (f _ a) y, ← m.rk_eq]
    simp [m, e.const (j.on_iff.1 (f _ a)), SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim]
  obtain ⟨i, n⟩ := (F.eventually_all.2 fun A _ => (t₁ A).eventually (eventually_abs_sub_lt _ pos)).exists
  refine ⟨Z i, On.mono (z i) (union_subset (fun s m => .inr fun n => off (t n) m) subset_union_left), fun A a => ?_, fun C a => ?_⟩
  · linarith [le A a, abs_lt.1 (n A a)]
  · rw [← j.rk_eq (C ⊓ _), Hom.map_inf]; linarith [eq C a, abs_lt.1 (n _ a)]

end FormsAsCovers.Tuples.HasPrecompactConjugates
