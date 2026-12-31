import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Amalgam

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Lin.Sub Filter Topology MatrixExtension

variable {V V' : ℕ → Type} {K L N : Lin} [Tensor K]

section
variable [Sited L] [Sited N] {j : SitedFieldEmbedding K L} {B : Family V L}

theorem Flat.of_closure {S : Set Site} (s : S.Countable) (o : ∀ n a, On S (B n a)) (h : typeOver j B ∈
    closure {τ | ∃ (N : Lin) (_ : Sited N) (i : SitedFieldEmbedding K N) (C : Family V N), (∀ n a, On S (C n a)) ∧ Flat i C ∧ typeOver i C = τ}) : Flat j B :=
  (flat_iff s o).2 (closure_minimal (by rintro _ ⟨N, _, i, C, o, f, rfl⟩; exact (flat_iff s o).1 f) isClosed_closure h)

theorem Flat.exists_flatExt (h : Flat j B) :
    ∃ (N : Lin) (_ : Sited N) (_ : Complete N) (i : SitedFieldEmbedding K N) (C : Family V N), FlatExt i ∧ typeOver j B = typeOver i C := by
  choose T c o using fun n a => exists_on (B n a)
  obtain ⟨I, 𝒰, _, C, b, t⟩ := exists_ultrafilter_of_closure (h.mem c o)
  obtain ⟨N, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (.supported fun _ => MatrixExtension K)
  exact ⟨N, _, Λ.complete Families.closed_supported, _, _, .ultra Λ fun _ => (FlatExt.refl K).flatExt_scalar_comp,
    tendsto_nhds_unique t (SitedUltraproduct.tendsto_typeOver Λ (fun n a => ⟨_, c n a, (b · n a)⟩) _)⟩

theorem Flat.generated [Complete K] {σ : SitedFieldEmbedding L N} {B : Family V N} (h : Flat (σ.comp j) B)
    (m : ∀ n (X : L.Sub (Fin n)), ((σ.comp j).range ⊔ B.field) (σ X)) : FlatExt j := by
  obtain ⟨M, _, _, i, C, f, e⟩ := h.exists_flatExt
  obtain ⟨τ, q, -⟩ := exists_partialFieldEmb_over e
  replace m ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι) : ((σ.comp j).range ⊔ B.field) (σ X) := by simpa using m _ (toFin X)
  exact .of_comp ⟨τ.compEmb σ.toEmb m, fun g X => by simp [τ.map_perm g (m X)]⟩ (by convert f; exact SitedFieldEmbedding.ext fun _ _ => q)

theorem FlatExt.of_finite (h : ∀ s : Finset (Σ n, L.Sub (Fin n)), ∃ (N : Lin) (_ : Sited N) (i : SitedFieldEmbedding K N) (σ : SitedFieldEmbedding N L),
    FlatExt i ∧ σ.comp i = j ∧ ∀ p ∈ s, ∃ Y, σ Y = p.2) : FlatExt j := Flat.of_mem fun T c o => by
  classical
  have t : Tendsto (fun (F : Finset (Σ n, L.Sub (Fin n))) n X => if ⟨n, X⟩ ∈ F then X else ⊥) atTop (𝓝 (Family.all L)) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun a =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop {⟨n, a⟩}).mono fun _ m => by simp [Finset.singleton_subset_iff.1 m])
  refine isClosed_flatTypes.mem_of_tendsto (((continuous_typeOver j).tendsto _).comp t) (.of_forall fun F => ?_)
  obtain ⟨N, _, i, σ, f, rfl, m⟩ := h F
  choose C e using fun n (X : L.Sub (Fin n)) => show ∃ Y, σ Y = if ⟨n, X⟩ ∈ F then X else ⊥ by split_ifs with k; exacts [m _ k, ⟨⊥, by simp⟩]
  refine Flat.mem ?_ c fun n a => by dsimp only; split <;> simp [o]
  simp only [← e]; exact (flat_image σ).2 (f.family C)

end

variable [Complete K] [Tensor L] [Complete L] {j : SitedFieldEmbedding K L}

theorem flatExt_of_normal {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {ρ : Action G L} {u} (n : ρ.Normal u) (fix : ρ.fixed = j.range) : FlatExt j := by
  obtain ⟨R, c, o⟩ := u.exists_on
  obtain ⟨σ, inv⟩ := j.exists_inverse
  have int {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) := Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x
  let d : PartialRankEmbedding (On Rᶜ : Class L) L := ⟨⟨fun X => u.integral (ρ · X), fun x y => (int ((On _).inf x y)).unique ((int x).inf (int y)) (by simp),
    fun f _ x => (int ((On _).map x)).unique ((int x).map f) (by simp), fun f _ x => (int ((On _).comap x)).unique ((int x).comap f) (by simp)⟩,
    fun x => (int x).rk_eq.trans (by simp)⟩
  refine Imitation.flatExt ⟨σ.toPartialRankEmbedding.comp d fun _ _ _ x => fix.le (n.fixed_integral o x), c, fun {ι _ X g} x f => ?_, fun {ι _ X} x => ?_⟩ (.refl K)
  · have off : On Rᶜ (perm g X) := by simpa only [g.image_compl, Site.image_of_fix f] using On.image x g
    have := (int x).copy g; rw [o.fixed f] at this
    exact (congrArg (σ ·) ((int off).unique this (by simp))).trans (σ.map_perm g (fix.le (n.fixed_integral o x)))
  · exact (congrArg (σ ·) ((int (j.on x)).unique (Label.hasIntegral_on o (j.on x)) (ρ.fixed_apply.1 (fix.ge (j.range_self X))))).trans (inv X)

theorem flatExt_of_isGalois (rich : Rich K) (h : j.range.IsGalois) : FlatExt j := .of_finite fun s => by
  obtain ⟨G, _, _, _, _, _, ρ₀, -, e⟩ := h
  obtain ⟨F, H, _, _, _, _, _, _, π, ρ, x, l, -, -, f, fix, -⟩ := ρ₀.exists_small (.sigma fun p : s => p.1.2)
  rw [e] at l fix
  borelize H
  obtain ⟨u, n⟩ := ρ.exists_normal f (fix ▸ (rich.image j).preimage (l.trans F.range_incl.ge))
  obtain ⟨i, rfl⟩ := exists_fEmb_lift F.incl j fun _ _ X => F.exists_incl (l (j.range_self X))
  exact ⟨_, _, i, _, flatExt_of_normal n (by ext; simp [fix]), rfl,
    fun p m => F.exists_incl ((congrArg (F ·) (map_pull_sigma (fun p : s => p.1.2) ⟨p, m⟩)).mp (F.map x))⟩

instance flatTheory : FlatTheory where
  rich Λ _ := Λ.rich
  generic Λ _ := Λ.hasGeneric
  refl K _ := .refl K
  of_comp := .of_comp
  trans := .trans
  ultra Λ _ _ := .ultra Λ
  hides h c k := h.trans (flatExt_of_hides k c)
  subquot S hb ht rich h := h.subquot rich S hb ht
  free X h := h.free X
  family B h := h.family B
  flat_iff := flat_iff
  congr := .congr
  generated _ _ _ h := h.generated
  galois := flatExt_of_isGalois
  imitation h := h.exists_imitation
  flatExt_of_imitation e := e.flatExt
  amalgam σ h := h.amalgam σ

end GaussianFoundations.Nullstellensatz
