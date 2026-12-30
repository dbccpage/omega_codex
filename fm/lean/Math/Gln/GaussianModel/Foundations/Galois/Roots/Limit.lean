import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Classes.Extension
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L Ω : Lin}

theorem exists_complete (L : Lin) [Tensor L] : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω), Nonempty (SitedFieldEmbedding L Ω) :=
  let ⟨Ω, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => L
  ⟨Ω, _, Λ.complete, ⟨Λ.diag, Λ.diag_perm⟩⟩

theorem exists_limit {I : Type} (l : Filter I) [l.NeBot] (Ω : I → Lin) [∀ i, Tensor (Ω i)] :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (lim : ∀ {ι : Type} [Finite ι], (∀ i, (Ω i).Sub ι) → Ω'.Sub ι),
      (∀ {ι : Type} [Finite ι] {X Y : ∀ i, (Ω i).Sub ι}, (∀ᶠ i in l, X i = Y i) → lim X = lim Y) ∧
      ∀ {L : Lin} [Tensor L] {F : I → SubField L} (τ : ∀ i, PartialFieldEmb (F i) (Ω i)) (N : SubField L),
        (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → ∀ᶠ i in l, F i X) →
          ∃ σ : PartialFieldEmb N Ω', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → σ X = lim fun i => τ i X := by
  classical
  let P := Families.supported Ω
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_tensor (.of l) P
  obtain ⟨Ω', _, _, ⟨j⟩⟩ := exists_complete K
  have u := Ultrafilter.of_le l
  refine ⟨Ω', _, ‹_›, fun X => j (Λ.lim (Classical.epsilon fun Y => P Y ∧ ∀ᶠ i in l, Y i = X i)), fun h => ?_, fun {L _ F} τ N h => ?_⟩
  · dsimp only; congr! 5; exact eventually_congr (h.mono fun i e => by rw [e])
  have (ι : Type) [Finite ι] (X : L.Sub ι) (x : N X) : ∃ Y : ∀ i, (Ω i).Sub ι, P Y ∧ ∀ᶠ i in l, Y i = τ i X :=
    ⟨fun i => if F i X then τ i X else ⊥, (exists_on X).imp fun S o => ⟨o.1, fun i => by
      dsimp only; split; exacts [(τ i).on ‹_› o.2, Class.bot _]⟩, (h x).mono fun i m => by simp [m]⟩
  obtain ⟨t, e, ht⟩ : ∃ t : ∀ {ι : Type} [Finite ι], L.Sub ι → ∀ i, (Ω i).Sub ι,
      (∀ {ι : Type} [Finite ι] (X : L.Sub ι), t X = Classical.epsilon fun Y => P Y ∧ ∀ᶠ i in l, Y i = τ i X) ∧
        ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → P (t X) ∧ ∀ᶠ i in Ultrafilter.of l, t X i = τ i X ∧ F i X :=
    ⟨_, fun _ => rfl, fun x => let s := Classical.epsilon_spec (this _ _ x); ⟨s.1, u (s.2.and (h x))⟩⟩
  refine ⟨j.compPartialFieldEmb ⟨⟨⟨fun X => Λ.lim (t X), fun x y => ?_, fun f X x => ?_, fun f X x => ?_⟩, fun x => ?_⟩, fun g X x => ?_⟩,
    fun _ => congrArg (j <| Λ.lim ·) (e _)⟩
  · rw [← Λ.lim_inf (ht x).1 (ht y).1]
    refine Λ.lim_congr (ht (N.inf x y)).1 (P.inf (ht x).1 (ht y).1) ?_
    filter_upwards [(ht x).2, (ht y).2, (ht (N.inf x y)).2] with i a b c; rw [a.1, b.1, c.1, (τ i).map_inf a.2 b.2]
  · rw [← Λ.lim_map f (ht x).1]
    refine Λ.lim_congr (ht (N.map x)).1 (P.map (ht x).1) ?_
    filter_upwards [(ht x).2, (ht (N.map (f := f) x)).2] with i a c; rw [a.1, c.1, (τ i).map_map f a.2]
  · rw [← Λ.lim_comap f (ht x).1]
    refine Λ.lim_congr (ht (N.comap x)).1 (P.comap (ht x).1) ?_
    filter_upwards [(ht x).2, (ht (N.comap (f := f) x)).2] with i a c; rw [a.1, c.1, (τ i).map_comap f a.2]
  · exact tendsto_nhds_unique (Λ.tendsto_rk (ht x).1) (tendsto_nhds_of_eventually_eq ((ht x).2.mono fun i a => by rw [a.1, (τ i).rk_eq a.2]))
  · refine (Λ.lim_congr (ht (N.perm_mem g x)).1 (P.perm_mem g (ht x).1) ?_).trans (Λ.lim_perm g (ht x).1)
    filter_upwards [(ht x).2, (ht (N.perm_mem g x)).2] with i a c; rw [a.1, c.1, (τ i).map_perm g a.2]

variable [Ranked L] [Ranked Ω]

theorem exists_emb_of_sup (φ : ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι) (r : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), rk (φ X) = rk X)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y}, X ≤ comap f Y → φ X ≤ (φ Y).comap f)
    (sup : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ (X ⊔ Y) = φ X ⊔ φ Y) : ∃ ψ : Emb L Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ X = φ X := by
  let ψ : Lax L Ω := ⟨φ, rk_eq_card.1 (by simp [r]), rk_eq_zero.1 (by rw [r, rk_bot]), le⟩
  have inf {ι : Type} [Finite ι] (X Y : L.Sub ι) : ψ (X ⊓ Y) = ψ X ⊓ ψ Y := eq_of_le_of_rk_le (ψ.inf_le X Y) (by
    have := rk_sup_add_inf (φ X) (φ Y)
    simp only [← sup, r, ψ] at this ⊢; linarith [rk_sup_add_inf X Y])
  refine ⟨⟨.mk' (fun X => ψ X) inf (fun f X => le_antisymm (fun y m => ?_) (ψ.map_le ..)) fun f X => (ψ.comap_le ..).antisymm fun x m => ?_, r⟩,
    fun _ => rfl⟩
  · have := ψ.le_comap (f := .inr) (Y := X.prod ⊥ ⊔ ker (f.comp .fst - .snd)) (by
      rintro _ ⟨x, h, rfl⟩; exact mem_sup_iff_sub.2 ⟨Sum.elim (-x) 0, by simpa using h, by simp⟩) m
    obtain ⟨a, h, k⟩ := mem_sup_iff_sub.1 ((sup _ _).le this)
    replace h := (ψ.map_prod X ⊥).le h; replace k := ψ.comap_le _ _ k
    simp [funext_iff] at h
    exact ⟨_, neg_mem h.1, by simpa [h.2, sub_eq_zero, Mat.app_fun_neg] using k⟩
  · have a := ψ.le_comap (f := .pair 1 f) (X := ⊤) (Y := ker (f.comp .fst - .snd)) (fun _ _ => by simp) (x := x) (by simp)
    have b : (Mat.pair (.pull id) f).app x ∈ ψ (.prod ⊤ X) := by simpa using m
    simpa using ψ.le_comap (f := .fst) (Y := X.comap f) (fun _ => by simp +contextual [sub_eq_zero]) ((inf _ _).ge ⟨a, b⟩)

theorem exists_pEmb_of_sup {P : Class L} (φ : ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι)
    (r : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → rk (φ X) = rk X)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y}, P X → P Y → X ≤ comap f Y → φ X ≤ (φ Y).comap f)
    (sup : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → φ (X ⊔ Y) = φ X ⊔ φ Y) :
    ∃ ψ : PartialRankEmbedding P Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → ψ X = φ X := by
  obtain ⟨ψ, e⟩ := exists_emb_of_sup (fun X => φ (P.incl X)) (fun X => r (P.incl_mem X)) (fun h => le (P.incl_mem _) (P.incl_mem _) h)
    fun X Y => by simp [sup]
  exact ⟨ψ.compPEmb P.retractEmb, fun x => by simp [e, x]⟩

end GaussianFoundations.Galois
