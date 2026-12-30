import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Conjugates
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.UltrapowerHulls

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Finset Classical
variable {L L' Ω Ω' : Lin} [Tensor L] [Tensor L'] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K : SubField L} {c : ℝ} {T : Set Site}

theorem exists_power (L : Lin) [Tensor L] : ∃ (L' : Lin) (_ : Tensor L') (_ : Complete L') (Λ : Power L L'), Λ.Termwise :=
  let ⟨L', _, Λ, t⟩ := Ultra.exists_tensor (Filter.hyperfilter ℕ) fun _ => L
  ⟨L', _, Λ.complete, Λ, t⟩

variable (Λ : Power L L') [Λ.Termwise] (Γ : Power Ω Ω') [Γ.Termwise] {σ τ : SitedFieldEmbedding L Ω} {s : Finset (SitedFieldEmbedding L Ω)}

def termwise (σ : SitedFieldEmbedding L Ω) : SitedFieldEmbedding L' Ω' := (exists_termwise Λ Γ σ).choose

@[simp] theorem termwise_lim (X : ℕ → L.Sub ι) : termwise Λ Γ σ (Λ.lim X) = Γ.lim fun m => σ (X m) := (exists_termwise Λ Γ σ).choose_spec X
@[simp] theorem termwise_diag (X : L.Sub ι) : termwise Λ Γ σ (diag Λ X) = diag Γ (σ X) := termwise_lim ..

theorem termwise_injective : (termwise Λ Γ).Injective := fun _ _ h => SitedFieldEmbedding.ext fun ι _ X => by simpa using SitedFieldEmbedding.ext_iff.1 h ι (diag Λ X)

theorem Agree.termwise (a : Agree K τ σ) : Agree (star Λ K) (termwise Λ Γ τ) (termwise Λ Γ σ) := fun _ _ _ k => by
  obtain ⟨X, x, rfl⟩ := (star_apply Λ).1 k; simp [a (x _)]

variable [Complete L] [Complete L'] [Complete Ω] {E : ℕ → L.Sub Unit} {Y : L'.Sub Unit} {Λ}

structure Off (L : Lin) [Sited L] (T : Set Site) where
  {ι : Type}
  [finite : Finite ι]
  X : L.Sub ι
  on : On Tᶜ X

attribute [instance] Off.finite

namespace Split
variable (h : Split (star Λ K) c T (Λ.lim E) Y)
include h

omit [Complete Ω] in
theorem eq_of_diag (deg : Degree K c) (o : ∀ m, On T (E m)) {σ τ : SitedFieldEmbedding L' Ω} (a : Agree (star Λ K) τ σ)
    (e : τ.comp (diag Λ) = σ.comp (diag Λ)) : τ = σ := by
  by_contra n
  obtain ⟨g, d⟩ := Site.exists_disjoint h.countable h.countable
  have b := On.image h.on g
  have r : rk (perm g (τ (Λ.lim E) ⊔ σ (Λ.lim E))) = 2 * c := by
    rw [Emb.rk_eq]; simpa [n] using h.rk_sup (s := {τ, σ}) (σ := σ) (by simpa using ⟨a, fun _ _ _ _ => rfl⟩)
  have key m : c * rk (E m) + c * rk (hull K (E m)) ≤ rk (E m) := by
    have x := (diag Λ).on (o m)
    have e : τ (diag Λ (E m)) = σ (diag Λ (E m)) := SitedFieldEmbedding.ext_iff.1 e _ _
    have h1 := h.rk_le (perm g (Λ.lim E) ⊓ diag Λ (E m))
    have l := le_inf (le_hull (star Λ K) (perm g (Λ.lim E) ⊓ diag Λ (E m))) inf_le_right
    have k := hull_mem (star Λ K) (perm g (Λ.lim E) ⊓ diag Λ (E m))
    have h2 := h.rk_inf_le (diag Λ (E m)) k
    have h3 := rk_mono (sup_le ((τ.mono l).trans_eq (by rw [τ.map_inf, σ.map_inf, a k, e])) (σ.mono l))
    rw [σ.rk_eq, τ.map_inf, σ.map_inf, e, ← (On.indep (τ.on b) (σ.on x) d.symm).sup_inf (On.indep (σ.on b) (σ.on x) d.symm),
      (On.indep ((On _).sup (τ.on b) (σ.on b)) (σ.on x) d.symm).rk_inf, τ.map_perm, σ.map_perm, ← Hom.map_sup, r] at h3
    rw [show hull _ (diag Λ (E m)) = diag Λ (hull K (E m)) from (deg.lim_hull Λ _).symm] at h2
    simp only [(On.indep b x d.symm).rk_inf, Emb.rk_eq, h.rk_eq] at h1 h2 h3
    linarith
  have := le_of_tendsto_of_tendsto' (((Λ.tendsto_rk E).const_mul c).add ((Λ.tendsto_rk _).const_mul c)) (Λ.tendsto_rk E) key
  exact (mul_pos h.pos h.pos).not_ge (by simpa [deg.lim_hull Λ, h.hull_eq, h.rk_eq] using this)

omit [Complete Ω] in
theorem exists_roots [Theory] (deg : Degree K c) (o : ∀ m, On T (E m)) (co : HasComplements L) (σ : SitedFieldEmbedding L Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')), (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s * c = 1 := by
  obtain ⟨Ω₁, _, _, Γ, _⟩ := exists_power Ω
  obtain ⟨Ω₂, _, _, j, s, a, all⟩ := h.exists_conjugates (co.power Λ) (termwise Λ Γ σ)
  refine ⟨Ω₂, _, ‹_›, j.comp (diag Γ), s.image (·.comp (diag Λ)), forall_mem_image.2 fun τ m _ _ X k => ?_, ?_⟩
  · simpa using a τ m (X := diag Λ X) (star_lim Λ fun _ => k)
  · rwa [card_image_of_injOn fun τ m ρ n => h.eq_of_diag deg o fun _ _ _ k => (a τ m k).trans (a ρ n k).symm]

variable (a : ∀ τ ∈ s, Agree K τ σ) (all : #s * c = 1)
include a all

omit [Complete Ω] in
theorem mem_roots (b : Agree K τ σ) : τ ∈ s := by
  by_contra n
  obtain ⟨Ω', _, _, Γ, _⟩ := exists_power Ω
  have := h.card_le (s := (insert τ s).image (termwise Λ Γ)) (σ := termwise Λ Γ σ)
    (forall_mem_image.2 ((forall_mem_insert ..).2 ⟨b.termwise Λ Γ, fun τ m => (a τ m).termwise Λ Γ⟩))
  rw [card_image_of_injective _ (termwise_injective Λ Γ), card_insert_of_notMem n, Nat.cast_succ] at this
  linarith [h.pos]

theorem isGaloisExt [Theory] (p : K.HasPackings) : IsGaloisExt (K.image σ) (⨆ τ ∈ s, τ.range) := by
  obtain ⟨Ω', _, _, Γ, _⟩ := exists_power Ω
  have self := h.mem_roots a all fun _ _ _ _ => rfl
  obtain ⟨n, f, inj, rfl⟩ : ∃ (n : ℕ) (f : Fin n → SitedFieldEmbedding L Ω), f.Injective ∧ univ.image f = s :=
    let ⟨n, f, i, e⟩ := s.finite_toSet.fin_param; ⟨n, f, i, coe_injective (by simpa)⟩
  have b := (forall_mem_image (p := (Agree _ · _))).2 fun τ m => (a τ m).termwise Λ Γ
  have all' := card_image_of_injective (univ.image f) (termwise_injective Λ Γ) ▸ all
  convert (Theory.out Ω).splitting (diag Γ) (star Γ (K.image σ)) (fun (B : Off L T) t => f t B.X) (fun ι _ _ => ?_) (preimage_star Γ) (by simp)
    fun B => ⟨fun t => termwise Λ Γ (f t) (Λ.lim E), T, ?_, ?_, fun t => ⟨?_, SitedFieldEmbedding.on _ h.on, (f t).on B.on⟩, ?_⟩ using 1
  · refine le_antisymm (iSup₂_le (forall_mem_image.2 fun t _ => (f t).range_le.2 fun ι _ X => ?_))
      (sup_le (le_iSup₂_of_le σ self ((SubField.gc σ).monotone_l le_top)) (iSup₂_le fun B t => le_iSup₂_of_le (f t) (by simp) (by simp)))
    obtain ⟨g, o⟩ := exists_on_compl h.countable X
    exact (SubField.perm_iff g).1 (SubField.sup_right (SubField.mem_iSup ⟨_, o⟩ (SubField.mem_iSup t ((f t).map_perm g X ▸ SubField.single_self _))))
  · obtain ⟨Φ, q, k⟩ := p.image σ ι
    exact ⟨diag Γ Φ, q.hom _, star_lim Γ fun _ => k⟩
  · exact rk_eq_card.1 (by simpa [Function.comp_def] using (h.rk_sup b).trans all')
  · simpa [-termwise_lim, h.rk_eq, card_image_of_injective _ inj] using all
  · exact rk_eq_zero.not.1 (by rw [Emb.rk_eq, h.rk_eq]; exact h.pos.ne')
  · obtain ⟨U, k, e⟩ := (star_apply Λ).1 (tilde_mem (K := star Λ K) (E := Λ.lim E) (B := diag Λ B.X))
    exact (star_apply Γ).2 ⟨fun m => σ (U m), fun m => ⟨_, k m, rfl⟩, by
      simpa [Function.comp_def, ← e] using (h.integral_eq b all' ((diag Λ).on B.on)).symm⟩

end Split

theorem finite_group {G : Type} [Group G] [TopologicalSpace G] {N : SubField Ω} (A : GalExt (K.image σ) N G) (e : N = ⨆ τ ∈ s, τ.range)
    (a : ∀ τ, τ ∈ s ↔ Agree K τ σ) : Finite G := by
  choose ρ hρ using fun τ : s => N.incl.exists_lift τ.1 (τ.1.range_le.1 (by rw [N.range_incl, e]; exact le_iSup₂_of_le τ.1 τ.2 le_rfl))
  refine .of_injective (β := s → s) (fun g τ => ⟨N.incl.comp ((A.action g).comp (ρ τ)), (a _).2 fun _ _ X k => ?_⟩) fun g k q => ?_
  · simpa [hρ, (a τ).1 τ.2 k] using (A.fixed_iff.1 ⟨X, k, rfl⟩).2 g
  have : N ≤ (SubField.equalizer (A.action g) (A.action k)).image N.incl := e.trans_le <| iSup₂_le fun τ m => τ.range_le.2 fun ι _ X =>
    ⟨ρ ⟨τ, m⟩ X, N.incl.eq_iff.1 (SitedFieldEmbedding.ext_iff.1 (congrArg (·.1) (congrFun q ⟨τ, m⟩)) ι X), hρ ..⟩
  exact A.faithful_action.eq fun _ _ X => by simpa using this (N.incl_mem X)

end GaussianFoundations.Integers.Criterion
