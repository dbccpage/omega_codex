import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.RationalMatrices
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.SiteShift

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Equiv Finset
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {K : SubField L} {c : ℝ} {S T : Set Site} {E Y : L.Sub Unit}
  {σ τ : SitedFieldEmbedding L Ω} {s : Finset (SitedFieldEmbedding L Ω)} {B : L.Sub ι}

def Agree (K : SubField L) (σ τ : SitedFieldEmbedding L Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, K X → σ X = τ X

theorem le_or_le {A A' B B' : L.Sub Unit} (d : Disjoint S T) (a : On S A) (a' : On S A') (b : On T B) (b' : On T B') (l : B ⊓ A ≤ A' ⊔ B') :
    A ≤ A' ∨ B ≤ B' := by
  have s := (On T).sup b b'
  rw [← excess_eq_zero₂, ← excess_eq_zero₂ (a := B), ← mul_eq_zero, exc.eq_1 B,
    ← isProduct_inf.excess_layer₂ (On.indep a s d) (On.indep a b' d) (On.indep a' s d) (On.indep a' b' d) le_sup_right, excess_eq_zero₂, top_inf_eq,
    ← sup_inf_assoc_of_le A' le_sup_right, (On.indep a b d).inf_sup (On.indep a b' d)]
  order

variable [Complete L]

namespace Split
variable (h : Split K c T E Y)
include h

theorem le_of_ne (a : Agree K τ σ) (n : τ ≠ σ) : τ E ≤ σ Y := by
  obtain ⟨g, d⟩ := Site.exists_disjoint h.countable h.countable
  have o := On.image h.on g
  refine (le_or_le d (τ.on h.on) (σ.on h.on') (τ.on o) (σ.on o) ?_).resolve_right fun l => n (SitedFieldEmbedding.ext fun ι _ B => ?_)
  · simpa using (τ.mono le_tilde).trans ((a tilde_mem).trans_le (σ.mono (h.le d)))
  have e : τ E = σ E := eq_of_le_of_rk_le (by simpa using l) (by simp)
  obtain ⟨g, o⟩ := exists_on_compl h.countable B
  have : τ (perm g B ⊓ E.pow ι) = σ (perm g B ⊓ E.pow ι) := by rw [← h.tilde_inf_pow o]; simp [a tilde_mem, e]
  simpa using (inf_pow_inj (On.indep_compl (σ.on h.on) (τ.on o)).symm (On.indep_compl (σ.on h.on) (σ.on o)).symm
    (rk_eq_zero.not.1 (by rw [σ.rk_eq, h.rk_eq]; exact h.pos.ne'))).1 (by simpa [e] using this)

variable (a : ∀ τ ∈ s, Agree K τ σ)
include a

theorem rk_sup : rk (s.sup (· E)) = #s * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons ρ s n i =>
    rw [forall_mem_cons] at a
    have l : s.sup (· E) ≤ ρ Y := Finset.sup_le fun τ m => h.le_of_ne (fun _ _ _ k => (a.2 τ m k).trans (a.1 k).symm) (ne_of_mem_of_not_mem m n)
    have z : ρ E ⊓ s.sup (· E) = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ l).trans (by simpa using ρ.mono h.disjoint.le_bot))
    simpa [z, i a.2, h.rk_eq, add_mul, add_comm] using rk_sup_add_inf (ρ E) (s.sup (· E))

theorem card_le : #s * c ≤ 1 := h.rk_sup a ▸ rk_le_one _

omit h in
theorem integral_le : (s.sup fun τ => τ (B ⊓ E.pow ι)) ≤ σ (tilde K E B) := Finset.sup_le fun τ m => a τ m (tilde_mem (B := B)) ▸ τ.mono le_tilde

theorem le_rk_integral (o : On Tᶜ B) : rk B * (#s * c) ≤ rk (s.sup fun τ => τ (B ⊓ E.pow ι)) := by
  have := (rk_le_rk_add_excess _ _).trans (add_le_add_right (exc_finsetSup_le_sum s (fun τ => τ (E.pow ι)) fun τ => τ (B ⊓ E.pow ι)) _)
  simp only [Emb.excess_hom_eq, excess_of_ge₂ inf_le_right, rk_inf_pow (h.indep o), sum_const, nsmul_eq_mul] at this
  simp only [Lax.map_pow, ← pow_finsetSup, rk_pow, h.rk_sup a, h.rk_eq] at this
  linarith

theorem integral_eq (all : #s * c = 1) (o : On Tᶜ B) : (s.sup fun τ => τ (B ⊓ E.pow ι)) = σ (tilde K E B) :=
  eq_of_le_of_rk_le (integral_le a) (by simpa [all, h.rk_tilde o] using h.le_rk_integral a o)

theorem tight (co : HasComplements L) (φ : Emb L L) (o : ∀ B : L.Sub ι, On Tᶜ (φ B)) (B : L.Sub ι) :
    rk (σ (tilde K E (φ B)) ⊓ (s.sup (· E)).pow ι) = rk B * (#s * c) := by
  set X := (s.sup (· E)).pow ι
  have low (B : L.Sub ι) : rk B * (#s * c) ≤ rk (σ (tilde K E (φ B)) ⊓ X) := φ.rk_eq B ▸ (h.le_rk_integral a (o B)).trans <| rk_mono <|
    le_inf (integral_le a) (by simp only [X, pow_finsetSup]; exact sup_mono_fun (by simp))
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (low B)
  obtain ⟨V, v, v'⟩ := co B _ (half_pos hε)
  have r : rk (σ (tilde K E (φ B)) ⊓ σ (tilde K E (φ V))) = rk (B ⊓ V) := by
    rw [← σ.map_inf, ← h.tilde_inf (o B) (o V), ← φ.map_inf, σ.rk_eq, h.rk_tilde (o _), φ.rk_eq]
  have l := low V
  generalize σ (tilde K E (φ B)) = P, σ (tilde K E (φ V)) = Q at r l
  have x : rk X = rk (⊤ : L.Sub ι) * (#s * c) := by simp [X, h.rk_sup a]
  have t : rk (⊤ : L.Sub ι) ≤ rk B + rk V + ε / 2 := by linarith [rk_le_rk_add_excess ⊤ (B ⊔ V), rk_sup_le B V]
  nlinarith [rk_sup_add_inf (P ⊓ X) (Q ⊓ X), rk_mono (sup_le inf_le_right inf_le_right : P ⊓ X ⊔ Q ⊓ X ≤ X), h.card_le a,
    rk_mono (inf_le_inf inf_le_left inf_le_left : P ⊓ X ⊓ (Q ⊓ X) ≤ P ⊓ Q), mul_le_mul_of_nonneg_right t (mul_nonneg (#s).cast_nonneg h.pos.le)]

variable [Theory]

theorem exists_new (co : HasComplements L) (l : #s * c ≠ 1) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (ρ : SitedFieldEmbedding L Ω'), Agree K ρ (j.comp σ) ∧ ∀ τ ∈ s, j.comp τ ≠ ρ := by
  obtain ⟨e, d⟩ := exists_missing h.countable
  obtain ⟨N, _, i, hi⟩ := exists_absorb Ω e
  have off {L : Lin} [Sited L] {ι : Type} [Finite ι] (X : L.Sub ι) : On Tᶜ (shift e X) := On.compl (on_shift e (on_univ X)) (by simpa using d)
  obtain ⟨α, hα⟩ : ∃ α : SitedFieldEmbedding Ω N, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), α X = i (shift e X) :=
    ⟨⟨i.comp (shift e), by simp [hi, shift_perm]⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : SitedFieldEmbedding L N, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), β X = i (σ (tilde K E (shift e X))) :=
    ⟨⟨i.comp (σ.toEmb.comp (h.emb.compEmb (shift e) fun _ _ => off)),
      by simp [hi, shift_perm, ← σ.map_perm, -SitedFieldEmbedding.map_perm, perm_tilde, perm_via d h.on]⟩, fun _ => rfl⟩
  have o : On T (s.sup (· E)) := (On T).finsetSup fun τ _ => τ.on h.on
  obtain ⟨Ω', _, _, j, ρ, H⟩ := Theory.specialise α β (Z := i (s.sup (· E))) ((on_iff Set.countable_empty).2 fun g _ => by rw [hi, perm_via d o])
    (fun t => l (by rw [← h.rk_sup a, ← i.rk_eq, t]; simp))
    (fun ι κ _ _ S X B x b => by
      have := rk_tens (On.indep (on_shift e x) (σ.on (on_tilde (K := K) h.on (on_shift e b))) <| Set.disjoint_union_right.2
        ⟨d.symm.mono_left (Set.image_subset_range ..), Set.disjoint_image_of_injective e.injective disjoint_compl_right⟩)
      rw [← i.rk_eq, tens, i.map_inf] at this
      simpa [hα, hβ, tens, h.rk_tilde (off B)] using this)
    (fun ι _ X => by rw [hα, ← i.map_pow, ← i.map_inf, i.rk_eq, rk_inf_pow (On.indep_compl o (off X)).symm, i.rk_eq, Emb.rk_eq])
    fun ι _ B => by rw [hβ, ← i.map_pow, ← i.map_inf, i.rk_eq, i.rk_eq, h.tight a co _ off, h.rk_sup a]
  refine ⟨Ω', _, ‹_›, j, ρ, fun ι _ X k => eq_of_le_of_rk_le ((H _ _).2 (le_sup_of_le_left ?_)) (by simp), fun τ m q => ?_⟩
  · obtain ⟨S, cS, o⟩ := exists_on X
    obtain ⟨g, f⟩ := Site.exists_extend cS e.injective.injOn
    rw [hα, hβ, h.tilde_of_mem (off X) (shift_eq o f ▸ K.perm_mem g k), map_shift]
  obtain ⟨g, f⟩ := Site.exists_extend h.countable e.injective.injOn
  have : ρ E ≤ j (τ Y) := (H _ _).2 <| by
    rw [hα, hβ, ← a τ m tilde_mem, ← map_shift, shift_eq h.on f, shift_eq h.on' f]
    refine (i.mono (τ.mono (h.le' (d.mono_right (Set.image_congr f ▸ Set.image_subset_range ..))))).trans ?_
    rw [τ.map_sup, i.map_sup, pow_unit]; exact sup_le_sup_left (i.mono (le_sup (f := fun τ : SitedFieldEmbedding L Ω => τ E) m)) _
  exact h.pos.ne' (by rw [← h.rk_eq, h.disjoint.eq_bot_of_le (by simpa [← q] using this), rk_bot])

omit a in
theorem exists_conjugates [Complete Ω] (co : HasComplements L) (σ : SitedFieldEmbedding L Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')), (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s * c = 1 := by
  classical
  by_contra! no
  have step (n : ℕ) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (s : Finset (SitedFieldEmbedding L Ω')),
      (∀ τ ∈ s, Agree K τ (j.comp σ)) ∧ #s = n := by
    induction n with
    | zero => exact ⟨Ω, _, ‹_›, .id Ω, ∅, by simp⟩
    | succ n i =>
      obtain ⟨Ω₁, _, _, j, s, a, rfl⟩ := i
      obtain ⟨Ω₂, _, _, k, ρ, b, n⟩ := h.exists_new a co (no _ _ ‹_› j s a)
      refine ⟨Ω₂, _, ‹_›, k.comp j, insert ρ (s.image k.comp), ?_, ?_⟩
      · rw [forall_mem_insert, forall_mem_image]; exact ⟨b, fun τ m _ _ _ x => by simp [a τ m x]⟩
      · rw [card_insert_of_notMem (by simpa using n), card_image_of_injective _ fun _ _ => by simp [SitedFieldEmbedding.ext_iff]]
  obtain ⟨n, l⟩ := exists_lt_nsmul h.pos 1
  obtain ⟨_, _, _, j, s, a, rfl⟩ := step n
  exact (h.card_le a).not_gt (by simpa using l)

end Split
end GaussianFoundations.Integers.Criterion
