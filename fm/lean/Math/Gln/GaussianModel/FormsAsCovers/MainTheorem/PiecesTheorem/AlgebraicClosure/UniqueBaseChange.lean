import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Sections

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers RankTwoForms.Slopes Filter Topology
open Grand (Arith)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {F : CoverField L} [IsCover F] {k : SubField Ω} {σ τ : SitedFieldEmbedding F.Sq Ω}

theorem exists_minimiser {Λ : ℝ} {N : Ω.Sub Unit} (l : 0 ≤ Λ) (n : k N) (A) : ∃ K, IsMinimiser k Λ N A K := ⟨_, isMinimiser n l A⟩

variable (k σ) in
def KeepsHulls : Prop := ∀ (B : F.Sq.Sub Unit) ⦃Λ⦄, 0 < Λ → rawHull F.sqConsts Λ ⊤ B ≤ rawHull k Λ ⊤ (σ B)

namespace KeepsHulls

variable [Plenty k] (h : KeepsHulls k σ) (h' : KeepsHulls k τ) (const : F.sqConsts ≤ k.preimage σ)
include h const

section

variable (same : ∀ ⦃ι : Type⦄ [Finite ι] ⦃C : F.Sq.Sub ι⦄, F.sqConsts C → τ C = σ C)
include h' same

theorem rk_le_unit (A : F.Sq.Sub Unit) {X} (x : k X) : rk (τ A ⊓ X) ≤ rk (σ A ⊓ X) := by
  obtain e | l := (rk_le_one A).eq_or_lt
  · simp [show A = ⊤ from rk_eq_card.1 (by simpa)]
  have ρ := sub_pos.2 l
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, η0, (η1 : η ≤ _), (tiny : η ≤ _)⟩ := exists_small ((small (ε := 1 / 16) id).and (small (ε := ε / 64) id))
  obtain ⟨T, T0, few⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun b => ((Surface.self F).curve b).eventually_tilt A (η := η ^ 2 * (1 - rk A)) (by positivity))).exists
  obtain ⟨R, c, oA, oX⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
  obtain ⟨K, n, oK, -, f⟩ := (Surface.self F).exists_fits T0 η0 η1 l (few · |>.le) c
  change On Rᶜ K at oK; change Fits F.sqConsts K n _ A at f
  have n0 := f.pos; have r := sub_pos.2 f.lt
  have : Plenty F.sqConsts := ⟨Exact.rich _, mem_of_exact₂ _⟩
  obtain ⟨Γ, a⟩ := exists_minimiser (Λ := 2 * n) (by positivity) F.sqConsts.top (A ⊔ K)
  obtain ⟨Δ, d, oΔ, b⟩ : ∃ Δ, F.sqConsts Δ ∧ On Rᶜ Δ ∧ exc ⊤ Δ + 2 * n * exc Δ K ≤ (1 + 16 * η) * (n * (1 - rk K)) := by
    obtain ⟨Δ, b⟩ := exists_minimiser (Λ := 2 * n) (by positivity) F.sqConsts.top K
    obtain ⟨g, fix, o⟩ := Maass.exists_perm_off c oK Δ
    have le := le_rawHull_right (k := F.sqConsts) (Λ := 2 * n) (by positivity) f.indep
    rw [pow_unit, Nat.card_unique, Nat.cast_one, b.eq, ← (perm g).excess_hom_eq Δ, fix, excess_top_unit, ← (perm g).rk_eq Δ, ← excess_top_unit (perm g Δ)] at le
    exact ⟨_, F.sqConsts.perm_mem g b.mem, o, le_of_mul_le_mul_left (by linear_combination le + f.few) ρ⟩
  have low {σ : SitedFieldEmbedding F.Sq Ω} (h : KeepsHulls k σ) {Y S} (o : On R Y) (s : k S) :
      (1 - rk Y - 16 * η) * (n * (1 - rk K)) ≤ 1 - rk S + n * exc S (Y ⊔ σ K) := by
    have le := (le_rawHull_right (k := k) n0.le (On.indep_compl o (σ.on oK))).trans (rawHull_le n0.le s)
    rw [pow_unit, Nat.card_unique, Nat.cast_one, excess_top_unit] at le
    have := sub_nonneg.2 (rk_le_one Y)
    linear_combination le + (1 - rk Y) * (f.fair + h K n0) + 16 * η * (n * (1 - rk K)) * rk_nonneg Y
  have miss (σ : SitedFieldEmbedding F.Sq Ω) : exc (σ Γ) (σ A ⊔ σ K) + exc (σ Δ ⊔ X) (X ⊔ σ K) = exc Γ (A ⊔ K) + exc Δ K * (1 - rk X) := by
    rw [sup_comm X, excess_sup_sup_of_indep (On.indep_compl oX (σ.on oΔ)).symm (On.indep_compl oX (σ.on oK)).symm, ← Hom.map_sup, Emb.excess_hom_eq, Emb.excess_hom_eq]
  have g : k (σ Γ) := const a.mem; have y : k (σ Δ ⊔ X) := Class.sup _ (show k (σ Δ) from const d) x
  have meet := low h (Class.inf _ (σ.on oA) oX) (Class.inf _ g y)
  have join := low h' (Class.sup _ (τ.on oA) oX) (Class.sup _ g y)
  have split := inf_sup_pow (On.indep_compl (σ.on oA) (σ.on oK)) (On.indep_compl oX (σ.on oK))
  rw [pow_unit] at split
  grw [split, excess_inf_le₂, excess_mono₃ inf_le_left (le_refl (σ A ⊔ σ K)), excess_mono₃ (inf_le_right (a := σ Γ)) (le_refl (X ⊔ σ K)), miss] at meet
  have : exc (σ Γ ⊔ (σ Δ ⊔ X)) (τ A ⊔ X ⊔ τ K) ≤ exc Γ (A ⊔ K) + exc Δ K * (1 - rk X) := by
    rw [← miss τ, same a.mem, same d]
    exact (excess_sup_le₂ ..).trans (add_le_add (excess_mono₃ le_rfl (by order)) (excess_mono₃ le_rfl (by order)))
  have big := a.eq.symm.trans_le f.few
  have rank := (On.indep_compl oX (σ.on oΔ)).symm.rk_sup
  have sum := rk_sup_add_inf (τ A) X
  rw [excess_top_unit] at big b
  rw [Emb.rk_eq] at rank sum
  have co := sub_nonneg.2 (rk_le_one X)
  refine le_of_mul_le_mul_right ?_ (mul_pos n0 r)
  linear_combination meet + join + n * this + big + (1 - rk X) * b - rk_sup_add_inf (σ Γ) (σ Δ ⊔ X) - rank - σ.rk_eq Γ +
    n * (1 - rk K) * (sum + 64 * tiny + 16 * η * (rk_nonneg A + rk_nonneg X))

theorem rk_le (A : F.Sq.Sub ι) {X} (x : k X) : rk (τ A ⊓ X) ≤ rk (σ A ⊓ X) := by
  cases isEmpty_or_nonempty ι
  · simp [show A = ⊤ by ext x; simp [Subsingleton.elim x 0]]
  obtain ⟨R, c, oA, oX⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
  obtain ⟨Φ, p, m, o⟩ := (Exact.rich F.sqConsts).ample.exists_packing ι c
  have e (σ : SitedFieldEmbedding F.Sq Ω) : rk (σ (pack Φ A) ⊓ pack (σ Φ) X) = rk (σ A ⊓ X) / Nat.card ι := by
    have q : IsPacking (σ Φ) := p.hom σ.toHom
    rw [← q.rk_pack (On.indep_compl (Class.inf _ (σ.on oA) oX) (σ.on o)), q.packs.pack_inf]; simp [pack]
  have := h.rk_le_unit h' const same (pack Φ A) (Class.pack _ (show k (σ Φ) from const m) x)
  rwa [e σ, ← same m, e τ, div_le_div_iff_of_pos_right (by simp)] at this

end

theorem isGeneric : IsGeneric k σ := by
  refine ⟨Plenty.rich, fun C => const (F.sqConst.range_self C), fun s t A X x => ?_⟩
  have fix s t ⦃ι : Type⦄ [Finite ι] ⦃C : F.Sq.Sub ι⦄ : F.sqConsts C → F.flows s t C = C := by rintro ⟨C, -, rfl⟩; simp
  have h' : KeepsHulls k (σ.comp (F.flows s t)) := fun B Λ p => le_trans (le_rawHull fun C c => (rawHull_le p.le c).trans_eq
    (by rw [← (F.flows s t).excess_hom_eq C, fix s t c])) (h (F.flows s t B) p)
  exact (h.rk_le h' const (fun _ _ _ c => congrArg (σ ·) (fix s t c)) A x).antisymm
    (h'.rk_le h (fun _ _ C c => show k (σ (F.flows s t C)) from (fix s t c).symm ▸ const c) (fun _ _ _ c => congrArg (σ ·) (fix s t c).symm) A x)

end KeepsHulls

theorem IsGeneric.of_shadow [Products Ω] [Exact k] (const : F.sqConsts ≤ k.preimage σ)
    (h : ∀ a : Op Ω, k a.graph → ∀ x : Op F.Sq, ∀ ε > 0, ∃ b : Op F.Sq, F.sqConsts b.graph ∧ ‖a‖ ≤ ‖b‖ + ε ∧ ‖x * b‖ ≤ ‖OpHom.ofFEmb σ x * a‖ + ε) :
    IsGeneric k σ := by
  have : Plenty k := ⟨Exact.rich _, mem_of_exact₂ _⟩
  refine KeepsHulls.isGeneric (fun B Λ p => le_rawHull fun N n => le_of_forall_pos_le_add fun ε q => ?_) const
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt q (1 + Λ)
  obtain ⟨a, rfl⟩ := Grand.Volume.exists_range k n
  obtain ⟨x, rfl⟩ := Grand.Volume.exists_ker B
  obtain ⟨b, m, big, le⟩ := h _ ((Grand.Volume.const_iff k).2 ⟨a, rfl⟩) x δ δ0
  obtain ⟨b, rfl⟩ := (Grand.Volume.const_iff _).1 m
  grw [rawHull_le p.le (Grand.Volume.const_range _ b), show σ x.ker = (OpHom.ofFEmb σ x).ker by simp [Op.ker]]
  simp only [Grand.Volume.exc_range_ker_eq_norm_mul, excess_top_unit, Op.rk_range]
  linear_combination big + Λ * le + tiny

end FormsAsCovers.Summit.Closed
