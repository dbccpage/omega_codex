import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.MeanAction
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.IrrationalConstants

namespace SteinbergForms.Functions.Realisation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Pads

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} (ρ : 𝓕.Realisation) {ε : ℝ}

theorem exists_shares (e : 0 < ε) : ∃ δ > 0, ∀ {A V A' V' M' Y : ρ.Ω.Sub Unit} {U T : Set Site} {q : ℝ},
    U.Countable → T.Countable → Disjoint U T → ρ.emb.range A → ρ.emb.range V → ρ.emb.range V' → ρ.emb.range M' → ρ.v.const Y →
      On (U ∪ T)ᶜ A → On (U ∪ T)ᶜ Y → On T V → On Tᶜ A' → On (U ∪ T) V' → 0 < q → 0 < exc ⊤ A → 0 < exc ⊤ V →
        A' ⊔ V' ≤ M' → exc ⊤ A' = exc ⊤ A * q → Mimics ρ.rational U δ q V V' → Mimics ρ.rational U δ q (A ⊔ V) M' →
          ent ρ.rational (sys ⊤ V * sys ⊤ A) ≤ ent ρ.rational (sys ⊤ V) + δ → |exc Y A' - exc Y A * q| ≤ ε * (exc ⊤ A * q) := by
  obtain ⟨θ, p, half, small⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ θ ≤ ε / 9 := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨θ ^ 3 / 8, by positivity, ?_⟩
  rintro A V A' V' M' Y U T q cU cT d fA fV fV' fM y oA oY oV oA' oV' q0 r0 v0 le rank ⟨e₁, total₁, h₁⟩ ⟨e₂, total₂, h₂⟩ absorbs
  have off : On Tᶜ A := by sites
  have mul {N B} (n : On T N) (b : On T B) : exc N (B ⊔ A) = exc N B * exc ⊤ A := by rw [← excess_inf_sup_of_on_compl₂ n b (Class.top _) off, inf_top_eq]
  have mono {X X'} (x : ρ.rational X ∧ On T X) (x' : ρ.rational X' ∧ On T X') (l : X ≤ X') : e₁ X / q ≤ e₁ X' / q ∧
      e₂ X / (exc ⊤ A * q) ≤ e₂ X' / (exc ⊤ A * q) := by
    constructor <;> gcongr <;> apply sub_nonneg.1
    exacts [(abs_nonneg _).trans (h₁ _ _ x'.1 x.1 (On.compl x'.2 d) (On.compl x.2 d) l),
      (abs_nonneg _).trans (h₂ _ _ x'.1 x.1 (On.compl x'.2 d) (On.compl x.2 d) l)]
  rw [sup_comm, mul (Class.top _) oV] at total₂
  obtain ⟨l, rfl, ker, error, hull⟩ := Shares.exists_layer (ρ.emb.comp 𝓕.const).rich_range (Sys.over_sys.2 ⟨ρ.rational.top, trivial, r0⟩) p (by linarith) cT oV v0
    (fun X => e₁ X / q + e₂ X / (exc ⊤ A * q)) (fun _ x _ x' l => add_le_add (mono x x' l).1 (mono x x' l).2)
    (by field_simp; linear_combination 4 * (exc ⊤ A * total₁ + total₂)) absorbs
  obtain ⟨m₁, m₂⟩ := mono ⟨l.bot_mem, l.on_bot⟩ ⟨l.top_mem, l.on_top⟩ l.le_top
  have price := l.layerConstantPricePos
  have m := isMinimiser l.top_mem (div_pos price p).le (l.ker ⊔ A)
  have bot := ρ.rational_le_range l.bot_mem
  have fB : ρ.emb.range l.ker := ker ▸ Class.sup _ fV bot
  rw [sys_mul l.on_top l.on_ker (Class.top _) off, inf_top_eq, Sys.hull_sys, mul l.on_top l.on_ker, div_le_iff₀ (mul_pos l.pos r0), m.eq] at hull
  have h : Shares.Absorbed ρ.rational ρ.v.const ρ.emb.range θ l.price q U l.sites A l.top l.ker (V' ⊔ l.bot) (M' ⊔ l.bot)
      (minimiser ρ.rational (l.price / θ) l.top (l.ker ⊔ A)) :=
    { le := ρ.rational_le, le_field := ρ.rational_le_range, rich := ρ.v.rich, learn := by rintro _ _ _ _ _ ⟨N, -, rfl⟩ ⟨A, -, rfl⟩; exact ρ.le_exc_add_of_forall_rational_for_cost
      θ_pos := p, θ_le := by linarith
      ν_pos := price, q_pos := q0, countable := cU, disjoint := d
      top_mem := l.top_mem, ker_mem := Class.sup _ fV' bot, sum_mem := Class.sup _ fM bot, rel_mem := m.mem
      on := oA, on_top := l.on_top, on_ker := l.on_ker, on_ker' := by sites [l.on_bot]
      on_rel := on_minimiser m.nonneg (On.compl l.on_top d) (Class.sup _ (On.compl l.on_ker d) (On.mono oA (by simp)))
      ker_le := sup_le_sup_right (le_sup_right.trans le) _, rel_le := m.le
      full := (ρ.rawHull_rational (ρ.rational_le_range l.top_mem) fB price.le).trans l.full
      cost := le_trans (by gcongr _ + ?_ * _; exacts [exc_nonneg .., (le_div_iff₀ p).2 (by nlinarith only [half, price])]) hull
      near := fun x o u => (ker ▸ Shares.near_on_layer h₁ l d x o u).trans ((div_le_iff₀ q0).1 (by rw [sub_div]; linarith))
      near_sum := fun x o u => by
        have n := Shares.near_on_layer h₂ l d x o u
        rw [sup_assoc, ← ker, sup_comm A] at n
        refine n.trans ((div_le_iff₀ (mul_pos r0 q0)).1 ?_)
        have := l.pos
        linear_combination error + m₁ + θ * exc l.top l.ker * (half.trans (by norm_num) : θ ≤ 1) }
  have old := (ρ.emb.comp 𝓕.const).rich_range.swaps_iff_le_exchangeable.1 ρ.swaps
  exact (h.share (ρ.emb.comp 𝓕.const).rich_range (old fB) (auxiliaryOperator_mono ρ.rational_le (old fA)) cT l.pos oA'
    (le_sup_of_le_left (le_sup_left.trans le)) rank y oY).trans (by gcongr; linarith)

end SteinbergForms.Functions.Realisation
