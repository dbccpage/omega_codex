import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.IrrationalConstants.Bounds
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.IrrationalConstants.AbsorbingLayers
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField

namespace SteinbergRankThree.Pads.Shares
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

theorem near_on_layer {Ω : Lin} [Tensor Ω] {k : SubField Ω} {θ q : ℝ} {U : Set Site} {A B Y : Ω.Sub Unit} {e : Ω.Sub Unit → ℝ}
    (h : ∀ Y Y', k Y → k Y' → On Uᶜ Y → On Uᶜ Y' → Y' ≤ Y → |exc Y B - exc Y' B - (exc Y A - exc Y' A) * q| ≤ e Y - e Y')
    (l : Stars.Layer k θ) (d : Disjoint U l.sites) (y : k Y) (o : On Uᶜ Y) (le : Y ≤ l.top) :
    |exc Y (B ⊔ l.bot) - exc Y (A ⊔ l.bot) * q| ≤ e l.top - e l.bot := by
  have bot := On.compl l.on_bot d
  have a := h _ _ (k.sup y l.bot_mem) l.bot_mem (Class.sup _ o bot) bot le_sup_right
  have b := (abs_nonneg _).trans (h _ _ l.top_mem (k.sup y l.bot_mem) (On.compl l.on_top d) (Class.sup _ o bot) (sup_le le l.le_top))
  simp only [excess_sup_eq_add₅, add_sub_cancel_left] at a
  linarith

end SteinbergRankThree.Pads.Shares

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Pads

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} {ε : ℝ}

theorem Setting.exists_shares (R : v.Setting Φ) (e : 0 < ε) : ∃ δ > 0, ∀ {A V A' V' M' Y : Ω.Sub Unit} {U T : Set Site} {q : ℝ},
    U.Countable → T.Countable → Disjoint U T → R.field A → R.field V → R.field V' → R.field M' → v.const Y →
      On (U ∪ T)ᶜ A → On (U ∪ T)ᶜ Y → On T V → On Tᶜ A' → On (U ∪ T) V' → 0 < q → 0 < exc ⊤ A → 0 < exc ⊤ V →
        A' ⊔ V' ≤ M' → exc ⊤ A' = exc ⊤ A * q → Mimics R.const U δ q V V' → Mimics R.const U δ q (A ⊔ V) M' →
          ent R.const (sys ⊤ V * sys ⊤ A) ≤ ent R.const (sys ⊤ V) + δ → |exc Y A' - exc Y A * q| ≤ ε * (exc ⊤ A * q) := by
  obtain ⟨θ, p, half, small⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ θ ≤ ε / 9 := ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨θ ^ 3 / 8, by positivity, ?_⟩
  rintro A V A' V' M' Y U T q cU cT d fA fV fV' fM y oA oY oV oA' oV' q0 r0 v0 le rank ⟨e₁, total₁, h₁⟩ ⟨e₂, total₂, h₂⟩ absorbs
  have off : On Tᶜ A := by sites
  have mul {N B} (n : On T N) (b : On T B) : exc N (B ⊔ A) = exc N B * exc ⊤ A := by rw [← excess_inf_sup_of_on_compl₂ n b (Class.top _) off, inf_top_eq]
  have mono {X X'} (x : R.const X ∧ On T X) (x' : R.const X' ∧ On T X') (l : X ≤ X') : e₁ X / q ≤ e₁ X' / q ∧
      e₂ X / (exc ⊤ A * q) ≤ e₂ X' / (exc ⊤ A * q) := by
    constructor <;> gcongr <;> apply sub_nonneg.1
    exacts [(abs_nonneg _).trans (h₁ _ _ x'.1 x.1 (On.compl x'.2 d) (On.compl x.2 d) l),
      (abs_nonneg _).trans (h₂ _ _ x'.1 x.1 (On.compl x'.2 d) (On.compl x.2 d) l)]
  rw [sup_comm, mul (Class.top _) oV] at total₂
  obtain ⟨l, rfl, ker, error, hull⟩ := Shares.exists_layer R.rich (Sys.over_sys.2 ⟨R.const.top, trivial, r0⟩) p (by linarith) cT oV v0
    (fun X => e₁ X / q + e₂ X / (exc ⊤ A * q)) (fun _ x _ x' l => add_le_add (mono x x' l).1 (mono x x' l).2)
    (by field_simp; linear_combination 4 * (exc ⊤ A * total₁ + total₂)) absorbs
  obtain ⟨m₁, m₂⟩ := mono ⟨l.bot_mem, l.on_bot⟩ ⟨l.top_mem, l.on_top⟩ l.le_top
  have price := l.layerConstantPricePos
  have m := isMinimiser l.top_mem (div_pos price p).le (l.ker ⊔ A)
  have bot := R.le l.bot_mem
  have fB : R.field l.ker := ker ▸ Class.sup _ fV bot
  rw [sys_mul l.on_top l.on_ker (Class.top _) off, inf_top_eq, Sys.hull_sys, mul l.on_top l.on_ker, div_le_iff₀ (mul_pos l.pos r0), m.eq] at hull
  have h : Shares.Absorbed R.const v.const R.field θ l.price q U l.sites A l.top l.ker (V' ⊔ l.bot) (M' ⊔ l.bot)
      (minimiser R.const (l.price / θ) l.top (l.ker ⊔ A)) :=
    { le := R.const_le, le_field := R.le, rich := v.rich, learn := R.le_exc_add_mul_exc_of_const_for_cost R.values
      θ_pos := p, θ_le := by linarith
      ν_pos := price, q_pos := q0, countable := cU, disjoint := d
      top_mem := l.top_mem, ker_mem := Class.sup _ fV' bot, sum_mem := Class.sup _ fM bot, rel_mem := m.mem
      on := oA, on_top := l.on_top, on_ker := l.on_ker, on_ker' := by sites [l.on_bot]
      on_rel := on_minimiser m.nonneg (On.compl l.on_top d) (Class.sup _ (On.compl l.on_ker d) (On.mono oA (by simp)))
      ker_le := sup_le_sup_right (le_sup_right.trans le) _, rel_le := m.le
      full := (R.rawHull_eq R.values (R.le l.top_mem) fB price.le).trans l.full
      cost := le_trans (by gcongr _ + ?_ * _; exacts [exc_nonneg .., (le_div_iff₀ p).2 (by nlinarith only [half, price])]) hull
      near := fun x o u => (ker ▸ Shares.near_on_layer h₁ l d x o u).trans ((div_le_iff₀ q0).1 (by rw [sub_div]; linarith))
      near_sum := fun x o u => by
        have n := Shares.near_on_layer h₂ l d x o u
        rw [sup_assoc, ← ker, sup_comm A] at n
        refine n.trans ((div_le_iff₀ (mul_pos r0 q0)).1 ?_)
        have := l.pos
        linear_combination error + m₁ + θ * exc l.top l.ker * (half.trans (by norm_num) : θ ≤ 1) }
  have old := R.rich.swaps_iff_le_exchangeable.1 R.swaps
  exact (h.share R.rich (old fB) (auxiliaryOperator_mono R.const_le (old fA)) cT l.pos oA'
    (le_sup_of_le_left (le_sup_left.trans le)) rank y oY).trans (by gcongr; linarith)

end SteinbergRankThree.Surface.Var
