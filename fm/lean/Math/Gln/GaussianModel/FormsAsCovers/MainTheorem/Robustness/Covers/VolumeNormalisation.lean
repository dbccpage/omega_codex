import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ThickLatticeImages

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal

variable {P K ι : Type} [Divisors P] [OpField K] {d e : ℕ} {X : Summit.Model P d} {𝓨 : Blur.True.Polarised K Unit e} {distant : Bool} {W : Widths X distant} {Q : ℕ → P → ℝ} {f : 𝓨.F →ₒ X.self.Fn}
  {R V : ι → Type} [∀ q, Ring (R q)] {T : Bridge.Limit R} [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] {α : Robustness.Bridge.Action X.self.Fn V T} {c : LevelIndexing ι}

theorem sub_congr {A B : ∀ q, Submodule (R q) (V q)} (h : ∀ᶠ q in T.𝒰, A q = B q) : α.sub A = α.sub B :=
  (α.sub_mono (bot_unique (ultralimit_le (h.mono fun q e => ((T.ℓ q).eq_zero e.le).le)))).antisymm (α.sub_mono (bot_unique (ultralimit_le (h.mono fun q e => ((T.ℓ q).eq_zero e.ge).le))))

theorem IsThick.congr [NeZero e] {𝒢 m A B} (h : IsThick W Q f α 𝒢 m A) (k : ∀ᶠ q in T.𝒰, ∀ t, B t q = A t q) : IsThick W Q f α 𝒢 m B :=
  ⟨fun _ _ z t => bot_unique ((ultralimit_mono (k.mono fun q e => by simp only [e, le_rfl])).trans (h.keeps z t).le), fun _ _ _ _ t m => by
    simpa only [spanOn, fun t => sub_congr (α := α) (k.mono fun _ e => e t)] using h.le t m⟩

theorem exists_cut [NeZero e] {act Γ Γ'} (L : W.Lattices (V := V) Q c T.𝒰 T.ℓ act Γ) (holds : W.Holds f 𝓨.tower Q) {p : ι → Prop} (h : ∀ᶠ q in T.𝒰, p q)
    (late : ∀ q, p q → ∀ D, Γ' D q = Γ D q) (early : ∀ q, ¬p q → ∀ D, Γ' D q = ⊥) : ∃ L' : W.Lattices Q c T.𝒰 T.ℓ act Γ', L'.ambient holds = L.ambient holds := by
  refine ⟨⟨L.runs, fun {D D' s q} m => ?_, fun t => ne_top_of_le_ne_top (L.finite t) (ultralimit_mono (h.mono fun q k => (T.ℓ q).mono_left (late q k _).le)),
    fun t δ z => (L.steady t δ z).imp fun ε => .imp_right fun l => (h.and l).mono fun q ⟨k, l⟩ => by simpa only [LevelIndexing.row, late q k] using l⟩, ?_⟩
  · by_cases k : p q
    exacts [by simpa only [late q k] using L.maps m, by simp [early q k]]
  unfold Widths.Lattices.ambient; congr 1
  exact funext fun t => sub_congr (h.mono fun q k => late q k _)

theorem HasVolumes.rescale {𝒰 : Ultrafilter ι} {B} {v v' : ι → ℝ} {μ κ : ℝ} (h : HasVolumes e W Q c 𝒰 B v μ) (k : ∀ᶠ q in 𝒰, 0 < v' q ∧ v' q ≤ v q ∧ v q ≤ κ * v' q) :
    ∃ μ' ≤ κ * μ, HasVolumes e W Q c 𝒰 B v' μ' := by
  obtain ⟨r, ⟨one, le⟩, lim : Tendsto (fun q => v q / v' q) 𝒰 _⟩ := (isCompact_Icc (a := 1) (b := κ)).ultrafilter_le_nhds (𝒰.map fun q => v q / v' q)
    (le_principal_iff.2 (k.mono fun q ⟨z, a, b⟩ => ⟨(one_le_div z).2 a, (div_le_iff₀ z).2 b⟩))
  have r0 := one_pos.trans_le one
  have mul : ∀ᶠ q in 𝒰, ∀ x, x / v' q = v q / v' q * (x / v q) := k.mono fun q ⟨z, l, _⟩ x => by have := z.trans_le l; field_simp
  have key (x : ι → ℝ) : ulim 𝒰 (fun q => .ofReal (x q / v' q)) = .ofReal r * ulim 𝒰 fun q => .ofReal (x q / v q) :=
    ultralimit_eq_iff_tendsto.2 ((ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal lim) (.inl (by positivity)) (tendsto_ultralimit₂ _ _) (.inr ENNReal.ofReal_ne_top)).congr'
      ((k.and mul).mono fun q ⟨⟨z, l, _⟩, e⟩ => by dsimp only; rw [e (x q), ENNReal.ofReal_mul (div_nonneg (z.le.trans l) z.le)]))
  refine ⟨r * μ, mul_le_mul_of_nonneg_right le h.pos.le, mul_pos r0 h.pos, ⟨fun z => ?_, fun z => ?_⟩, fun {a x} z lt => ?_⟩
  · rw [ENNReal.ofReal_mul r0.le, mul_assoc]; exact (mul_le_mul_right (h.volumes.lower z) _).trans (key _).ge
  · simpa only [key, ENNReal.ofReal_mul r0.le, mul_assoc] using ENNReal.Tendsto.const_mul (a := .ofReal r) (h.volumes.upper z) (.inr ENNReal.ofReal_ne_top)
  obtain ⟨y, low, lt⟩ := exists_between ((div_lt_iff₀' r0).2 (lt.trans_eq (mul_assoc ..)))
  refine (h.big z lt).imp fun j h => ?_
  filter_upwards [h, mul, lim.eventually_const_lt r0, (lim.mul_const y).eventually_const_lt ((div_lt_iff₀' r0).1 low)] with q h e z l
  rw [e]; exact l.trans (mul_lt_mul_of_pos_left h z)

end FormsAsCovers.Summit.Robustness.Covers
