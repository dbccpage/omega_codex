import Gln.GaussianModel.RankTwo.MainComponent.Pencil.RandomColumn
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Copies

noncomputable section
namespace RankTwoForms.Component.Column
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {Θ η d n w A : ℝ}

theorem exists_double {ρ γ R μ c} {C : Cone K ρ γ R μ} (h : C.Multiplies c η) (cR : R.Countable) (Q : Set Site) (cQ : Q.Countable) :
    ∃ R', Disjoint Q R' ∧ Nonempty (Double R R' (C.ker · c) μ η) := by
  obtain ⟨T, g, π, U, cT, d, copy, oπ, oU, large, le, h⟩ := h
  obtain ⟨σ, fix, off⟩ := exists_copy cR cT (cQ.union cR) d
  have e (r) := On.fixed (C.on_ker r c) fix
  refine ⟨σ '' T, by sites, σ * g, σ • π, perm σ U, (C.on_ker · c), (C.exc_ker · c), by sites, by rw [Equiv.Perm.coe_mul, Set.image_comp]; gcongr,
    by simpa only [Laurent.Op.graph_smul] using On.copy oπ fix, On.image oU σ, by simpa, by simpa [opImage] using (move σ).mono le,
    fun r => by simpa [e] using (perm σ).mono (h r).1, fun r => by simpa [e, perm_mul] using ((perm σ).excess_hom_eq ..).trans_le (h r).2.1, fun r => ?_⟩
  obtain ⟨E, o, few, onto⟩ := (h r).2.2
  exact ⟨_, On.image o σ, by simpa, by simpa [opImage, e] using (move σ).mono onto⟩

def col {Ω} (C : Grid K P Ω) (A : P → K.Sub Unit) (ω : Ω) (c : C.γ) (r : C.ρ) : K.Sub Unit := (C.cone ω).ker r c ⊔ A (C.pt ω r c)

theorem swap_van {Ω} (C : Grid K P Ω) (A ω) (c : C.γ) (s : Finset C.ρ) : C.swap.van A ω (no_index {c}) s Θ = van (col C A ω c) Θ s := inf_singleton

variable {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N V : Fam K P I} {S T : I → Set Site}

theorem system (e : 𝓢.Even N.familySample) (o : N.IsSupportedOn S) (i) {α : Type} (z : α → P) : System (S i) (N.source i) (fun r => N.ker i (z r)) (𝓢.w (N.familySample i).rank) :=
  ⟨o.source i, fun _ => Class.inf _ (o.source i) (o.kernel ..), fun _ => inf_le_left, fun r => by rw [← e.rank_eq i (z r)]; simp [Fam.ker, Fam.familySample]⟩

section
variable {Ω : Type} {C : Grid K P Ω} {i : I} {Q : Set Site} (o : N.IsSupportedOn S) (a : Disjoint (S i) Q) (b : Disjoint C.sites Q) (ω : Ω) (c : C.γ)
include o a b

theorem on_col (r) : On Qᶜ (col C (N.ker i) ω c r) := by unfold col Fam.ker; sites [o.source i, o.kernel i, (C.cone ω).on_ker r c]

theorem lies_column (s) : Lies Qᶜ (N.lat i ⊓ van (col C (N.ker i) ω c) Θ s) := Class.inf _ (Lies.compl (o.lies i) a.symm) (lies_van _ _ (on_col o a b ω c))

end

theorem fills_column {i b} (h : 𝓢.grids.Fills (V.familySample i) A b η) : ∀ᶠ C in 𝓢.grids.filter, ∀ c t, C.ρ.mass t ≤ A →
    (1 - η) * (#t * (C.μ * 𝓢.w (V.familySample i).rank)) ≤ 𝓢.grids.mean fun ω => len (V.lat i) (van (col C (V.ker i) ω c) 1 t) := by
  obtain ⟨T, cT, o, o'⟩ := exists_common_sites (V.source i) (V.kernel i)
  obtain ⟨g, a, b⟩ := Samp.exists_perm (V.source i) (V.kernel i)
  filter_upwards [h, 𝓢.grids.off cT, 𝓢.grids.off (cT.image g)] with C h d d' c t l
  convert h t {c} (.inl l) (by simp) using 2
  · simp [mul_assoc]
  ext ω
  refine (len_van_perm 1 g 1 t C.countable cT ((C.cone ω).on_ker · c) o (fun _ => Class.inf _ o (o' _)) d (by simpa)).symm.trans ?_
  simp [Grid.van, Cone.van, van, Fam.familySample, a, b]

theorem mean_swap_len (C : Grid K P 𝓢.grids.Ω) (Y Z : 𝓢.grids.Ω → K.Mod Unit) {ε r} :
    (𝓢.grids.mean fun ω => C.swap.len (Y ω) (Z ω)) ≤ ε * r ↔ C.ρ.ε * (𝓢.grids.mean fun ω => len (Y ω) (Z ω)) ≤ ε * (C.μ * r) := by
  simp only [Grid.len, Weight.const_mul]; rw [div_mul_eq_mul_div, div_le_iff₀' C.pos, mul_left_comm]

theorem determined_iff : 𝓢.grids.swap.Determined 𝒰 N N.lat Θ d ↔ ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∀ c s, d ≤ C.ρ.mass s →
    C.ρ.ε * (𝓢.grids.mean fun ω => len (N.lat i ⊓ van (col C (N.ker i) ω c) Θ s) (van (col C (N.ker i) ω c) Θ univ)) ≤ ε * (C.μ * 𝓢.w (N.familySample i).rank) := by
  simp only [Grids.Determined, eventually_map, swap_van, mean_swap_len]

theorem exists_round {ρ : Axis} (fine : ρ.ε ≤ η) (h : 0 ≤ d) : ∃ p : ℕ, d ≤ p * ρ.ε ∧ p * ρ.ε ≤ d + η := have e := ρ.pos
  ⟨⌈d / ρ.ε⌉₊, (div_le_iff₀ e).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), ← fine]; field_simp; rfl⟩

theorem exists_apart (ρ : Axis) (s : Finset ρ) {m : ℕ} (h : |d| + m * ρ.ε ≤ ρ.mass univ) :
    ∃ u : Finset ρ, #u = m ∧ ∀ t ⊆ u, d ≤ ρ.mass s + ρ.mass t → d ≤ ρ.mass (s ∪ t) := by
  have e := ρ.pos
  obtain l | l := le_or_gt m #sᶜ
  · obtain ⟨u, i, c⟩ := exists_subset_card_eq l
    exact ⟨u, c, fun t j h => by rwa [Axis.mass, card_union_of_disjoint (subset_compl_iff_disjoint_left.1 (j.trans i)), Nat.cast_add, add_mul]⟩
  unfold Axis.mass at *
  obtain ⟨u, -, c⟩ := exists_subset_card_eq (s := (univ : Finset ρ)) (Nat.cast_le.1 (le_of_mul_le_mul_right (le_of_add_le_of_nonneg_right h (abs_nonneg d)) e))
  refine ⟨u, c, fun t _ _ => ?_⟩
  grw [card_univ, ← card_add_card_compl s, l, Nat.cast_add, ← le_abs_self] at h; grw [← subset_union_left]; linarith

theorem hall_condition (det : 𝓢.grids.swap.Determined 𝒰 N N.lat Θ d) (eN : 𝓢.Even N.familySample) (hV : 𝓢.Rect 𝒰 V.familySample A 0) (cS : ∀ i, (S i).Countable)
    (cT : ∀ i, (T i).Countable) (oN : N.IsSupportedOn S) (oV : V.IsSupportedOn T) (dj : ∀ i, Disjoint (S i) (T i)) (Θ0 : 0 ≤ Θ) (n0 : 0 < n) (w0 : 0 < w) (lt : n * w < A) :
    ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∀ c s, d - w ≤ C.ρ.mass s → ∃ u, C.ρ.mass u ≤ A + w + 1 ∧ ∀ Y : 𝓢.grids.Ω → K.Mod Unit,
      (∀ ω, Y ω ≤ N.lat i ⊓ van (col C (N.ker i) ω c) Θ s) → (∀ ω, Lies (T i)ᶜ (Y ω)) →
        (∀ ω, HasRatio (T i) (V.lat i) (n * 𝓢.w (V.familySample i).rank) (Y ω) (van (fun r => col C (N.ker i) ω c r ⊔ V.ker i (C.pt ω r c)) Θ u)) →
          C.ρ.ε * (𝓢.grids.mean fun ω => len (Y ω) (van (col C (N.ker i) ω c) Θ univ)) ≤ ε * (C.μ * 𝓢.w (N.familySample i).rank) := by
  intro ε ε0
  have A0 : 0 < A := lt.trans' (by positivity)
  obtain ⟨x, lo, hi⟩ := exists_between ((div_lt_one A0).2 lt)
  have x1 := sub_pos.2 hi
  have near {f : ℝ → ℝ} {a} (c : Continuous f) (h : f 0 < a) : ∀ᶠ η in 𝓝[>] 0, f η < a := nhdsWithin_le_nhds ((c.tendsto 0).eventually_lt_const h)
  obtain ⟨η, ⟨η0, η1⟩, mul, few, small⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) <| 𝓢.multiplies.and <|
    (near (f := fun η => n * (w + η) - x * (A - η ^ 3 - η)) (a := 0) (by fun_prop) (by simpa [div_lt_iff₀ A0] using lo)).and
      (near (f := fun η => 4 * (Θ + 1) * η * (w + η)) (a := (1 - x) * ε) (by fun_prop) (by simpa using mul_pos x1 ε0))).exists
  filter_upwards [determined_iff.1 det (η * w) (by positivity), hV.fills (η ^ 3) (by positivity)] with i det fills
  filter_upwards [det, fills_column fills, mul, 𝓢.grids.off ((cS i).union (cT i)), 𝓢.grids.fine η0, 𝓢.grids.long (|d| + (A + w + 1))]
    with C det fills mul off ⟨fine, _⟩ ⟨long, _⟩ c s heavy
  have e0 := C.ρ.pos; have μ0 := C.pos; have N0 := eN.rank_pos i
  have x0 : 0 < x := lo.trans' (by positivity)
  obtain ⟨p, p₁, p₂⟩ := exists_round fine w0.le
  obtain ⟨q, q₁, q₂⟩ := exists_round fine (pos_of_mul_pos_right ((sub_neg.1 few).trans' (by positivity)) x0.le).le
  have light : ↑(p + q) * C.ρ.ε ≤ A + w + 1 := by push_cast; linarith [pow_pos η0 3]
  obtain ⟨u, size, apart⟩ := exists_apart (d := d) (m := p + q) C.ρ s (by linarith)
  refine ⟨u, by rwa [Axis.mass, size], fun Y y o ratio => le_of_mul_le_mul_left ?_ x1⟩
  have := mean_len_le (c := x) 𝓢.grids.mean (fun ω => system eN oN i (C.pt ω · c)) (fun ω => system hV.toEven oV i (C.pt ω · c)) C.countable (cS i) (cT i) (dj i) off
    (fun ω => exists_double (mul ω c) C.countable) y o ratio
    (fun t j e => le_of_mul_le_mul_left ((det c _ (apart t j (by rw [Axis.mass.eq_1 _ t, e]; linarith))).trans (by linear_combination η * (C.μ * 𝓢.w (N.familySample i).rank) * p₁)) e0)
    (fun t e => e ▸ fills c t (by rw [Axis.mass, e]; linarith)) size (lt_of_mul_lt_mul_right (by linear_combination few + n * p₂ + x * q₁) e0.le)
    hi.le Θ0 μ0 η0 N0.le (hV.rank_pos i) n0.le
  change _ * (𝓢.grids.mean fun ω => len (Y ω) (van (col C (N.ker i) ω c) Θ univ)) ≤ _ at this
  linear_combination C.ρ.ε * this + C.μ * 𝓢.w (N.familySample i).rank * (4 * (Θ + 1) * η * p₂ + small.le)

end RankTwoForms.Component.Column
