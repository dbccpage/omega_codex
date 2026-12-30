import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.RegularKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.UnionsOfAtoms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.NarrowInterval.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.ChainRounding

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First

variable {P ι : Type} [Divisors P] {d k m N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first} {K' : Rounding F.second}
  {B : Bounds d} {g G w : Point} {ω γ : ℝ} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {θ a b : ℚ≥0} {c : Fin m → ℝ}

theorem lifted_le (h : HasLifts F θ m N c ν) (E : Stage F) (le : g + m • θ • ray ≤ G) (σ n) :
    lifted (ν σ n) (E.sheaf n).cx (F.deg g n) / E.unit n ≤ (∑ k, |c k|) * ((d + 1) * term (F.deg G) (⊤ : E.Sub) ⊥ n) := by
  obtain ⟨_, ⟨L⟩⟩ := h.out E
  have pos σ : 0 ≤ lifted (ν σ n) (E.sheaf n).cx (F.deg g n) / E.unit n := by
    let S := (E.sheaf n).twist _ (F.convex_deg g n)
    have := (L.isHeart σ n).rankOf_id (F.convex_deg ..) S
    rw [(E.sheaf n).hilbert_twist, Near.Second.rankOf_eq _ _ S.cx.2 S.cx.2] at this
    exact div_nonneg (le_of_le_of_eq ((L.ρ σ n).nonneg _) this) (E.pos n).le
  have sum := h.sum n ((E.sheaf n).twist _ (F.convex_deg g n)).cx
  rw [show GradedComplexes.hilbert _ = _ from (E.sheaf n).hilbert_twist (F.convex_deg g n)] at sum
  refine (single_le_sum (fun σ _ => pos σ) (mem_univ σ)).trans ?_
  rw [← sum_div, div_le_iff₀ (E.pos n), mul_assoc, sum_mul]
  refine sum.trans_le (sum_le_sum fun k _ => ?_)
  obtain ⟨t, rfl⟩ := exists_add_of_le ((add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => by simp) k.2 : (k.1 + 1) • θ • ray ≤ _)).trans le)
  refine le_of_eq_of_le (congrArg _ (.trans (congrArg (E.sheaf n).hilbert ?_) ((E.sheaf n).hilbert_eq (F.convex_deg (g + (k.1 + 1) • θ • ray) n))))
    (mul_le_mul (le_abs_self _) ?_ ENNReal.toReal_nonneg (abs_nonneg _))
  · rw [F.deg_add, F.deg_nsmul]; exact add_comm ..
  · exact (div_le_iff₀ (E.pos n)).1 ((term_top (E := E) (F.deg (g + (k.1 + 1) • θ • ray)) n).ge.trans
      (term_lower _ (F.convex_deg ..) (by rw [F.deg_add _ t, add_sub_cancel_left]; exact F.convex_deg ..)))

theorem input_of_firsts (good : K.IsGood B) {D E₀ T} (S : FirstSliceChain K ν D E₀ {w} g T k ω γ) (rounds : ∀ j ≤ k, AreRound K ν D K' ((d + 2) * ((d + 1) * K'.ℓ + 2)) {w} g T (S.Z · j) γ)
    (has : (K.both K' S.E).Has g) (mem : lag K' ∈ T) : ∃ R : Input K K' ν D E₀ w g T k ω γ, ∀ Δ, S.Stay Δ → R.Stay Δ := by
  have agree σ {j o} (l : j ≤ k) (x : o .round = 0) (y : o .rest = 0) : Agree (g + o) (.principal (S.Z σ j ⊔ K.rel S.E)) ((K.family S.E).span o (S.J σ j)) := by
    rw [Stage.principal_sup]; exact S.agree σ j l o x y
  have eq σ j : Sub.inner K'.toMult (S.Z σ j ⊔ K.rel S.E) ⊔ (K.both K' S.E).base = (S.Z σ j).inner K'.toMult ⊔ (K.both K' S.E).base := by
    rw [Sub.inner_sup, K.inner_rel, sup_assoc]; exact congrArg _ (sup_of_le_right (le_sup_left (a := K.rel (K'.on S.E))))
  have x : Coordinates (K.on S.E) (((d + 1) * K'.ℓ + 2) • ray) := Classical.ofNonempty
  have quiet j l a m := (rounds j l a m _ mem).2 w (mem_singleton_self w)
  refine ⟨⟨S.E, S.π, S.breadth, S.slope, S.slope_mem, S.slope_succ, S.J, fun σ j => S.Z σ j ⊔ K.rel S.E,
    fun σ => ⟨has, S.isProj σ, S.isDef σ, S.mono σ, S.zero σ, S.last σ k le_rfl, fun _ _ l x => agree σ l x.2 x.3⟩, agree, fun _ _ => le_sup_right, x,
    fun σ j l a m t i => ?_, fun σ j l a m => ?_, fun bounds cancels j l a m => ?_⟩, fun _ h => h⟩
  · refine .sup_rel good (S.isProj σ) (((S.isDef σ j).has.add _).add _) (x.calm_of_eventually_isNear (by simp [ray]) (((rounds j l a m t i).1 σ).mono fun n h => ?_))
      fun e => by simpa only [add_assoc] using S.inside σ j l (Dir.one.by a + Dir.two.by t + e)
    rw [← F.deg_nsmul, ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul, Nat.cast_add, Nat.cast_ofNat]; exact h
  · rw [eq]; exact (quiet j l a m).1 σ
  · simp only [eq]; exact (quiet j l a m).2 bounds cancels

variable (K K' B ν) in
def HasSeconds (g : Point) (Λ : ℝ) (q e : ℕ) (C : ℚ≥0 → ℝ) : Prop := ∀ q' (k : ℕ) ω, k * ω = steep d - (steep d)⁻¹ → ∀ γ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ E₀ : Stage F, IsCone E₀ e C δ →
  ∀ D : ι → Deg H, (∀ n, 0 ≤ (D n).1 ∧ Model.Over.Kills (E₀.M n) (D n) ∧ Transport.Dom (X.self.all.rich H) (F.deg ray n) (D n)) →
    ∀ (𝓢 : Profiles) (Δ : 𝓢.Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.family E)] [∀ ψ E, (Δ ψ).Fits (K.both K' E)],
      (∀ ⦃E g I⦄, (K.family E).Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ (K.family E) g I) →
      ∀ p, 𝓢.Slice (1 / 2) p → ∃ S : Seconds K K' B ν D E₀ g q k ω γ, 𝓢.Slice (1 / 2) fun ψ => p ψ ∧ S.Stay q' Λ (Δ ψ)

set_option maxHeartbeats 400000 in
theorem exists_hasSeconds (good : K.IsGood B) (good' : K'.IsGood B) (both : ∀ E, (K.both K' E).IsGood F.first B ∧ (K.both K' E).IsGood F.second B) (full : F.IsFull)
    (lifts : HasLifts F θ m N c ν) (high : K.ℓ < a) (high' : K'.ℓ < b) : ∃ Λ ≥ (1 : ℝ), ∀ q e C, 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q →
      (∀ T : Finset ℚ≥0, (∀ t ∈ T, t ≤ lag K' + K'.ℓ + 1) → HasFirstSliceChains K ν K' ((d + 2) * ((d + 1) * K'.ℓ + 2)) e C a b {grid q 0 1 1} T) →
        HasSeconds K K' B ν (apex a 1 + b • ray + Dir.two.by (lag K' + K'.ℓ)) Λ q e C := by
  obtain ⟨κ, _, φ, gen⟩ := exists_generating F
  refine ⟨Fintype.card κ + (d + 1), by norm_cast; omega, fun q e C wide firsts q' k ω total γ γp => ?_⟩
  let u := b + (lag K' + K'.ℓ) + 1 + m * θ
  obtain ⟨q₂, r, rp, ε, εp, input⟩ := exists_input both good good' (hasAtoms full K K') gen (narrows both wide) wide q' (step_pos total).1.le γp k
    ((∑ k, |c k|) * ((d + 1) * (|C (a + 1)| * (u ^ e + 1) + 1)))
  have small q : ∀ t ∈ needs K' q, t ≤ lag K' + K'.ℓ + 1 := forall_mem_image₂.2 fun s x i y =>
    (add_le_add (add_le_add le_rfl (div_le_one_of_le₀ (mod_cast mem_Iic.1 x) (by positivity))) (mul_le_mul_left (Nat.cast_le.2 (mem_Iic.1 y)) _)).trans_eq (by rw [lag]; push_cast; ring)
  filter_upwards [Ioc_mem_nhdsGT one_pos, firsts (insert (lag K') (needs K' q' ∪ needs K' q₂))
    ((forall_mem_insert ..).2 ⟨by simp [add_assoc], forall_mem_union.2 ⟨small _, small _⟩⟩) (k * r) (ω / r) (by rw [← total]; push_cast; field_simp) ε εp]
    with δ i firsts E₀ cone D lies 𝓢 Δ _ _ concave p slice
  obtain ⟨S, rounds, slice⟩ := firsts E₀ cone D lies 𝓢 Δ concave p slice _ one_half_pos
  obtain ⟨R, stay⟩ := input_of_firsts good S rounds (fun i => by cases i <;> simp [Rounding.both, apex, ray, high, high', high'.pos]) (mem_insert_self ..)
  obtain ⟨ψ, h, -⟩ := slice.most one_half_lt_one.le
  refine (input R (by simp [apex, ray]) (subset_union_left.trans (subset_insert ..)) (subset_union_right.trans (subset_insert ..)) (fun σ s x t y => ?_) Δ ψ (stay _ h.2)).imp
    fun _ k => slice.mono fun ψ h => ⟨h.1, k ψ (stay _ h.2)⟩
  have le : C (a + 1) * (u ^ e + δ) ≤ |C (a + 1)| * (u ^ e + 1) := mul_le_mul (le_abs_self _) (add_le_add le_rfl i.2) (add_nonneg (by positivity) i.1.le) (abs_nonneg _)
  refine ((Sub.tendsto_size ..).eventually_le_const (((cone (a + 1) u).trans le).trans_lt (lt_add_one _))).mono fun n l =>
    (lifted_le (G := apex (a + 1) 1 + u • ray) lifts E₀ (fun i => ?_) σ n).trans (by gcongr)
  have v : b + θ * m ≤ u := add_le_add (le_self_add.trans le_self_add) (mul_comm ..).le
  cases i <;> simp [apex, ray, x, v]; simpa [u, mul_comm]

end FormsAsCovers.Summit.Products.Second
