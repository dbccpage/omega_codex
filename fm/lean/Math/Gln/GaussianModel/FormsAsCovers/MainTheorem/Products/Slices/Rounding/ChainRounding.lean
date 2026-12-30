import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.SignAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.StepEmbedding

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first}
  {K' : Rounding F.second} {b : Bounds d} {g : Point} {ω γ : ℝ}

theorem exists_sorted {E : Stage F} {𝒟 : Family E} (fine : 𝒟.IsFine) {Z : ℕ → E.Part} (mono : Monotone Z) (zero : Agree g 𝒟.bot (Z 0)) (h : ∀ j ≤ k, ∃ J, 𝒟.Def g J ∧ Agree g (Z j) J) :
    ∃ J : ℕ → E.Part, (∀ j, 𝒟.Def g (J j)) ∧ Monotone J ∧ J 0 = 𝒟.bot ∧ (∀ j ≥ k, J j = J k) ∧ ∀ j ≤ k, Agree g (J j) (Z j) := by
  choose! I i a using h
  let J (j : ℕ) : E.Part := j.rec 𝒟.bot fun j A => A ⊔ I (j + 1)
  have key j (l : j ≤ k) : 𝒟.Def g (J j) ∧ Agree g (J j) (Z j) := by
    induction j with
    | zero => exact ⟨.bot (i 0 l).has, zero⟩
    | succ j h => exact ⟨(h (by omega)).1.sup (i _ l), ((h (by omega)).2.sup (a _ l).symm).trans (.of_eq (sup_of_le_right (mono j.le_succ)))⟩
  exact ⟨fun j => J (min j k), fun j => (key _ (min_le_right ..)).1, (monotone_nat_of_le_succ (f := J) fun _ => le_sup_left).comp (monotone_id.min monotone_const),
    congrArg J (Nat.zero_min k), fun j l => congrArg J (by omega), fun j l => by simpa only [min_eq_left l] using (key j l).2⟩

variable (both : ∀ E, (K.both K' E).IsGood F.first b ∧ (K.both K' E).IsGood F.second b)
include both

theorem exists_suits (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (E) : ∃ U, (K.both K' E).Suits U q := by
  let U : Setup F := ⟨b.C, fun r _ _ => 3 * 2 ^ (r + 1), 0, fun _ _ _ => rfl, by simp, 0⟩
  exact ⟨U, K.isFine_both K' E, List.forall_mem_cons.2 ⟨(both E).1.isReg, List.forall_mem_singleton.2 (both E).2.isReg⟩, wide⟩

theorem eventually_embeds (q : ℕ) : ∀ᶠ n in atTop, ∀ a ≤ q, ∃ m ≤ n, ∀ E, (K.both K' E).Embeds .one (3 * (d + 1))⁻¹ (a / q) m := (Set.finite_Iic q).eventually_all.2 fun a l => by
  obtain ⟨m, h⟩ := b.exists_embeds (t := a / q) (μ := (3 * (d + 1))⁻¹) F.r₁ (by positivity) (div_le_one_of_le₀ (Nat.cast_le.2 l) (by positivity))
  exact (eventually_ge_atTop m).mono fun _ l => ⟨m, l, fun E => h (x := F.first) (K.isFine_both K' E) (both E).1 rfl⟩

set_option maxHeartbeats 400000 in
theorem exists_input (good : K.IsGood b) (good' : K'.IsGood b) (atoms : HasAtoms K K') {φ : κ → F.Monomial (Dir.two.by 1)} (gen : Generating φ) (narrows : Narrows K K' q)
    (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (q' : ℕ) (ωp : 0 ≤ ω) (γp : 0 < γ) (k : ℕ) (m : ℝ) : letI o := Dir.two.by (lag K' + K'.ℓ)
    ∃ q₂, ∃ r > (0 : ℕ), ∃ γ₁ > 0, ∀ {ν D E₀ g T} (S : Input K K' ν D E₀ (grid q 0 1 1) g T (k * r) (ω / r) γ₁), g .slow = 1 → needs K' q' ⊆ T → needs K' q₂ ⊆ T →
      (∀ σ, ∀ s ≤ 1, ∀ t ≤ 1, ∀ᶠ n in F.𝒰, lifted (ν σ n) (E₀.sheaf n).cx (F.deg (g + o + (Dir.one.by s + Dir.two.by t)) n) / E₀.unit n ≤ m) →
      ∀ {Ψ : Type} (Δ : Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.family E)] [∀ ψ E, (Δ ψ).Fits (K.both K' E)] ψ₀, S.Stay (Δ ψ₀) →
        ∃ R : Seconds K K' b ν D E₀ (g + o) q k ω γ, ∀ ψ, S.Stay (Δ ψ) → R.Stay q' (Fintype.card κ + (d + 1)) (Δ ψ) := by
  obtain ⟨q₂, η, ηp, narrows⟩ := narrows.exists_test (b.size ^ 2 * m) γp
  obtain ⟨n, emb, emb₂⟩ := ((eventually_embeds both q').and (eventually_embeds both q₂)).exists
  have np : (0 : ℝ) < 3 * d + 4 + 2 * n := by positivity
  obtain ⟨δ, δp, δγ, δη⟩ : ∃ δ > 0, δ + δ ≤ γ / (3 * d + 4 + 2 * n) ∧ δ + δ ≤ η / (3 * d + 4 + 2 * n) :=
    ⟨_, half_pos (lt_min (div_pos γp np) (div_pos ηp np)), le_min_iff.1 (add_halves _).le⟩
  obtain ⟨r, rp, mesh⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat ω).const_mul 2).mul_const (b.size ^ 2 * m)).eventually_le_const (u := δ) (by simpa))).exists
  have tiny {f : ℝ → ℝ} {u} (p : f 0 < u) (c : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ u := nhdsWithin_le_nhds ((c.tendsto 0).eventually_le_const p)
  obtain ⟨ε, εp, εγ, εη, εδ, small⟩ := (eventually_mem_nhdsWithin.and ((tiny (f := id) (u := γ / 3) (by simpa)).and ((tiny (f := id) ηp).and ((tiny (f := (almostExactnessConstant d * ·)) (u := δ) (by simpa)).and
    (tiny (f := fun x => ((k * r : ℕ) * (steep d + 3) + 1) * ((d + 1) * ((almostExactnessConstant d + 1) * x))) (u := δ) (by simpa)))))).exists
  refine ⟨q₂, r, rp, ε, εp, fun {ν D E₀ g T} S one rows rows₂ size Ψ Δ _ _ ψ₀ stay => ?_⟩
  obtain ⟨E, c, prep, defs⟩ := atoms.exists_shown (J := fun x : Bool × Fin (k + 1) => S.J x.1 (x.2 * r)) (fun _ => (S.chain _).isDef _) (lag K')
  have flat := flat_two (lag K' + K'.ℓ)
  have le {j} (l : j ≤ k) := Nat.mul_le_mul_right r l
  have size' σ := size σ 0 zero_le_one
  simp only [show Dir.one.by 0 = 0 by simp, zero_add] at size'
  choose J isDef mono zero last same using fun σ => exists_sorted (k := k) (K.isFine_both K' E) (Z := fun j => shown K' c g (Dir.two.by (lag K' + K'.ℓ)) (S.J σ (j * r)))
    (fun _ _ l => (S.chain σ).shown_mono c _ (Nat.mul_le_mul_right r l)) (g := g + Dir.two.by (lag K' + K'.ℓ)) 
    (by rw [zero_mul, (S.chain σ).zero]; exact shown_bot c ((S.chain σ).def_rel S.E _).has)
    fun j l => defs (σ, ⟨j, Nat.lt_succ_of_le l⟩)
  have ends (R : Seconds K K' b ν D E₀ (g + Dir.two.by (lag K' + K'.ℓ)) q k ω γ) (c : Lat.Copy S.E R.E) (prep : c.IsPrepared) (slope : ∀ j, S.slope (j * r) = R.slope j)
      (same : ∀ σ, ∀ j ≤ k, Agree (g + Dir.two.by (lag K' + K'.ℓ)) (R.J σ j) (shown K' c g (Dir.two.by (lag K' + K'.ℓ)) (S.J σ (j * r)))) ψ (stay : S.Stay (Δ ψ)) :
      R.Stay q' (Fintype.card κ + (d + 1)) (Δ ψ) := fun E' f σ j l => by
    have a j l := shown_trans ((S.chain σ).isDef _) flat (R.isDef σ j) (same σ j l) f
    have := S.isEnd good good' gen stay rows (fun a l => (emb a l).imp fun _ => .imp_right (· E')) εp.le (by positivity) (by linarith) ((add_le_add mesh small).trans δγ) rfl
      (size' σ) (prep.trans f) (le l) ((f.both K K').isDef (R.isDef σ j)) (a j l) (a k le_rfl)
    rwa [mul_div_cancel₀ _ np.ne', slope] at this
  have slow : (g + Dir.two.by (lag K' + K'.ℓ)) .slow = 1 := by simpa
  refine ⟨⟨E, fun j => S.slope (j * r), fun j l => S.slope_mem _ (le l), fun j l => ?_, J, isDef, mono, zero, last, fun {τ A} narrow cancels t i bounds j l => ?_, fun {τ A} σ bounds => ?_,
    fun σ t _ => S.size good good' c le_rfl flat (flat_two t) (same σ k le_rfl)⟩, ends _ c prep (fun _ => rfl) same⟩
  · have step i (m : i ∈ range r) := S.slope_succ (j * r + i) (by nlinarith [mem_range.1 m])
    have eq : ∑ i ∈ range r, (S.slope (j * r + i + 1) - S.slope (j * r + i)) = S.slope (j * r + r) - S.slope (j * r) := sum_range_sub (S.slope <| j * r + ·) r
    simp only [add_one_mul, ← eq]
    exact ⟨sum_nonneg (step · · |>.1), (sum_le_sum (step · · |>.2)).trans_eq (by simp; field_simp)⟩
  · have shut σ : (K.both K' E).HasSmallQuotientKernels (g + Dir.two.by (lag K' + K'.ℓ)) q₂ (J σ j) η η := by
      have := S.isEnd good good' gen stay rows₂ (fun a l => (emb₂ a l).imp fun _ => .imp_right (· E)) εp.le (by positivity) (by linarith) ((add_le_add mesh small).trans δη) rfl
        (size' σ) prep (le l) (isDef σ j) (same σ j l) (same σ k le_rfl)
      rw [mul_div_cancel₀ _ np.ne'] at this
      exact ⟨isDef σ j, fun b l => this.first b (by omega), this.second⟩
    exact narrows S rfl one εη εγ (I := (J · j)) prep (le l) (same · j l) shut
      (fun σ s x t y => S.size good good' c (le l) flat ((flat_one s).add (flat_two t)) (same σ j l) (size σ s x t y)) narrow cancels t i bounds
  · obtain ⟨U, suits⟩ := exists_suits both wide E
    refine (test_top (χ := fun n => (E₀.unit n)⁻¹ • lifted (ν σ n) (E₀.sheaf n).cx) good good' suits slow.ge bounds ((S.chain σ).isProj.copy c)
      (fun n => Submodule.smul_mem _ _ (lifted_mem _ _)) (fun n a p => (breadth_copy c _ n p).trans ((S.breadth σ n p).trans (div_eq_inv_mul ..))) (isDef σ k)
      ((same σ k le_rfl).trans ((S.chain σ).shown_top c flat))).imp fun _ => .imp_left fun h i j => (h i j).congr fun n => ?_
    rw [map_smul, map_smul]; exact inv_mul_eq_div ..

end FormsAsCovers.Summit.Products.Second
