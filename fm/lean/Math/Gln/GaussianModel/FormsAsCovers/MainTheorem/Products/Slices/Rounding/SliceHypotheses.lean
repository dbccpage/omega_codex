import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.AlmostExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.SummandLengths

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} (K : Rounding F.first) (K' : Rounding F.second)
  (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (D : ι → Deg H)

def lag : ℚ≥0 := d + (d + 2) * K'.e

structure Input (E₀ : Stage F) (w g : Point) (T : Finset ℚ≥0) (k : ℕ) (ω γ : ℝ) where
  E : Stage F
  π (σ : Bool) (n : ι) : Shifted (E.M n) 0
  breadth (σ : Bool) (n : ι) {a : Deg H} : IsConvex a.1 → breadth (π σ) n a = lifted (ν σ n) (E₀.sheaf n).cx a / E₀.unit n
  slope : ℕ → ℝ
  slope_mem : ∀ j ≤ k, slope j ∈ Set.Icc (steep d)⁻¹ (steep d)
  slope_succ : ∀ j < k, slope (j + 1) - slope j ∈ Set.Icc 0 (2 * ω)
  J : Bool → ℕ → (K.on E).Part
  N : Bool → ℕ → (K.on E).Sub
  chain (σ : Bool) : Chain K' g k (π σ) (J σ) (N σ)
  agree (σ : Bool) {j : ℕ} {o : Point} : j ≤ k → o .round = 0 → o .rest = 0 → Agree (g + o) (principal (N σ j)) ((K.family E).span o (J σ j))
  le (σ : Bool) (j : ℕ) : K.rel E ≤ N σ j
  x : Coordinates (K.on E) (((d + 1) * K'.ℓ + 2) • ray)
  firstSliceCondition (σ : Bool) : ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, x.HasSmallPowerHomology (g + Dir.one.by a + Dir.two.by t) (N σ j) γ
  innerDefectLe (σ : Bool) : ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), quotientIrregularity w (g + Dir.one.by a + Dir.two.by (lag K' + K'.ℓ)) ((N σ j).inner K'.toMult ⊔ (K.both K' E).base) ≤ γ
  test {τ : ι → Transport.Test H} {A : ℝ} : F.Bounds w τ A → Cancels F ν D τ → ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0),
    letI t σ := test τ w (g + Dir.one.by a + Dir.two.by (lag K' + K'.ℓ)) ((N σ j).inner K'.toMult ⊔ (K.both K' E).base); |t true - t false| ≤ A * γ

def needs (q : ℕ) : Finset ℚ≥0 := image₂ (fun b i : ℕ => K'.ℓ + d + b / (2 * q) + i * K'.e) (Iic (2 * q)) (Iic (d + 2))

variable {K K' ν D} {E₀ E E' E'' : Stage F} {w g o : Point} {T : Finset ℚ≥0} {j k q n : ℕ} {ω γ δ m : ℝ} {b : Bounds d} {Δ : Deform F}

theorem shown_round {c : Lat.Copy E E'} {J J'} (h : Copies c (g + o) ((K.family E).span o J) J') : Agree (g + o) (shown K' c g o J) (round K K' J') :=
  (copies_inner h _).agree.sup (.refl _)

theorem shown_trans {c : Lat.Copy E E'} {I J} (j : (K.family E).Def g J) (x : Flat o) (i : (K.both K' E').Def (g + o) I) (a : Agree (g + o) I (shown K' c g o J))
    (f : Lat.Copy E' E'') : Agree (g + o) ((f.both K K').map (g + o) I) (shown K' (c.trans f) g o J) :=
  let ⟨_, _, u, v, w⟩ := exists_copies_trans c f (j.span (fine K E) x.slow); (agree_round K' i (a.trans (shown_round u)) v).trans (shown_round w).symm

theorem HasAtoms.exists_shown (atoms : HasAtoms K K') {J : κ → (K.on E).Part} (h : ∀ k, (K.family E).Def g (J k)) (t) : letI o := Dir.two.by (t + K'.ℓ)
    ∃ (E' : Stage F) (c : Lat.Copy E E'), c.IsPrepared ∧ ∀ k, ∃ I, (K.both K' E').Def (g + o) I ∧ Agree (g + o) (shown K' c g o (J k)) I := by
  obtain ⟨_, c, prep, -⟩ := E.exists_prepared
  have s k := (h k).span (fine K E) (flat_two t).slow
  obtain ⟨E', f, k⟩ := atoms fun k => (copy K c).isDef (s k)
  refine ⟨E', c.trans f, prep.trans f, fun j => ?_⟩
  obtain ⟨I, i, a⟩ := k j
  obtain ⟨_, V, u, v, w⟩ := exists_copies_trans c f (s j)
  have x := ((agree_map (copy K f) ((copy K c).isDef (s j)) u.isDef u.agree).trans v.agree).symm
  rw [show Dir.two.by (t + K'.ℓ) = Dir.two.by t + Dir.two.by K'.ℓ from Pi.single_add .., ← add_assoc]
  refine ⟨I, i, (span_shown K' _ (h j) (flat_two _) (flat_two _)).symm.trans (.trans
    ((((shown_round w).trans ((agree_inner x _).sup (.refl _))).span _).sup (.refl _)) (.trans (.of_eq ?_) (Agree.of_gap a).symm))⟩
  rw [round, inner_spans]
  exact (span_sup_bot (𝒟 := K.both K' E') ..).trans ((sup_assoc ..).trans (congrArg _ (sup_of_le_right (bot_le_both (K := K) K' E')))).symm

namespace Input
variable (S : Input K K' ν D E₀ w g T k ω γ)

def Stay (Δ : Deform F) : Prop := ∀ σ, ∀ j ≤ k, ∀ t ∈ T, Stays K Δ (g + Dir.two.by t) (S.slope j) (crown K (S.π σ)) ((K.family S.E).span (Dir.two.by t) (S.J σ j)) γ

variable (good : K.IsGood b) (good' : K'.IsGood b)
include good good'

theorem size (c : Lat.Copy S.E E') {σ e I} (l : j ≤ k) (x : Flat o) (y : Flat e) (a : Agree (g + o) I (shown K' c g o (S.J σ j)))
    (h : ∀ᶠ n in F.𝒰, lifted (ν σ n) (E₀.sheaf n).cx (F.deg (g + o + e) n) / E₀.unit n ≤ m) : exc (g + o + e) ((K.both K' E').span e I) (K.both K' E').bot ≤ b.size ^ 2 * m := by
  have t := ((S.chain σ).shown_top c (x.add y)).le
  rw [← add_assoc] at t
  refine (((((S.chain σ).spans a x y).le.mono le_rfl ((S.chain σ).shown_mono c _ l)).trans t).excess_le_excess₂ (.of_le le_rfl)).trans ?_
  rw [excess_sup_self₂]
  exact (excess_mono₂ le_rfl (bot_le_both K' E') _).trans ((excess_crown_le_size ..).trans (size_part (π := fun n => c.hom (S.π σ n)) good good'
    (h.mono fun n => ((breadth_copy c _ n (F.convex_deg ..)).trans (S.breadth σ n (F.convex_deg ..))).trans_le)))

set_option maxHeartbeats 800000 in
theorem isEnd [∀ E, Δ.Fits (K.family E)] [Δ.Fits (K.both K' E')] {φ : κ → F.Monomial (Dir.two.by 1)} (gen : Generating φ) (stay : S.Stay Δ) (rows : needs K' q ⊆ T)
    (embeds : ∀ a ≤ q, ∃ m ≤ n, (K.both K' E').Embeds .one (3 * (d + 1))⁻¹ (a / q) m) (γp : 0 ≤ γ) (ωp : 0 ≤ ω) (big : almostExactnessConstant d * γ ≤ δ)
    (small : 2 * ω * (b.size ^ 2 * m) + (k * (steep d + 3) + 1) * ((d + 1) * ((almostExactnessConstant d + 1) * γ)) ≤ δ) (eq : Dir.two.by (lag K' + K'.ℓ) = o) {σ}
    (size : ∀ t ≤ 1, ∀ᶠ n in F.𝒰, lifted (ν σ n) (E₀.sheaf n).cx (F.deg (g + o + Dir.two.by t) n) / E₀.unit n ≤ m) {c : Lat.Copy S.E E'} (prep : c.IsPrepared) (l : j ≤ k)
    {I V} (i : (K.both K' E').Def (g + o) I) (a : Agree (g + o) I (shown K' c g o (S.J σ j))) (t : Agree (g + o) V (shown K' c g o (S.J σ k))) :
    IsEnd Δ (K.both K' E') (g + o) q (Fintype.card κ + (d + 1)) (S.slope j) V I ((3 * d + 4 + 2 * n) * δ) := by
  have p := mul_nonneg (almostExactnessConstant_pos (d := d)).le γp
  have mem {s i : ℕ} (x : s ≤ 2 * q) (y : i ≤ d + 2) : K'.ℓ + d + s / (2 * q) + i * K'.e ∈ T := rows (mem_image₂_of_mem (mem_Iic.2 x) (mem_Iic.2 y))
  have key {j} (l : j ≤ k) a (u : a ∈ ({0, 1} : Finset ℚ≥0)) {s : ℕ} (x : s ≤ 2 * q) := leak_kernel_and_socle_le (g := g + Dir.one.by a + Dir.two.by (K'.ℓ + d + s / (2 * q))) (x := S.x) good' gen
    (by simp [ray]) (le_add_left (by simp [add_assoc])) (S.le σ j) fun i y => (congrArg (S.x.HasSmallPowerHomology · (S.N σ j) γ) (by (funext i₀; cases i₀ <;> simp [grid] <;> ring))).mp (S.firstSliceCondition σ j l a u _ (mem x y))
  refine (S.chain σ).isEnd good good' (eq ▸ flat_two _) l (S.slope_mem j l).1 (p.trans big) φ (by simp [← eq, lag, add_assoc]) embeds (fun s x A n u v => ?_) (fun a u => ?_) i a t
  · refine ((S.chain σ).least (Δ := Δ) (τ := (almostExactnessConstant d + 1) * γ) (u := S.slope) c prep good'.ν_eq (flat_two (K'.ℓ + d + s / (2 * q) + (d + 1 : ℕ) * K'.e))
      (by rw [← eq, lag]; (funext i₀; cases i₀ <;> simp [grid] <;> ring)) (fun j l r m => ?_) (fun j l => ?_) (fun j l => ⟨(inv_pos.2 (steep_pos d)).le.trans (S.slope_mem j l).1, (S.slope_mem j l).2⟩)
      S.slope_succ (by positivity) n u v l).trans (add_le_add le_rfl (.trans ?_ small))
    · obtain ⟨t, i, rfl⟩ : ∃ t ∈ T, Dir.two.by t = r := by
        obtain rfl | rfl := List.mem_pair.1 m
        exacts [⟨_, mem x (by omega), rfl⟩, ⟨_, mem x le_rfl, by rw [← eq, lag]; (funext i₀; cases i₀ <;> simp [grid] <;> ring)⟩]
      exact (stay σ j l t i).mono (by linarith)
    · exact le_of_eq_of_le (congrArg (imageKernelExcessLeak K' · _) (by rw [← eq, lag]; (funext i₀; cases i₀ <;> simp [grid] <;> ring))) ((key l 0 (by simp) x).1.trans (by linarith))
    · gcongr
      rw [grid_two, ← add_assoc]
      exact size_part good good' ((size _ (div_le_one_of_le₀ (mod_cast x) (by positivity))).mono fun n => (S.breadth σ n (F.convex_deg ..)).trans_le)
  · exact le_of_eq_of_le (congrArg (exc · _ _) (by rw [← eq, lag]; (funext i₀; cases i₀ <;> simp [grid] <;> ring))) ((key l a u (Nat.zero_le _)).2.trans big)

end Input
end FormsAsCovers.Summit.Products.Second
