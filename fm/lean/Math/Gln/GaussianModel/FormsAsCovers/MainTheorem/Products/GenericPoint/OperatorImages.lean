import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.StepHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.SemistableMapImage

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Generic

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {q : ℕ}

theorem le_pull_divide {e} {σ : W.Endo e} {N} (h : N ≤ σ.pull N) (x t) : divide x t N ≤ σ.pull (divide x t N) :=
  σ.gc_push.le_u (Finset.le_inf fun _ m => σ.gc_push.l_le ((inf_le m).trans ((swaps_scalar σ _).le_pull h)))

theorem le_pull_relations {e} {σ : W.Endo e} {r : Presented W} (h : ∀ t n, (σ.u n).Commutes ((r.u t).u n)) (s t) : relations r s t ≤ σ.pull (relations r s t) :=
  le_pull_divide (le_pull_divide ((swaps_of (h none)).le_pull (base_le (swaps_of <| h ·))) _ _) _ _

def visible (𝒟 : Lat.Family W) (p : Presented W) (L : Leg ι) (g : Lat.Point) (θ : ℝ) (K : ℕ) : Set W.Sub := (fun Z : ℕ → _ => L.big K 3 fun j => Z j ⊔ L.small p.ker j) ''
  {Z | ∀ j, IsLinear g (Z j) ∧ Seen 𝒟 (g + p.e none) ((p.u none).push (Z j) ⊔ floor 𝒟 p (L.point W j)) (4 * (2 * θ))}

variable [NeZero d] {U : Setup F}

theorem exists_visible {n Λ ε} (large : IsLarge U q n Λ) (ε0 : 0 < ε) (tiny : Λ ^ 30 * ε ≤ 1) : ∃ ζ > (0 : ℝ), ∀ {W : Lat.Stage F} {𝒟 : Lat.Family W} [U.Fits 𝒟] {p : Presented W}
    {L N g t Q s r b c e} {m l θ ξ : ℝ} {𝒦 : Filter ℕ} {τ} {u : ℕ → W.Endo e} {I J : ℕ → W.Part} {x : ℕ → ℝ} {bounds pos small}, letI o := grid Q 0 b 0
    letI M : Margins := ⟨q, Λ ^ 30, ε, ε * ε, ζ, 0, 0, 0, l⟩; 0 < ξ ∧ ξ ≤ 1 ∧ 2 * ξ ≤ ζ → Close L p.ker N g Q s 𝒦 (ξ * m) → Sound L p.ker g Q n r → IsLinear g N → 𝒦 ≤ atTop → 0 < m → 0 < θ →
    b + s ≤ Q → t * q = Q → (∀ t ≤ 1, 𝒟.Embeds .one (4 * (d + 1))⁻¹ t (n t)) → l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), r j ≤ ξ * m * K) →
    (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), exc (g + grid Q Q b 0) ↓⊤ ↓(L.small p.ker j) ≤ m * K) → (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), x j ≤ ξ * m * K) →
    (∀ j, FibreNearFirmStep 𝒟 p L q c Q j (g + o) (u j) (I j) (J j) θ (x j) ∧ Deform.IsTight ⟨U, τ, bounds, ε, pos, small⟩ 𝒟 (l - ε * U.C₀) (g + o + e) (I j) (J j) (x j)) →
    ∀ᶠ K in 𝒦, letI G := g + o + L.up (K + 3); letI 𝓨 := visible 𝒟 p L (g + o) θ K
      (∃ Good, M.IsStable τ 𝓨 G N (m * K) ∧ HasModels M 𝓨 Good G N (m * K)) ∧ ∀ a ≤ q, exc (G + tick .one q a) ↓⊤ ↓N ≤ Λ ^ 30 * (m * K) := by
  refine (exists_stable large ε ε0 tiny _ (mul_pos ε0 ε0)).imp fun ζ => .imp_right fun stable => ?_
  rintro W 𝒟 fits p L N g t _ s r b c e m l θ ξ 𝒦 τ u I J x bounds pos small ⟨ξ0, ξ₂, ξ₁⟩ close h lin top m0 θ0 lb rfl embeds slope sum size total all
  have t0 := Nat.pos_of_mul_pos_right h.large.pos; have ov := (L.over_small h.lt p.ker).add; have big := large.scale.big
  have pow : Λ + 1 ≤ Λ ^ 30 := le_trans (by nlinarith only [big]) (pow_le_pow_right₀ (by linarith only [big]) (by simp : 2 ≤ 30))
  have row a : grid (t * q) 0 b 0 + tick .one q a = grid (t * q) (t * a) b 0 := by ext1 i; cases i <;> simp [grid]; field_simp
  replace embeds a (l : a ≤ q) := embeds _ (tick_le l)
  replace size := (size.and sum).mono fun K k a (l : a ≤ q) => show ∑ j ∈ range (K + 1), exc (g + grid (t * q) (t * a) b 0) ↓⊤ ↓(L.small p.ker j) ≤ Λ * m * K by
    grw [sum_le_sum fun j _ => h.row_le (Nat.mul_le_mul_left t l) (le_of_add_le_left lb) j, sum_add_distrib, ← mul_sum, k.1, k.2, ξ₂, Nat.cast_mul, Nat.cast_mul t,
      mul_div_mul_left _ _ (by positivity), ← large.embeds a l]
    linarith only [show 0 ≤ (n (a / q) + 1) * m * K by positivity]
  filter_upwards [total, size, close 2, top (eventually_gt_atTop 0)] with K total size near (K0 : 0 < K)
  refine ⟨⟨_, stable (𝒟 := 𝒟) (u := u) bounds pos small embeds slope (by positivity) θ0 (ov _) (fun j => { (all j).1.shadow with rows := fun a l => ?_ }) (all · |>.1.firm) (all · |>.2)
    (by grw [total, ← ξ₁]; linarith only [show 0 ≤ ξ * m * K by positivity]) (fun a l => ?_) (fun a la u lu => ?_) (Set.forall_mem_image.2 fun Z k =>
      ⟨_, fun _ => le_sup_right, rfl, fun j => ⟨(k j).1.sup ((h.linear j).add _), (all j).1.seen.2 (k j).2⟩⟩)⟩, fun a l => ?_⟩
  · simpa only [tick, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero (R := ℚ≥0) |>.2 t0.ne')] using (all j).1.shadow.rows (t * a) (by gcongr)
  · rw [add_assoc, row, ← mul_assoc]; exact size a l
  · grw [((lin.add _).add _).jump, add_zero, Steps.grid_flat, add_right_comm, ← add_assoc, add_assoc g, row, add_right_comm,
      ((lin.add _).add _).gap_slow_le ((ov _).isLinear (h.linear · |>.add _) K 3) (le_add_right (le_add_right ((tick_le lu).trans h.one))), (near _ (by gcongr) b lb).1, ← ξ₁]
    linarith only []
  rw [add_right_comm, add_assoc g, row]
  exact (excess_triangle₃ ..).trans ((add_le_add (((ov _).excess_top_big_eq_sum K 3).trans_le (size a l)) ((excess_swap_le_gap ..).trans (near _ (by gcongr) b lb).1)).trans (by grw [ξ₂, ← pow]; linarith only []))

set_option maxHeartbeats 800000 in
theorem eventually_images {n Λ C ε} (large : IsLarge U q n Λ) (balances : Balances d F.r₁ q U.A (Λ ^ 30) C) (ε0 : 0 < ε) (tiny : Λ ^ 30 * ε ≤ 1) :
    ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ {W : Lat.Stage F} {𝒟 𝒟₀ : Lat.Family W} [U.Fits 𝒟] {p : Presented W} {L N g t k Q s r c e q'} {m l θ δ ζ η : ℝ} {𝒦 : Filter ℕ} [𝒦.NeBot] {𝒯 : Finset _}
      {u : ℕ → W.Endo e} {I J : ℕ → ℕ → W.Part} (pos small), Close L p.ker N g Q s 𝒦 (ξ * m) → Sound L p.ker g Q n r → W.plain.Formula g N → g .slow = 1 → 𝒦 ≤ atTop → 0 < m → 0 < θ →
      s ≤ t ∧ t * q' = Q → k * q = Q → 𝒟₀.Op = 𝒟.Op → (∀ t ≤ 1, 𝒟.Embeds .one (4 * (d + 1))⁻¹ t (n t)) → l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → 𝒯.Nonempty →
      (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), r j ≤ ξ * m * K) → (∀ b < q', ∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), exc (g + grid Q Q (t * b) 0) ↓⊤ ↓(L.small p.ker j) ≤ m * K) →
      (∀ b < q', letI o := grid Q 0 (t * b) 0; ∀ τ ∈ 𝒯, ∃ bounds, ∃ x : ℕ → ℝ, (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), x j ≤ ξ * m * K) ∧
        ∀ j, FibreNearFirmStep 𝒟 p L q c Q j (g + o) (u j) (I b j) (J b j) θ (x j) ∧ Deform.IsTight ⟨U, τ, bounds, ε, pos, small⟩ 𝒟 (l - ε * U.C₀) (g + o + e) (I b j) (J b j) (x j)) →
      Site.HasImages ⟨p, L, N, g + L.up 3⟩ ⟨q, C, ε, δ, ζ, c, q', η, l⟩ 𝒯 𝒟₀ m := by
  obtain ⟨ζ₀, ζ0, stable⟩ := exists_visible large ε0 tiny
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (half_pos ζ0))] with ξ ⟨ξ0, less⟩ W 𝒟 𝒟₀ fits p L N g t k Q s r c e q' m l θ δ ζ η 𝒦 _ 𝒯 u I J pos small close h hN slow top m0 θ0 ⟨st, hQ⟩ eq same
    embeds slope some sum size tight b a (lt : b + a < q') σ op comm keeps
  rw [le_min_iff, le_div_iff₀' two_pos] at less; rw [same] at op
  replace comm := (swaps_of <| comm ·)
  have lin := isLinear hN; have t0 : 0 < t := Nat.pos_of_mul_pos_right (hQ ▸ h.large.pos); have ov := (L.over_small h.lt p.ker).add; have lb : b < q' := by omega
  have fit {b} (l : b < q') : t * b + s ≤ Q := by nlinarith only [l, st, hQ, t0]
  have fine b : grid q' 0 b 0 = grid Q 0 (t * b) 0 := hQ ▸ (grid_mul t0 _ 0 b 0).symm
  have next : g + grid Q 0 (t * b) 0 + grid q' 0 a 0 = g + grid Q 0 (t * (b + a)) 0 := by rw [fine, add_assoc, grid_add, mul_add]
  have flat : grid q' 0 a 0 .slow = 0 := by simp [grid]
  have framed {b} (l : b < q') j : Framed 𝒟 p (g + grid Q 0 (t * b) 0) (L.point W j) (2 * θ) := let ⟨_, _, _, h⟩ := tight b l _ some.choose_spec; (h j).1.seen.1
  have inside j : L.small p.ker j ≤ σ.pull (L.small p.ker j) := by
    rw [Leg.small, L.fibre_single]; exact σ.gc_push.le_u (σ.gc_push.l_sup.trans_le (sup_le_sup (σ.gc_push.l_le ((comm none).le_pull (base_le comm))) (swaps_scalar σ _).keeps))
  refine balances (𝒦 := 𝒦) (ζ₀ := ζ₀) _ rfl ((hN.add _).add _) (by simpa [Leg.up, grid]) flat top ⟨ε0, (large.small ε0 tiny).1⟩ m0 (le_trans (by positivity) slope.1) some fun τ mem => ?_
  obtain ⟨⟨bounds, _, x, y⟩, _, _, x', y'⟩ := And.intro (tight b lb τ mem) (tight _ lt τ mem)
  refine ⟨large.scale.window ▸ bounds, ?_⟩
  filter_upwards [stable ⟨ξ0, less⟩ close h lin top m0 θ0 (fit lb) eq embeds slope sum (size _ lb) x y,
    stable ⟨ξ0, less⟩ close h lin top m0 θ0 (fit lt) eq embeds slope sum (size _ lt) x' y', close 2] with K ⟨⟨Good, first⟩, size⟩ ⟨⟨_, second, _⟩, _⟩ near
  replace near {b} (l : b < q') := (near 0 (by simp) _ (fit l)).1.trans (show _ ≤ ζ₀ * (m * K) by grw [← less.2]; linarith only [show 0 ≤ ξ * m * K by positivity])
  have low := And.intro (framed lb) (near lb); have high := And.intro (framed lt) (near lt)
  rw [← next] at second high
  rw [show g + L.up 3 + grid q' 0 b 0 + L.up K = g + grid Q 0 (t * b) 0 + L.up (K + 3) by rw [L.up_add, fine]; abel]
  replace lin := lin.add (grid Q 0 (t * b) 0); replace ov := ov (grid Q 0 (t * b) 0); have lins j := (h.linear j).add (grid Q 0 (t * b) 0)
  replace slow : (g + grid Q 0 (t * b) 0) .slow = 1 := by simpa [grid]
  generalize g + grid Q 0 (t * b) 0 = G at first second size low high lin ov lins slow
  have self {G} (lin : IsLinear G N) (slow : G .slow = 1) (h : (∀ j, Framed 𝒟 p G (L.point W j) (2 * θ)) ∧ gap (G + L.up (K + 3)) ↓N ↓(L.big K 3 (L.small p.ker)) ≤ ζ₀ * (m * K)) :
      Margins.IsShallow ⟨q, Λ ^ 30, ε, ε * ε, ζ₀, 0, 0, 0, l⟩ (visible 𝒟 p L G θ K) (G + L.up (K + 3)) N N (m * K) :=
    isShallow (lin.add _) (by simpa [Leg.up]) le_rfl ⟨_, ⟨fun _ => ⊥, fun j => ⟨isLinear (.base lin.pos), (h.1 j).low.2.imp fun _ => .imp_right fun h => by
      rw [(p.u none).gc_push.l_bot, bot_sup_eq]; exact h.trans (by linarith only [θ0])⟩, by simp only [bot_sup_eq]⟩, h.2⟩
  have last := self (lin.add _) (by rw [Pi.add_apply, slow, flat, add_zero]) high
  rw [add_right_comm G] at second last high
  refine ⟨_, _, Good, first, second, isShallow (((lin.add _).add _).pull (lin.pos.add _) σ flat) (by simpa [Leg.up]) keeps
      ⟨L.big K 3 (σ.pull <| L.small p.ker ·), ⟨(σ.pull <| L.small p.ker ·), fun j => ⟨((lins j).add _).pull lin.pos σ flat, ?_⟩, by simp only [sup_of_le_left (inside _)]⟩, ?_⟩, self lin slow low,
    isShallow (((IsLinear.top (lin.pos.add _)).push σ flat).sup ((lin.add _).add _)) (by simpa [Leg.up, flat]) le_sup_right ⟨_, ⟨fun _ => σ.push ⊤, fun j => ⟨(IsLinear.top lin.pos).push σ flat,
      ((low.1 j).image (high.1 j) flat op comm).imp fun _ => .imp_right (·.trans (by linarith only [θ0]))⟩, rfl⟩, ?_⟩, last, size⟩
  · simpa only [Leg.small, L.fibre_single] using (low.1 j).kernel (high.1 j) flat op comm
  · refine (gap_trans ..).trans (add_le_of_le_of_nonpos ?_ (gap_kernel_big ov lins inside))
    simpa only [Endo.comap_principal] using (gap_comap_le ((lin.add _).add _).part ((ov.isLinear lins K 3).add _).part (lin.pos.add _) σ).trans high.2
  refine (gap_trans ..).trans (add_le_of_le_of_nonpos ?_ (gap_image_big ov lins σ))
  rw [principal_sup, principal_sup]; exact (gap_sup ..).trans (add_le_of_nonpos_of_le gap_self.le high.2)

end FormsAsCovers.Summit.Products.Generic
