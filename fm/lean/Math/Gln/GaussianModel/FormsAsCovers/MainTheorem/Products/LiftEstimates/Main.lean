import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.RegularRegion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.SliceChoice

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}

theorem exists_serves (d m C : ℕ) [NeZero d] : ∃ J N : ℕ, ∃ Γ : ℝ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E E₁ E' : Stage F} {s ν} {L : Lift s m C ν E₁ E'}
    {κ : ι → Type} [∀ n, Fintype (κ n)] {μ : ι → ℝ} {u M pos tame} {Z : ∀ n, GradedSubmodules (power (E.M n) (κ n))} {c D i g h o δ} {Z' : Bool → Sub (F := F) ⟨E'.Y, u, M, pos, tame⟩} (e),
    IsEventualLift μ Z c L D i Z' g → (∀ j : ℕ, ∀ᶠ k in atTop, Feeds μ Z (h + reciprocalStep k) (o + e + j • reciprocalStep k) N δ) → J • s ≤ h → g ≤ o → 0 < δ → Serves ν D Z' h o (o + e) (Γ * δ) :=
  let ⟨J, N, Γ, out⟩ := exists_outcome d m C
  ⟨J, N, Γ, fun _ liftingCondition feeds wide le p j _ l => (feeds j).mono fun k f => out { liftingCondition with late := liftingCondition.late.trans le, gives := fun σ _ l => liftingCondition.gives σ (le.trans l) } f (add_increment_pos _ k)
    (add_le_add l le_rfl) (le_add_right wide) (le_add_right le_self_add) p⟩

theorem excess_principal_eq_size_sub_size {F : Frame ι X H} {E : Stage F} {K : Rounding F.first} {g N} (h : Sits g (K.family E).bot (principal N)) (π) :
    exc g (crown K π) (principal N) = (part K π).size g - (N ⊓ part K π).size g := by
  rw [crown, le_antisymm ((excess_sup_left_le ..).trans (add_le_of_nonpos_right h)) (excess_mono₂ le_sup_left le_rfl g), excess_eq_size_sub_size_inf, inf_comm, ← principal_inf]; simp

theorem IsCopy.length {F : Frame ι X H} {E E₁ E' : Stage F} {K : Rounding F.first} {s m C ν π g N R x} {L : Lift s m C ν E₁ E'} {f : Lat.Copy E E₁} {c : Fin m → ℝ}
    (h : IsCopy K (f.trans L.copy) π g N R) (u : |∑ σ, (L.sub K σ R).size (g + m • s) - ∑ i, c i * (N ⊓ part K π).size (g + m • s + (i.1 + 1) • s)| ≤ x)
    (v : |∑ σ, (part K fun n => L.hom σ (f.hom (π n))).size (g + m • s) - ∑ i, c i * (part K π).size (g + m • s + (i.1 + 1) • s)| ≤ x) :
    ∑ σ, exc (g + m • s) (principal (part K fun n => L.hom σ (f.hom (π n)))) (principal (L.sub K σ R)) ≤ ∑ i, c i * exc (g + (i.1 + 1 + m) • s) (crown K π) (principal N) + 2 * x := by
  have top (σ) : exc (g + m • s) (principal (part K fun n => L.hom σ (f.hom (π n)))) (principal (L.sub K σ R)) =
      (part K fun n => L.hom σ (f.hom (π n))).size (g + m • s) - (L.sub K σ R).size (g + m • s) := by
    simpa [(h.sub_le σ).eq, -nsmul_eq_mul] using (size_sub (g + m • s) (principal (part K fun n => L.hom σ (f.hom (π n)))) (principal (L.sub K σ R))).symm
  have low (i : ℕ) : exc (g + (i + m) • s) (crown K π) (principal N) = (part K π).size (g + m • s + i • s) - (N ⊓ part K π).size (g + m • s + i • s) := by
    rw [add_assoc, ← add_nsmul, add_comm m]; exact excess_principal_eq_size_sub_size ((h.add ((i + m) • s)).isModule.bot (fine K E)) π
  simp only [top, low, mul_sub, sum_sub_distrib]
  linarith only [abs_le.1 u, abs_le.1 v]

set_option maxHeartbeats 800000 in
theorem exists_measures (m C : ℕ) (c' : Bounds d) {θ Λ : ℚ≥0} (one : 1 ≤ θ) (Λ0 : 0 < Λ) (t₀ : ℚ≥0) : ∃ s > 0, ∀ᶠ b : ℚ≥0 in atTop, ∃ B : Finset ℚ≥0, (∀ x ∈ B, d + 2 ≤ x) ∧
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {K : Rounding F.first} {K' : Rounding F.second} {c ν e a} {W : Finset Point} {T : Finset ℚ≥0},
      HasLifts F θ m C c ν → K.IsGood c' → K'.IsGood c' → e ≤ d → (∀ t ∈ T, t ≤ t₀) → (∀ w ∈ W, Suits F w (ray + Dir.slow.by s) ∧ ∀ o ∈ F.wideBox w, o ≤ ray + Dir.slow.by 1) →
      ∀ᶠ A in atTop, Measures C K ν θ c K' Λ e a W T b 2 B A := by
  obtain ⟨J₁, N₁, Γ, serves⟩ := exists_serves d m C
  obtain ⟨J₂, N₂, sizes⟩ := exists_sizes d m C
  obtain ⟨N₃, Γ₃, Γ0, double⟩ := exists_flat_twice d N₁
  have large (x : ℚ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨J, l₁, l₂, l₃, l₄, l₅⟩ := ((large (J₁ * θ)).and ((large (J₂ * θ)).and ((large Λ).and ((large (((d + 2) * (d + 1) : ℕ) * c'.ℓ)).and (large (m * θ + t₀ + c'.ℓ + 1)))))).exists
  obtain ⟨s, s0, Γ₀, pos, region⟩ := exists_region d (J := J) ((Nat.cast_pos (α := ℚ≥0)).1 (one_pos.trans_le (le_add_self.trans l₅))) (N₁ + N₂ + N₃)
  refine ⟨s, s0, (region.and (eventually_ge_atTop 1)).mono fun b ⟨region, b1⟩ => region.imp fun B => .imp_right fun region {P ι _ X H F K K' c ν e a W T} lifts good good' few short fine => ?_⟩
  obtain ⟨Γ₂, sizes⟩ := sizes c
  rw [← good'.ℓ_eq] at l₄ l₅
  have step {x : ℚ≥0} (l : x ≤ J) : x • ray ≤ J • ray := Nat.cast_smul_eq_nsmul ℚ≥0 J ray ▸ smul_le_smul_of_nonneg_right l zero_le
  have times {j : ℕ} {x : ℚ≥0} (l : j * x ≤ J) : j • x • ray ≤ J • ray + Dir.slow.by s := le_add_right (by simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using step l)
  have two (x) : Dir.two.by x ≤ x • ray := fun i => by cases i <;> simp [ray]
  obtain ⟨Q, quiet⟩ := ((eventually_all_finset W).2 fun w _ => eventually_testIndistinguishable F w).exists
  have ge := eventually_ge_atTop (α := ℝ)
  filter_upwards [ge (2 * Γ₂ * Γ₀), ge ((1 + 2 ^ (d + 1)) * Γ * Γ₀), ge (Q * Γ * Γ₀), (eventually_all_finset W).2 fun w _ => ge (spill F w * (Q * Γ * ((Γ₃ + 1) * Γ₀)))]
    with A a₁ a₂ a₃ a₄ E₀ E E₁ E' c₀ c₁ L D x N R ξ on prep ξ0 copy true' small
  have p := (isLike_corner c₀).1; have δ0 := mul_pos pos ξ0
  replace on (n) := And.intro (on n).1 (And.intro (on n).2.1 ((on n).2.2.mono (F.convex_le (le_smul_of_one_le_left (b := ray) zero_le one) n)))
  have even {a' t o} (i : a' ∈ ({0, 1} : Finset ℚ≥0)) (l : t ≤ t₀ + K'.ℓ) (k : o ≤ t • ray + (ray + Dir.slow.by 1)) :
      IsEven (N ⊓ part K (corner c₀)) (J • ray + Dir.slow.by s) (apex a 1 + b • ray + m • θ • ray + Dir.one.by a' + o) (N₁ + N₂ + N₃) (Γ₀ * ξ) :=
    (congrArg (IsEven _ _ · _ _) (by rw [← apex_one]; abel)).mp (region (a := a + a') (o := m • θ • ray + o) x few ξ0 p (true'.family_mono_degree (add_le_add (apex_one a a' _ ▸ le_self_add) le_rfl))
      (small a' i) (by grw [k, ← step l₅, l]; exact le_of_eq (by module)))
  replace copy : IsCopy K _ _ (apex a 1 + b • ray) N R := add_ray (apex a 1) b1 ▸ copy.add _
  generalize apex a 1 + b • ray = g at copy even ⊢
  have suits {w} (i : w ∈ W) : Suits F w (J • ray + Dir.slow.by s) :=
    have l := add_le_add ((one_smul ℚ≥0 ray).ge.trans (step (le_add_self.trans l₅))) (le_refl (Dir.slow.by s))
    (fine w i).1.imp (·.trans l) fun k j => (k j).trans l
  have first {a t o} (i : a ∈ ({0, 1} : Finset ℚ≥0)) (j : t ∈ T) (k : o ≤ ray + Dir.slow.by 1) : letI p := g + m • θ • ray + Dir.one.by a + Dir.two.by t
      Serves (E := K.on E') ν D (L.sub K · R) (J • ray + Dir.slow.by s) p (p + o) (Γ * (Γ₀ * ξ)) :=
    serves o (copy.liftingCondition prep lifts.exists_isHeart on) (fun n => (even i (le_add_right (short t j)) (add_le_add (two t) k) n).mono fun _ f => by
      rw [add_assoc _ _ o]; exact Feeds.shrink (N := N₁ + N₂ + N₃) f (by omega)) (times l₁) (le_add_right le_self_add) δ0
  have near {a t} {e : Point} (σ) (i : a ∈ ({0, 1} : Finset ℚ≥0)) (j : t ∈ T) (q : 0 < e .rest) (l : e ≤ J • ray) : ∀ᶠ n in F.𝒰,
      Rough.IsNear (GradedSubmodules.quot (L.sub K σ R n)) (F.deg e n) {F.deg (g + m • θ • ray + Dir.one.by a + Dir.two.by t) n} (A * ξ * (K.on E').unit n) := by
    obtain ⟨_, _, k, c⟩ := (first i j zero_le).close σ
    rw [add_zero] at c
    exact (c.isNear le_add_self q ((le_add_right l).trans k)).mono fun n k => k.mono le_rfl (mul_le_mul_of_nonneg_right (by grw [← a₂]; linarith only) ((K.on E').pos n).le)
  have plain {w a t} (k : w ∈ W) (i : a ∈ ({0, 1} : Finset ℚ≥0)) (j : t ∈ T) :=
    (quiet w k (fun o l => first i j ((fine w k).2 o l)) (suits k)).mono (δ := A * ξ) (by grw [← a₃]; linarith only)
  refine ⟨fun y i => ?_, fun σ t j => exists_socle (by simp [climb, ray]) ?_ _, fun σ w k a i t j => (plain k i j).1 σ, fun w k b c a i t j => (plain k i j).2 b c,
    fun σ a i t j => near σ i j (by simpa [ray]) (step l₃), fun w k a i t j => ⟨irregularity_both_base_nonpos good good' ?_, ?_⟩⟩
  · have l : y ≤ t₀ + K'.ℓ + 1 := (forall_mem_insert _ _ (· ≤ t₀ + K'.ℓ + 1)).2 ⟨zero_le, forall_mem_image.2 fun t j => add_le_add (le_add_right (short t j)) le_rfl⟩ y i
    obtain ⟨k, f⟩ := (even (a' := 0) (o := y • ray) (by simp) le_rfl (by grw [l]; rw [add_smul _ 1, one_smul, ← add_assoc]; exact le_self_add) 0).exists
    rw [zero_smul, add_zero, Dir.by.eq_1 .one, Pi.single_zero, add_zero, add_right_comm g] at f
    have late : g + m • θ • ray ≤ g + y • ray + m • θ • ray := add_le_add le_self_add le_rfl
    have u := sizes lifts prep (copy.gives_of_isCopy_of_le · late) (Feeds.shrink (N := N₁ + N₂ + N₃) f (by omega)) (add_increment_pos _ k) (le_add_right (times l₂)) le_add_self δ0
    have v := sizes (L := L) (Z := part K (corner c₀)) lifts prep (gives_part (K := K) (E := E) copy.has (corner c₀) · late) (Feeds.shrink ⟨f.1, flat_summand (E := K.on E) (p.pow K) f.1 δ0.le⟩ (by omega)) (add_increment_pos _ k)
      (le_add_right (times l₂)) le_add_self δ0
    exact ((copy.add (y • ray)).length u v).trans (add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_right a₁ ξ0.le]))
  · have := near (a := 0) (e := climb t) σ (by simp) j (by simp [climb, ray]) (le_trans (fun i => by cases i <;> simp [climb, ray, add_comm])
      (step ((add_le_add (le_add_right (le_add_left (short t j))) le_rfl).trans l₅)))
    rwa [Dir.by.eq_1 .one, Pi.single_zero, add_zero] at this
  · exact fun k => add_lt_add_of_lt_of_le ((copy.has.add (m • θ • ray)).add (Dir.one.by a) k) ((Pi.single_le_single.2 le_add_self : Dir.two.by K'.ℓ ≤ Dir.two.by (t + K'.ℓ)) k)
  obtain ⟨_, liftingCondition⟩ := copy.exists_isEventualLift_second prep lifts.exists_isHeart on K'
  replace serves (o) := serves (h := J • ray + Dir.slow.by s) (o := g + m • θ • ray + Dir.one.by a + Dir.two.by (t + K'.ℓ)) (δ := (Γ₃ + 1) * (Γ₀ * ξ)) o liftingCondition
  refine (quiet w k (E := K.on (K'.on E')) (fun o l => serves o (fun n => (even i (add_le_add (short t j) le_rfl) (add_le_add (two _) ((fine w k).2 o l)) n).mono
    fun k f => ?_) (times l₁) (add_le_add le_self_add (Pi.single_le_single.2 (le_add_left K'.e_le))) (by positivity)) (suits k)).mono
      ((le_div_iff₀' (by unfold spill; positivity)).2 (by grw [← a₄ w k]; linarith only))
  rw [add_assoc _ _ o]
  exact feeds_spread ((nsmul_le_nsmul_left zero_le (by omega)).trans f.1) ((double good' (p.pow K) inf_le_right (add_increment_pos _ k) (le_add_right
    ((nsmul_le_nsmul_right (two _) _).trans (times l₄))) ((nsmul_le_nsmul_left zero_le le_add_self).trans f.1) δ0 (f.2.shrink le_add_self)).mono (by linarith only [δ0]))

theorem eventually_suits (F : Frame ι X H) {s : ℚ≥0} (pos : 0 < s) :
    ∀ᶠ q in atTop, Suits F (grid q 0 1 1) (ray + Dir.slow.by s) ∧ ∀ o ∈ F.wideBox (grid q 0 1 1), o ≤ ray + Dir.slow.by 1 := by
  have key (N : ℕ) {s : ℚ≥0} (pos : 0 < s) : ∀ᶠ q : ℕ in atTop, N • grid q 0 1 1 ≤ ray + Dir.slow.by s := by
    filter_upwards [eventually_gt_atTop N, tendsto_natCast_atTop_atTop.eventually_ge_atTop (N / s)] with q l k i
    have p : (0 : ℚ≥0) < q := mod_cast l.pos
    cases i <;> simp [grid, ray, -mul_inv_rev]
    exacts [mul_inv_le_one_of_le₀ (by norm_cast; omega) zero_le, (mul_inv_le_iff₀ p).2 ((div_le_iff₀' pos).1 k)]
  filter_upwards [key (F.r₁ + F.r₂ + 4) pos, key (2 * F.centre 1 + F.span 1) one_pos, eventually_gt_atTop 0] with q x y p
  refine ⟨⟨(le_self_nsmul zero_le (by omega)).trans x, fun j => le_trans (nsmul_le_nsmul (fun i => ?_) zero_le (by fin_cases j <;> simp [Frame.axis] <;> omega)) x⟩, fun o m => le_trans (fun i => ?_) y⟩
  · rw [Dir.by, Pi.single_apply]; split_ifs with e; exacts [e ▸ le_rfl, zero_le]
  obtain ⟨j, l, e⟩ := Frame.mem_grid.1 m i
  rw [← e, Pi.smul_apply, nsmul_eq_mul]; gcongr
  simpa only [Frame.centre, Frame.margin, Frame.span, show F.others (grid q 0 1 1) = F.others 1 by simp [Frame.others, grid, p.ne']] using l

theorem eventually_firsts (m C : ℕ) (c' : Bounds d) {θ Λ : ℚ≥0} (one : 1 ≤ θ) (pos : 0 < Λ) (t₀ : ℚ≥0) : ∀ᶠ b : ℚ≥0 in atTop,
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} (F : Frame ι X H), ∀ᶠ q in atTop, ∀ {K : Rounding F.first} {K' : Rounding F.second} {c ν e a} {T : Finset ℚ≥0} (C₀),
      HasLifts F θ m C c ν → K.IsGood c' → K'.IsGood c' → e ≤ d → K.ℓ < a → (∀ t ∈ T, t ≤ t₀) → HasFirstSliceChains K ν K' Λ e C₀ a (b + m * θ) {grid q 0 1 1} T := by
  obtain ⟨s, s0, h⟩ := exists_measures m C c' one pos t₀
  filter_upwards [h, eventually_ge_atTop (1 + d * t₀)] with b ⟨B, big, h⟩ far P ι _ X H F
  refine (eventually_suits F s0).mono fun q fine {K K' c ν e a T} C₀ lifts good good' few high short => ?_
  obtain ⟨A, p, k⟩ := ((eventually_ge_atTop 0).and (h (a := a) (W := {grid q 0 1 1}) lifts good good' few short fun _ i => mem_singleton.1 i ▸ fine)).exists
  exact lifts.hasFirsts good high k p (two_inv_lt_one.le.trans one_le_two) (fun x i => le_trans (by gcongr) (big x i)) (le_self_add.trans far) (fun x i => by grw [short x i, far]) C₀

end FormsAsCovers.Summit.Products.First
