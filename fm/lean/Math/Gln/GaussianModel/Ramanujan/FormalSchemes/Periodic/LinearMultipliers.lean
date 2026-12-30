import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.Laurent
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Main

namespace RamanujanBound.Formal.Periodic
open AddMonoidAlgebra Pointwise
open LinearMap (mulRight)

variable {R H : Type*} [Ring R] [AddCommGroup H] {d r : ℕ} (π : Grid d →+ H) {g w : Laurent R d}

def IsPeriodic (X : Laurent R d →ₗ[R] Laurent R d) : Prop := ∀ γ v, π γ = 0 → X (single γ 1 * v) = single γ 1 * X v

theorem linear_ext {M : Type*} [AddCommGroup M] [Module R M] (X Y : Laurent R d →ₗ[R] M) (h : ∀ α, X (single α 1) = Y (single α 1))
    (v : Laurent R d) : X v = Y v := LinearMap.congr_fun ((basis (Grid d) R).ext (by simpa using h)) v

theorem IsPeriodic.average [Fintype H] (s : Function.Surjective π) {X : Laurent R d →ₗ[R] Laurent R d} (h : IsPeriodic π X)
    (e : ∀ u, X (u * w) * w = u * w * g) : ∃ x, w * x * w = Fintype.card H • (w * g) := by
  choose σ hσ using s
  let Y (α : Grid d) (v : Laurent R d) := single (-α) 1 * X (single α 1 * v)
  have k (α β v) (e : π α = π β) : Y α v = Y β v := by
    have := h (α - β) (single β 1 * v) (by simp [e])
    simp only [← mul_assoc, single_mul_single, sub_add_cancel, mul_one] at this
    simp [Y, this, ← mul_assoc, ← add_sub_assoc]
  have l (v) : ∑ c, Y (σ c) v = v * ∑ c, Y (σ c) 1 := by
    induction v using induction_linear with
    | zero => simp [Y]
    | add _ _ a b => rw [add_mul, ← a, ← b]; simp [Y, mul_add, Finset.sum_add_distrib]
    | single α r =>
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (.addRight (π α)) _ _ fun c => ?_
      rw [k (σ (Equiv.addRight _ c)) (σ c + α) 1 (by simp [hσ])]
      simp only [Y, single_mul_single, one_mul, mul_one, ← mul_assoc]
      rw [show single (σ c + α) r = r • single (σ c + α) 1 by simp, map_smul]
      ext; simp
  exact ⟨∑ c, Y (σ c) 1, by rw [← l, Finset.sum_mul]; simp only [Y, mul_assoc _ (X _), e]; simp [← mul_assoc, ← one_def]⟩

variable [IsRankRing R]

theorem exists_on_brick (T : Set H) (B D : Finset (Grid d)) (sw : w ∈ LaurentSupportedIn R (D : Set (Grid d)))
    (sep : ∀ α ∈ B - D, ∀ δ ∈ D, ∀ β ∈ B, π (α + δ) = π β → α + δ = β) :
    ∃ X, IsPeriodic π X ∧ (∀ v, X v ∈ LaurentSupportedIn R (π ⁻¹' T)) ∧ ∀ u ∈ LaurentSupportedIn R (π ⁻¹' T), ∀ β, π β ∈ π '' B → (X (u * w) * w).coeff β = (u * w).coeff β := by
  classical
  let A := LaurentSupportedIn R (↑(B - D) ∩ π ⁻¹' T)
  have : Module.Finite R A := .of_fg (fg_on ((B - D).finite_toSet.inter_of_left _))
  let ρ : Laurent R d →ₗ[R] B → R := .pi fun β => co β.1
  let f := ρ ∘ₗ mulRight R w ∘ₗ A.subtype
  obtain ⟨σ, hσ⟩ := exists_linear_inner_inverse f
  obtain ⟨X, hX⟩ : ∃ X : Laurent R d →ₗ[R] Laurent R d, ∀ α,
      X (single α 1) = ∑ b : B, if π α = π b then single (α - b) 1 * (σ (Pi.single b 1)).1 else 0 :=
    ⟨_, (basis (Grid d) R).constr_basis ℕ _⟩
  have sh (γ : Grid d) (v : Laurent R d) : single γ 1 * v = v * single γ 1 := of'_commute (AddCommute.all γ) v
  have per : IsPeriodic π X := fun γ v e => by
    rw [sh, sh]
    refine linear_ext (X ∘ₗ mulRight R (single γ 1)) (mulRight R (single γ 1) ∘ₗ X) (fun α => ?_) v
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ← sh γ]
    simp [hX, e, Finset.mul_sum, ← mul_assoc, add_sub_assoc]
  have loc (β : B) (v) : (X v * w).coeff β = f (σ (ρ v)) β := by
    refine linear_ext (co β.1 ∘ₗ mulRight R w ∘ₗ X) (.proj β ∘ₗ f ∘ₗ σ ∘ₗ ρ) (fun α => ?_) v
    have : ρ (single α 1) = ∑ b : B, if α = b then Pi.single b 1 else 0 := by
      rw [← Finset.univ_sum_single (ρ _)]; congr! with b; by_cases e : α = b <;> simp [ρ, e]
    simp only [LinearMap.comp_apply, hX, this, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain rfl | n := eq_or_ne α b
    · simp [f, ρ, ← one_def]
    by_cases e : π α = π b
    swap; simp [e, n]
    suffices ((σ (Pi.single b 1)).1 * w).coeff (b - α + β) = 0 by simpa [e, n, mul_assoc]
    refine mem_supported'.1 (mul_mem_on (σ _).2 sw (U := {b - α + β.1}ᶜ) fun γ c δ m k => n ?_) _ (by simp)
    have := sep γ c.1 δ m β β.2
    rw [Set.mem_singleton_iff.1 k] at this
    exact Eq.symm (by simpa [e, sub_eq_zero] using this)
  have ran : LaurentSupportedIn R (π ⁻¹' T) ≤ f.range.comap (ρ ∘ₗ mulRight R w) := by
    rw [LaurentSupportedIn, supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨α, m, rfl⟩
    by_cases a : α ∈ B - D
    · exact ⟨⟨single α 1, single_mem_on (Set.mem_inter a m) 1⟩, rfl⟩
    refine ⟨0, (map_zero f).trans (funext fun β => .symm ?_)⟩
    exact mem_supported'.1 (shift_mem_on sw (T := Bᶜ) fun δ m k => a (Finset.mem_sub.2 ⟨_, k, δ, m, by simp⟩)) β (by simp)
  refine ⟨X, per, fun v => ?_, fun u m β ⟨b, mb, e⟩ => ?_⟩
  · induction v using AddMonoidAlgebra.induction_on with
    | add _ _ a b => simpa using add_mem a b
    | smul r _ a => simpa using Submodule.smul_mem _ r a
    | of α =>
      refine (congrArg (· ∈ _) (hX α)).mpr (sum_mem fun b _ => ?_)
      split_ifs with e
      exacts [shift_mem_on (σ _).2 fun β m => by simpa [e] using m.2, zero_mem _]
  · obtain ⟨y, hy : _ = ρ (_ * w)⟩ := ran (shift_mem_on (α := b - β) m (by simp [e]))
    have := loc ⟨b, mb⟩ (single (b - β) 1 * u * w)
    rw [← hy, hσ, hy, mul_assoc, per _ _ (by simp [e])] at this
    simpa [ρ, mul_assoc] using this

theorem exists_on_cutProducts {Q : ℕ} (hπ : ∀ α β, π α = π β → (∀ i, |α i - β i| < Q) → α = β) (hg : ∀ f, Commute g f)
    (sw : w ∈ LaurentSupportedIn R (ball d r : Set (Grid d)))
    (near : ∀ u, ∃ u' ∈ LaurentSupportedIn R (↑((u * w).coeff.support + ball d r) : Set (Grid d)), u' * w = u * w * g) (s : Finset (Grid d)) (t : ℕ)
    (l : 2 * t + 4 * (r * s.card) < Q) :
    ∃ m : ℕ, ∃ X, IsPeriodic π X ∧ ∀ u β, ∀ c ∈ s, ∀ δ ∈ ball d t, π (c + δ) = π β → (u * w * g ^ m - X (u * w) * w).coeff β = 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨0, 0, by simp [IsPeriodic]⟩
  | insert c s n ih =>
    rw [Finset.card_insert_of_notMem n, mul_add] at l
    obtain ⟨m, X, per, h⟩ := ih (t + r + r) (by omega)
    have sub {t δ ε} (a : δ ∈ ball d t) (b : ε ∈ ball d r) : δ - ε ∈ ball d (t + r) := mem_ball.2 fun i => by
      have := And.intro (mem_ball.1 a i) (mem_ball.1 b i)
      rw [Pi.sub_apply]; omega
    obtain ⟨Y, per', off, sol⟩ := exists_on_brick π {x | ∀ c ∈ s, ∀ δ ∈ ball d (t + r), π (c + δ) ≠ x} ((ball d t).image (c + ·)) _ sw (by
      simp only [Finset.mem_sub, Finset.mem_image]
      rintro _ ⟨_, ⟨α, a, rfl⟩, γ, mγ, rfl⟩ δ mδ _ ⟨β, b, rfl⟩ e
      refine hπ _ _ e fun i => ?_
      have := And.intro (And.intro (mem_ball.1 a i) (mem_ball.1 b i)) (And.intro (mem_ball.1 mγ i) (mem_ball.1 mδ i))
      simp only [Pi.add_apply, Pi.sub_apply, abs_lt]; omega)
    refine ⟨m + 1, mulRight R g ∘ₗ X + Y ∘ₗ mulRight R g ∘ₗ (mulRight R (g ^ m) - mulRight R w ∘ₗ X), fun γ v e => ?_, fun u β c' mc δ mδ e => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply, per γ _ e, mul_assoc, ← mul_sub,
        per' γ _ e, mul_add]
    obtain ⟨u', su, eu⟩ := near (u * g ^ m - X (u * w))
    rw [sub_mul, ((hg w).pow_left m).right_comm] at su eu
    have su : u' ∈ LaurentSupportedIn R (π ⁻¹' {x | ∀ c ∈ s, ∀ δ ∈ ball d (t + r), π (c + δ) ≠ x}) := supported_mono (fun _ m c mc δ mδ e => by
      obtain ⟨α, a, ε, mε, rfl⟩ := Finset.mem_add.1 m
      exact Finsupp.mem_support_iff.1 a (h u α c mc _ (sub mδ mε) (by rw [← add_sub_assoc, map_sub, e]; simp))) su
    suffices ((u' - Y (u' * w)) * w).coeff β = 0 by
      convert this using 3
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply, add_mul, sub_mul u', eu]
      simp only [sub_mul, pow_succ, ← mul_assoc, (hg w).right_comm, sub_sub]
    obtain rfl | mc := Finset.mem_insert.1 mc
    · simp [sub_mul, sol u' su β ⟨_, Finset.mem_image_of_mem _ mδ, e⟩]
    refine mem_supported'.1 (mul_mem_on (sub_mem su (off _)) sw (U := {β}ᶜ) ?_) β (by simp)
    rintro α a ε mε rfl
    exact a c' mc _ (sub mδ mε) (by rw [← add_sub_assoc, map_sub, e]; simp)

theorem exists_inner_of_near {p : ℕ} (p0 : 0 < p) (hp : (p : R) = 0) (hg : ∀ f, Commute g f)
    (near : ∀ v ∈ Ideal.span {w}, ∃ u ∈ LaurentSupportedIn R (↑(v.coeff.support + ball d r) : Set (Grid d)), u * w = g * v) :
    ∃ (m : ℕ) (x : Laurent R d), w * x * w = w * g ^ m := by
  obtain ⟨r', sw, l⟩ := ((eventually_mem_on w).and (Filter.eventually_ge_atTop r)).exists
  obtain ⟨L, big, zero⟩ : ∃ L : ℕ, 2 * (r' * 2 ^ d) ≤ L ∧ (L : R) = 0 := ⟨p * _, Nat.le_mul_of_pos_left _ p0, by simp [hp]⟩
  let π : Grid d →+ Fin d → ZMod (4 * L + 1) := (Int.castAddHom _).compLeft _
  let s : Finset (Grid d) := Fintype.piFinset fun _ => {0, 2 * (L : ℤ)}
  have card : s.card ≤ 2 ^ d := by simpa [s] using Nat.pow_le_pow_left Finset.card_le_two d
  obtain ⟨m, X, per, h⟩ := exists_on_cutProducts π (Q := 4 * L + 1)
    (fun α β e l => funext fun i => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun e.symm i)) (l i)))
    hg sw (fun u => let ⟨u', m, e⟩ := near _ (Ideal.mem_span_singleton'.2 ⟨u, rfl⟩)
      ⟨u', supported_mono (Finset.coe_subset.2 (Finset.add_subset_add_left fun α => by simp only [mem_ball]; grind)) m, e.trans (hg _)⟩)
    s L (by grw [card]; omega)
  have cover (x : ℤ) : ∃ c ∈ ({0, 2 * (L : ℤ)} : Finset ℤ), ∃ δ : ℤ, (-L ≤ δ ∧ δ ≤ L) ∧ ((c + δ : ℤ) : ZMod (4 * L + 1)) = x := by
    obtain ⟨n, l, e⟩ : ∃ n < 4 * L + 1, (n : ZMod (4 * L + 1)) = x + L := ⟨_, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
    by_cases n ≤ 2 * L
    exacts [⟨0, by simp, n - L, by omega, by simp [e]⟩, ⟨2 * L, by simp, n - 3 * L, by omega, by push_cast [e]; ring⟩]
  choose c mc δ mδ e using cover
  obtain ⟨x, e⟩ := per.average π (ZMod.intCast_surjective.comp_left) (w := w) (g := g ^ m) fun u => .symm <| sub_eq_zero.1 <| by
    ext β
    exact h u β (c ∘ β) (Fintype.mem_piFinset.2 fun i => mc _) (δ ∘ β) (mem_ball.2 fun i => mδ _) (funext fun i => e _)
  exact ⟨m, x, by rw [e, ← Nat.cast_smul_eq_nsmul R]; simp [zero]⟩

end RamanujanBound.Formal.Periodic
