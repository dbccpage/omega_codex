import Gln.GaussianModel.Foundations.Motives.GaloisMarks.FarImages
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Sections
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.GridRounding

noncomputable section
namespace GaussianFoundations.Motives.Marks.Setup
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] (A : Setup D G)
  {w : ℕ} {e d h h' ℓ ξ ξ' ξ₀ P τ s x : ℝ} {X : L.Sub Unit}

structure Scale (w : ℕ) (e : ℝ) : Prop where
  data : A.BoundsData e⁻¹
  width : w = e⁻¹ ^ 7

def Steady (w : ℕ) (e τ s : ℝ) : Prop := ∀ ⦃ξ⦄, Beyond (w ^ 5) ξ → ∀ g x, |x| ≤ e ^ 3 → s - e ≤ rk (A.Y ξ g (τ + x)) ∧ rk (A.Y ξ g (τ + x)) ≤ s + e

structure Level [Fintype G] (w : ℕ) (e τ s : ℝ) (X : L.Sub Unit) : Prop extends A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X where
  steady : A.Steady w e τ s
  on : On (A.C.sites ∪ A.S) X
  probe {ξ : ℝ} : Beyond (w ^ 5) ξ → (s - 2 * e) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)
  strips {ξ h : ℝ} : Beyond (w ^ 5) ξ → h ∈ Icc e e⁻¹ → (s - 2 * e) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) ≤ 𝔼 g, exc X (A.Kb w (e ^ 5) h ξ g)

variable {A}

theorem BoundsData.scale {n : ℕ} (h : A.BoundsData n) : A.Scale (n ^ 7) (n : ℝ)⁻¹ := ⟨by simpa, by simp⟩

theorem BoundsData.ht_K [Fintype G] (k : A.BoundsData w) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 < h') (m : h' ≤ h) (ξ g) :
    Bdl (A.K w ξ ℓ h' g) ∧ ht (A.K w ξ ℓ h' g) ≤ w ^ 4 * exp (ξ - A.t) * (1 - rk (A.K w ξ ℓ h g)) := by
  have f' : Fits w ℓ h' := ⟨f.pos, f.le, p, m.trans f.thin⟩
  have := k.pos; have := f.pos; have := A.Γ_nonneg; have := f.thick
  refine ⟨A.bundle_strip_kernel _ _ f', ?_⟩
  grw [A.ht_K _ _ f', A.rk_K _ _ f, sub_sub_cancel, co, co, m]; gcongr
  grw [l, show A.Γ ≤ w by linarith [k.Γ_le]]; field_simp; linarith [k.gap 2 3, k.gap 0 3]

theorem BoundsData.light [Fintype G] [Locals L] (k : A.BoundsData w) (x : Trimmed (w ^ 9 * exp (-A.t)) X) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 ≤ ξ) (g) :
    Light (w ^ 11 * exp (ξ - A.t)) (A.K w ξ ℓ h g) X := by
  have := k.pos
  refine (Light.of_trimmed x (by positivity) (A.bundle_strip_kernel _ _ f) (k.ht_K f l f.thick le_rfl ξ g).2).mono ?_
  grw [show -A.t ≤ ξ - A.t by linarith, ← add_mul]; gcongr; linarith [k.gap 9 11, k.gap 4 11, (k.pow 11).pos]

theorem excess_K_sup_le [Fintype G] [Averages L] (f : Fits w ℓ h) (g') {Y} (o : On A.S Y) (g) (X) :
    exc X (A.K w ξ ℓ h g' ⊔ Y) ≤ exc X (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) + exc (A.Y ξ' g τ) Y * co G w ℓ h := by
  have i {Y : L.Sub Unit} (o : On A.S Y) := (On.indep (A.on_K w ξ ℓ h g') o A.disjoint).rk_sup
  refine (excess_triangle₄ _ (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) _).trans (add_le_add le_rfl ?_)
  rw [exc, exc, ← sup_sup_distrib_left, i o, i ((On _).sup (A.on_Y ..) o), A.rk_K _ _ f]; linarith

namespace Scale
variable (c : A.Scale w e)
include c

theorem pos : 0 < e := inv_pos.1 c.data.pos
theorem small : e ≤ 10000⁻¹ := le_inv_of_le_inv₀ (by norm_num) c.data.big
theorem le : A.BoundsData w := c.width ▸ c.data.pow 7
theorem inv : (w : ℝ)⁻¹ = e ^ 7 := by simp [c.width]

theorem gap (m n : ℕ) (k : m < n := by norm_num) : 0 < e ^ n ∧ 10000 * e ^ n ≤ e ^ m := ⟨pow_pos c.pos _, by simpa using c.data.inv_gap m n k⟩

theorem short (m : h ∈ Icc e e⁻¹) : Short w (e ^ 5) h :=
  ⟨pow_pos c.pos _, by linarith [c.gap 0 5], by linarith [c.inv, c.gap 5 7], c.pos.trans_le m.1,
    by linarith [c.width, c.data.gap 1 7, m.2, c.data.pos], by linarith [c.inv, c.gap 1 7, m.1]⟩

theorem flat (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) ≤ w ^ 2 * (e ^ 5 * (1 + e ^ 5)) := by
  have := c.pos; grw [m.2, c.width]; field_simp; linarith [c.gap 0 8]

theorem inv_pow_five_pow_five_le : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ w ^ 2 * (((w : ℝ) ^ 5) ^ 2)⁻¹ := by have := c.le.pos; field_simp; exact (c.le.pow 17).one_le

theorem mass_mem (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) * (e ^ 5 * (1 + e ^ 5)) ∈ Icc (w : ℝ)⁻¹ (e ^ 3) := by
  have := c.pos; have := this.trans_le m.1
  constructor
  · grw [c.inv, ← m.1]; linarith [c.gap 6 7, c.gap 0 11, c.gap 0 16]
  · grw [m.2]; field_simp; linarith [c.small, c.gap 0 6, c.gap 0 11]

theorem rk_mem (t : A.Steady w e τ s) (f : Beyond (w ^ 5) ξ) (g) : s - e ≤ rk (A.Y ξ g τ) ∧ rk (A.Y ξ g τ) ≤ s + e := by
  simpa only [add_zero] using t f g 0 (by simp [c.pos.le])

variable [Averages L] [Fintype G]

theorem expect_excess_le₂ (t : A.Steady w e τ s) (b : A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X) (l : ξ₀ < ξ) (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ')
    (n : |ξ - ξ'| ≤ e ^ 5) : 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g ⊔ A.Y ξ' g τ) ≤ 3 * e * cop G w := by
  have k := c.le; have i := k.fits (k.pow 5); have p : 0 < cop G w := i.co_pos; have := c.pos
  have key (g) : exc (A.Y ξ g (τ - (w : ℝ)⁻¹)) (A.Y ξ' g τ) ≤ 2 * e := by
    have : A.Y ξ g (τ - (w : ℝ)⁻¹) ≤ A.Y ξ' g (τ + -e ^ 3) := by
      refine (k.step_le (f.of_le k.pos.le (k.le_pow 5)) (f'.of_le k.pos.le (k.le_pow 5)) n (by linarith [c.inv, c.gap 5 7])
        (by linarith [c.gap 0 5]) g _).trans (Flag.step_le _ ?_)
      grw [show 12 * A.b / A.ι ≤ e⁻¹ from (div_le_iff₀ A.ι_pos).2 (by linarith [c.data.b, A.b_pos]), c.inv, show e⁻¹ * e ^ 5 = e ^ 4 by field_simp]
      linarith [c.gap 3 4, c.gap 3 7]
    grw [this, excess_of_ge₂ (Flag.step_le _ (by linarith [c.gap 0 3]))]
    linarith [t f' g (-e ^ 3) (by rw [abs_neg, abs_of_pos (by positivity)]), c.rk_mem t f' g]
  grw [Finset.expect_le_expect fun g _ => (excess_K_sup_le i g (A.on_Y ξ' g τ) g X).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (key g) p.le)),
    Finset.expect_add_distrib, b.le le_rfl f l, Fintype.expect_const, ← add_mul]
  gcongr; linarith [c.inv, c.gap 1 7]

variable [Stepanov L]

theorem exists_steady (x) : ∃ τ ∈ Icc x (x + e), ∃ s, A.Steady w e τ s := by
  have p := c.pos
  obtain ⟨ξ₁, f₁⟩ := (eventually_beyond (w ^ 5)).exists
  obtain ⟨τ, m, k⟩ := exists_flat (n := ⌈2 / e⌉₊) (θ := 2 * e ^ 3) (by simp) (A.Y ξ₁ 1) x (by positivity) (by positivity)
  refine ⟨τ, ⟨m.1, m.2.trans ?_⟩, rk (A.Y ξ₁ 1 τ), fun ξ f g x n => ?_⟩
  · grw [Nat.ceil_lt_add_one (by positivity)]; gcongr; field_simp; nlinarith [c.small]
  grw [← Nat.le_ceil (2 / e), inv_div] at k
  have a := c.le.one_law f f₁ (τ + x - (w : ℝ)⁻¹); have b := c.le.one_law f₁ f (τ + x)
  obtain ⟨⟩ := abs_le.1 n
  rw [sub_add_cancel] at a; rw [c.inv] at a b; rw [A.rk_Y ξ g]
  have := c.gap 3 7; have := c.gap 1 7
  have mono (x y) (l : x ≤ y) := rk_mono ((A.Y ξ₁ 1).step_le l)
  constructor
  · linarith [mono (τ + x + e ^ 7) (τ + 2 * e ^ 3) (by linarith), mono (τ - 2 * e ^ 3) τ (by linarith)]
  · linarith [mono (τ - 2 * e ^ 3) (τ + x - e ^ 7) (by linarith), mono τ (τ + 2 * e ^ 3) (by linarith)]

theorem exists_grid (l : e ≤ d) (x) : ∃ τ s : ℕ → ℝ, (∀ k : ℕ, τ k ∈ Icc (x - d + k * d) (x + k * d)) ∧ ∀ k, A.Steady w e (τ k) (s k) := by
  choose τ m s t using fun k : ℕ => c.exists_steady (x - d + k * d)
  exact ⟨τ, s, fun k => ⟨(m k).1, by linarith [(m k).2]⟩, t⟩

theorem exists_level (t : A.Steady w e τ s) : ∃ X, A.Level w e τ s X := by
  obtain ⟨X, o, b, p, q⟩ := c.le.exists_sections τ
  have := c.gap 3 7; have := c.gap 1 7; have := c.inv
  refine ⟨X, b, t, o, fun f => le_trans (mul_le_mul_of_nonneg_right ?_ (c.le.fits (c.le.pow 5)).co_pos.le) (p f), fun f m => ?_⟩
  · linarith [t f 1 (w : ℝ)⁻¹ (by rw [abs_of_pos] <;> linarith)]
  obtain ⟨a, b⟩ := c.mass_mem m
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.short m).fits.co_pos.le) (q f (c.short m).fits ⟨a, by linarith [c.gap 0 3]⟩)
  linarith [t f 1 _ ((abs_of_pos (by linarith)).trans_le b)]

end Scale

variable (L) in
structure Leaves where
  τ : ℕ → ℝ
  X : ℕ → L.Sub Unit
  z : ℕ → L.Sub Unit
  r : ℕ → ℝ
  neutral (k) : Neutral (z k)
  mem (k) : r k ∈ Icc 0 1

variable (A) (B : Leaves L)

@[simp] def onStrips (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => A.Y ξ g (B.τ k)
  | (.upper, k) => B.X k
  | (.test, k) => B.z k
  | (.twist, k) => A.K w ξ (δ * (1 + δ)) (B.r k * h + h * δ) g

variable [Locals L]

@[simp] def atPlace (h ξ : ℝ) (g : G) (ω : PrimePlace L) : Kind × ℕ → (Loc ω.2 (D.thick h (ξ - A.t) ω)).Sub Unit
  | (.lower, k) => redAt _ _ (A.Y ξ g (B.τ k))
  | (.upper, k) => redAt _ _ (A.Y (ξ + log ω.1) (g * A.F ω) (B.τ k))
  | (.test, k) => redAt _ _ (B.z k)
  | (.twist, k) => twistAt _ _ (D.thick (B.r k * h) (ξ - A.t) ω)

variable [Fintype G]

theorem meas_atPlace (h ξ g i) : Meas Prod.snd (D.thick h (ξ - A.t)) (A.atPlace B h ξ g · i) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i <;> simp only [atPlace]
  · exact Meas.redAt _
  · have m (i) : MeasurableSet ((fun ω : PrimePlace L => (ω.1, A.F ω)) ⁻¹' {i}) :=
      measurableSet_setOfPred.2 (((IsMarks.of_prime id).prod A.marks).measurable (fun j _ => j = i) fun _ => measurable_const)
    have := Meas.splice (fun i : Nat.Primes × G => Meas.redAt (v := Prod.snd) (a := D.thick h (ξ - A.t)) (A.Y (ξ + log i.1) (g * i.2) (B.τ k))) m
    dsimp only at this; exact this
  · exact Meas.redAt _
  · exact Meas.twistAt (measurable_thick ..)

variable {A} [Averages L] [Stepanov L]

theorem Scale.far_leaves (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) P) (l : ξ₀ ≤ P) {s : ℕ → ℝ}
    (t : ∀ k, A.Steady w e (B.τ k) (s k)) (b : ∀ k, A.Below w ξ₀ (B.τ k - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (B.X k)) (o : ∀ k, On A.S (B.z k))
    (E : Term (Kind × ℕ)) (n : E.size ≤ w) :
    𝔼 g, max (∫ ω, shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P) 0 ≤
      E.size * (7 * e ^ 6) := by
  have k := c.le; have S := c.short m; have := c.pos; have ph := S.thick; have pos := (k.pow 5).far_pos f
  have : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  refine (k.far_terms (ε := 3 * e) S f' (A.meas_atPlace B h ξ) (fun g ω i => On.compl ?_ A.disjoint) (fun g i => ?_) (by positivity)
    (fun ω mem fine i => ?_) E n).trans (by nlinarith [c.gap 6 10, E.one_le_size])
  · obtain ⟨_ | _ | _ | _, j⟩ := i
    exacts [on_redAt (A.on_Y ..), on_redAt (A.on_Y ..), on_redAt (o j), on_twistAt]
  · have K := k.ht_K S.fits (c.flat m) S.fits.thick le_rfl ξ g
    have ind {Y : L.Sub Unit} (o : On A.S Y) (b) (l : ht Y ≤ w * exp (ξ - A.t)) : Light (w ^ 11 * exp (ξ - A.t)) (A.Kb w (e ^ 5) h ξ g) Y :=
      (Light.of_indep (On.indep o (A.on_K ..) A.disjoint.symm) b K.1 l K.2).mono (by rw [← add_mul]; gcongr; linarith [k.gap 1 11, k.gap 4 11, k.pos])
    obtain ⟨_ | _ | _ | _, j⟩ := i
    · exact ind (A.on_Y ..) (A.bundle_markingAverage ..) (k.ht_Y (f.of_le k.pos.le (k.le_pow 5)) ..)
    · exact k.light (b j).1 S.fits (c.flat m) pos.le g
    · exact ind (o j) (B.neutral j).1 ((B.neutral j).2.trans_le (by positivity))
    obtain ⟨r, r'⟩ := B.mem j
    have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
    have K := k.ht_K S.fits (c.flat m) (by positivity) le ξ g
    exact (Light.of_le (A.K_le _ _ S.fits (by positivity) le le_rfl le_rfl) K.1 K.2).mono (by grw [k.pow_le 4 11])
  have zero {α} [Lattice α] [OrderBot α] [RankLattice α] {x y : G → α} (l : ∀ g, x g ≤ y g) : 𝔼 g, exc (x g) (y g) ≤ 3 * e * cop G w := by
    simp only [excess_eq_zero₂.2 (l _), Finset.expect_const_zero]; positivity
  have a := thick_pos fine.1 ph (ξ - A.t)
  obtain ⟨_ | _ | _ | _, j⟩ := i
  · exact zero fun _ => le_sup_left
  · have := (k.pow 5).far_pos f'; have := S.pos; obtain ⟨⟩ := mem
    refine le_trans ?_ (c.expect_excess_le₂ (ξ := ξ + P + e ^ 5) (ξ' := ξ + log ω.1) (t j) (b j) (by linarith) (f.mono (by linarith)) (f.mono (by linarith))
      (by rw [abs_of_pos] <;> linarith))
    conv_rhs => rw [← expect_mul_right _ (A.F ω)]
    refine Finset.expect_le_expect fun g _ => le_trans ?_ ((redAt ω.2 (D.thick h (ξ - A.t) ω)).excess_spec_le ..)
    rw [redAt_sup_indep (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint), sup_comm]; rfl
  · exact zero fun _ => le_sup_left
  refine zero fun g => ?_
  obtain r | r := (B.mem j).1.eq_or_lt
  · rw [atPlace, twistAt_eq_top a (by simp [← r, PrimeDivisors.thick])]; simp
  · exact ((k.redLE_thick_K_Kp S fine mem ξ g (mul_pos r ph) (mul_le_of_le_one_left ph.le (B.mem j).2)).le_sup_twistAt fine.regular a).trans (sup_comm ..).le

end GaussianFoundations.Motives.Marks.Setup
