import Gln.GaussianModel.Foundations.Motives.GaloisMarks.ValueBounds

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] {I : Type*} {N X Y : L.Sub Unit} {S : Set Site}

theorem inf_sup_indep (x : Indep X N) (y : Indep Y N) : X ⊓ Y ⊔ N = (X ⊔ N) ⊓ (Y ⊔ N) := by simpa using inf_sup_pow x y

theorem dist_sup_indep (x : Indep X N) (y : Indep Y N) : dist (X ⊔ N) (Y ⊔ N) = dist X Y * (1 - rk N) := by simpa using dist_sup_pow x y

theorem abs_rk_sub_le_of {L' : Lin} [Ranked L'] (φ : Spec L L') {x y : L'.Sub Unit} {r} (h : dist x y ≤ r) : |rk X - rk Y| ≤ dist x (φ X) + dist y (φ Y) + r := by
  rw [← φ.rk_eq X, ← φ.rk_eq Y]; linarith [abs_rk_sub_le (φ X) (φ Y), dist_triangle4 (φ X) x y (φ Y), dist_comm (φ X) x]

theorem shares_sup {x : I → L.Sub Unit} (h : ∀ i, On S (x i)) (n : On S N) (o : On Sᶜ Y) (p : rk Y < 1) (t) : shares (N ⊔ Y) x t = shares N x t := by
  have k i := (On S).sup (h i) n
  simp only [shares, ← sup_assoc]
  rw [← t.map_eval (Flag.isLat_class (On S)) k (· ⊔ Y) (fun _ _ _ _ => sup_sup_distrib_right ..)
    fun _ _ a b => inf_sup_indep (On.indep_compl a o) (On.indep_compl b o), (On.indep_compl n o).rk_sup,
    (On.indep_compl (t.eval_mem (Flag.isLat_class (On S)) k) o).rk_sup, ← mul_div_mul_right _ (1 - rk N) (sub_pos.2 p).ne']
  congr 1 <;> ring

variable [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w : ℕ} {e h H ℓ ξ P : ℝ} {ω : PrimePlace L}

namespace Setup
variable (A : Setup D G)

structure Copy where
  ϖ : Equiv.Perm Site
  fix : ∀ s ∈ A.S, ϖ s = s
  disjoint : Disjoint (A.C.sites ∪ A.S) (ϖ '' A.C.sites)

instance : Nonempty A.Copy := let ⟨ϖ, a, b⟩ := exists_copy A.countable A.C.countable (A.C.countable.union A.countable) A.disjoint.symm; ⟨ϖ, a, b⟩

variable {A} (U : A.Copy) (B : Leaves L)

namespace Copy

def K (w : ℕ) (ξ ℓ H : ℝ) (g : G) : L.Sub Unit := A.K w ξ ℓ H g ⊔ perm U.ϖ (A.StripKernel w (w ^ 5) ξ g)

@[simp] def leaves (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => perm U.ϖ (B.X k)
  | i => A.onStrips B w δ h ξ g i

def σ (w : ℕ) (δ h : ℝ) (E : Term (Kind × ℕ)) (ξ : ℝ) (g : G) : ℝ := shares (U.K w ξ (δ * (1 + δ)) (h * (1 + δ)) g) (U.leaves B w δ h ξ g) E

omit [Locals L] [Fintype G] in
theorem indep {ξ' ℓ' H' g g'} : Indep (A.K w ξ ℓ H g) (perm U.ϖ (A.K w ξ' ℓ' H' g')) := On.indep (On.inl (A.on_K ..)) (On.image (A.on_K ..) _) U.disjoint

omit [Locals L] in
theorem rk_K (k : A.BoundsData w) (f : Fits w ℓ H) (ξ g) : rk (U.K w ξ ℓ H g) = 1 - co G w ℓ H * cop G w := by
  simp [K, U.indep.rk_sup, A.rk_K _ _ f, A.rk_K _ _ (k.fits (k.pow 5))]

theorem near (k : A.BoundsData w) (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) (o : A.Fine ω)
    (m : log ω.1 ∈ Ico P (P + ((w : ℝ) ^ 26)⁻¹)) (g) :
    dist (redAt ω.2 (D.thick ((w : ℝ) ^ 26)⁻¹ (ξ - P - A.t) ω) (U.K w ξ ℓ H (g * A.F ω))) (redAt _ _ (U.K w (ξ - P) ℓ H g)) ≤
      8 / w * (co G w ℓ H * cop G w) := by
  have pw := k.pos
  obtain ⟨r, hr⟩ : ∃ r, ((w : ℝ) ^ 26)⁻¹ = r := ⟨_, rfl⟩
  have pr : 0 < r := by rw [← hr]; positivity
  have eq : ((w : ℝ) ^ 25)⁻¹ = w * r := by rw [← hr]; field_simp
  rw [hr] at m ⊢
  have a := thick_pos o.1 pr (ξ - P - A.t)
  have key {ℓ H} (f : Fits w ℓ H) (l : ((w : ℝ) ^ 25)⁻¹ ≤ ℓ) (l' : ((w : ℝ) ^ 25)⁻¹ ≤ H) :
      let N := A.K w (ξ + r) (ℓ - r) (H - r) (g * A.F ω)
      A.K w ξ ℓ H (g * A.F ω) ≤ N ∧ ReductionLE ω.2 (D.thick r (ξ - P - A.t) ω) (A.K w (ξ - P) ℓ H g) N ∧ (1 - 2 / w) * co G w ℓ H ≤ 1 - rk N := by
    rw [eq] at l l'
    have f' : Fits w (ℓ - r) (H - r) := by obtain ⟨⟩ := f; constructor <;> nlinarith [k.big]
    refine ⟨A.K_le _ _ f f'.thick.le (by linarith) (by linarith) (by linarith),
      o.crosses g f f'.thick.le pr (by linarith) (by linarith [m.2]) (by linarith [m.1]), ?_⟩
    rw [A.rk_K _ _ f', sub_sub_cancel]; unfold co; field_simp; nlinarith [f.pos, f.thick, mul_pos pw (mul_pos pr pr)]
  obtain ⟨x, y, z⟩ := key f l l'
  obtain ⟨x', y', z'⟩ := key (k.fits (k.pow 5)) (by grw [← pow_mul, k.pow_le 10 25]) (by rw [← pow_mul])
  have u := (redAt ω.2 (D.thick r (ξ - P - A.t) ω)).mono (sup_le_sup x ((perm U.ϖ).mono x'))
  have v := sup_le_sup (y.le o.regular a) (ReductionLE.le (R := perm U.ϖ _) (Q := perm U.ϖ _) (by simpa only [ReductionLE, Integers.locDist_perm, Emb.rk_eq] using y') o.regular a)
  rw [← redAt_sup_indep U.indep, ← redAt_sup_indep U.indep] at v
  have := f.co_pos (G := G); have : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have : 0 ≤ 1 - 2 / (w : ℝ) := sub_nonneg.2 ((div_le_one pw).2 (by linarith [k.big]))
  refine ((dist_triangle_right ..).trans (add_le_add (dist_of_le u).le (dist_of_le v).le)).trans ?_
  simp only [Spec.rk_eq]; rw [← K, ← K, U.rk_K k f, U.rk_K k f, U.indep.rk_sup, Emb.rk_eq]
  grw [← mul_le_mul z z' (by positivity) (sub_nonneg.2 (rk_le_one _))]
  have : 0 ≤ 8 / (w : ℝ) ^ 2 * (co G w ℓ H * cop G w) := by positivity
  linear_combination this

end Copy

namespace Scale
variable {B} {s : ℕ → ℝ} (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (x : ∀ k, A.Level w e (B.τ k) (s k) (B.X k))
include c m x

theorem light_leaves (ξ g i) : Light (w ^ 9 * exp (-A.t) + 2 * w ^ 4 * exp (ξ - A.t)) (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)
    (U.leaves B w (e ^ 5) h ξ g i) := by
  have k := c.le; have f := (c.short m).fits; have f' := k.fits (k.pow 5); have := c.pos; have := (c.short m).thick
  have K {H} (p : 0 < H) (l : H ≤ h * (1 + e ^ 5)) : Bdl (U.K w ξ (e ^ 5 * (1 + e ^ 5)) H g) ∧
      ht (U.K w ξ (e ^ 5 * (1 + e ^ 5)) H g) ≤ 2 * w ^ 4 * exp (ξ - A.t) * (1 - rk (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)) := by
    obtain ⟨a, b⟩ := k.ht_K f (c.flat m) p l ξ g
    obtain ⟨a', b'⟩ := k.ht_K f' c.inv_pow_five_pow_five_le f'.thick le_rfl ξ g
    refine ⟨Bdl.sup a (by simpa), ?_⟩
    rw [Copy.K, Copy.K, U.indep.ht_sup a (by simpa), U.indep.rk_sup, ht_perm _ a', Emb.rk_eq]
    linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 (rk_le_one (A.StripKernel w (w ^ 5) ξ g))),
      mul_le_mul (sub_le_sub_left (rk_mono (A.K_le ξ g f p.le l le_rfl le_rfl)) 1) b' (ht_nonneg a') (sub_nonneg.2 (rk_le_one _))]
  have T {X} (x : Trimmed (w ^ 9 * exp (-A.t)) X) := Light.of_trimmed x (by positivity) (K f.thick le_rfl).1 (K f.thick le_rfl).2
  obtain ⟨_ | _ | _ | _, j⟩ := i
  · have t := (x j).trimmed
    exact T ⟨by simpa using t.bdl, fun {Y} b l => by
      simpa [ht_perm _ b, ht_perm _ t.bdl] using t.le (Y := perm U.ϖ⁻¹ Y) (by simpa) (by simpa using (perm U.ϖ⁻¹).mono l)⟩
  · exact T (x j).trimmed
  · exact T ⟨(B.neutral j).1, fun b l => (sub_nonpos.2 ((B.neutral j).2.trans_le (ht_nonneg b))).trans (mul_nonneg (by positivity) (sub_nonneg.2 (rk_mono l)))⟩
  obtain ⟨r, r'⟩ := B.mem j
  have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
  have l := A.K_le ξ g f (by positivity) le le_rfl le_rfl
  have := (Light.of_le (sup_le_sup_right l _) (K (by positivity) le).1 (K (by positivity) le).2).mono
    (le_add_of_nonneg_left (b := w ^ 9 * exp (-A.t)) (by positivity))
  simp only [Light, Copy.K, redAt_sup_indep U.indep, ← sup_sup_distrib_right] at this
  simpa only [Light, Copy.leaves, onStrips, Copy.K, redAt_sup_indep U.indep, sup_assoc] using this

omit x in
theorem near_leaves (o : A.Fine ω) (mem : log ω.1 ∈ Ico P (P + ((w : ℝ) ^ 26)⁻¹)) (g i) :
    letI r := redAt ω.2 (D.thick ((w : ℝ) ^ 26)⁻¹ (ξ - P - A.t) ω)
    dist (r (U.leaves B w (e ^ 5) h ξ (g * A.F ω) i) ⊔ r (U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (g * A.F ω)))
      (r (U.leaves B w (e ^ 5) h (ξ - P) g i) ⊔ r (U.K w (ξ - P) (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) g)) ≤
        8 / w * (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w) := by
  have k := c.le; have S := c.short m; have pw := k.pos; have := c.pos; have := S.thick
  have pc : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have small : ((w : ℝ) ^ 25)⁻¹ ≤ e * e ^ 5 := by grw [← k.le_pow 25]; linarith [c.inv, c.gap 6 7]
  have near {H} (a : h * e ^ 5 ≤ H) (b : H ≤ h * (1 + e ^ 5)) := (U.near (ξ := ξ) k ⟨S.fits.pos, S.fits.le, lt_of_lt_of_le (by positivity) a, b.trans S.fits.thin⟩
    (by linarith [c.gap 5 6, c.gap 0 10]) (by grw [small, ← a, ← m.1]) o mem g).trans
      (show _ ≤ 8 / w * (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w) by gcongr _ * (?_ * _); unfold co; gcongr)
  obtain ⟨_ | _ | _ | _, j⟩ := i <;> simp only [Copy.leaves, onStrips]
  iterate 3 exact (dist_sup_sup ..).trans (by simpa only [Copy.leaves, onStrips, dist_self, zero_add] using near (by linarith) le_rfl)
  obtain ⟨r, r'⟩ := B.mem j
  have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
  simpa only [Copy.leaves, onStrips, Copy.K, redAt_sup_indep U.indep, ← sup_assoc,
    fun a ξ g => sup_eq_left.2 ((redAt ω.2 a).mono (A.K_le ξ g S.fits (by positivity) le le_rfl le_rfl))] using near (by nlinarith) le

theorem compare_low (f : Beyond (w ^ 6) ξ) (E) :
    ∀ᶠ P in atTop, 𝔼 g', 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - U.σ B w (e ^ 5) h E (ξ - P) g'| ≤ E.size * e := by
  classical
  have k := c.le; have S := c.short m; have pw := k.pos; have := c.pos; have := S.thick; have := E.size_pos
  have pr : 0 < ((w : ℝ) ^ 26)⁻¹ := by positivity
  have pc : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  have pm := mul_pos (S.fits.co_pos (G := G)) pc
  have T ξ := cost_lengthBound_expect fun g => sub_sub_cancel (1 : ℝ) _ ▸ U.rk_K k S.fits ξ g ▸ (Light.tracks (c.light_leaves U m x ξ g) E).hasTotalLengthLeCost_dist_of_tracks
  filter_upwards [mean_remote (D := D) (T ξ) pr (ξ - A.t) ((w : ℝ) ^ 26)⁻¹ (mul_pos (by positivity : 0 < E.size / w ^ 27) pm), eventually_ge_atTop ξ,
    eventually_beyond (w ^ 13), eventually_all.2 (A.eventually_colour pr)] with P high l far col
  have low := mean_thick (D := D) (T (ξ - P)) pr (ξ - P - A.t) ((w : ℝ) ^ 26)⁻¹ P
  rw [sub_right_comm] at high
  set u := fun (y : G) => 𝔼 g, |U.σ B w (e ^ 5) h E ξ (g * y) - U.σ B w (e ^ 5) h E (ξ - P) g| with hu
  have main : MeanLE (window D ((w : ℝ) ^ 26)⁻¹ P) (18 * E.size / w ^ 27) fun ω => u (A.F ω) := by
    refine (((high.add low).div pm.le).add (.const _ (E.size * (8 / w)))).mono ?_
      ((k.ae_fine (far.of_le (by positivity) (k.pow_le 5 13))).mono fun ω ⟨mem, o⟩ => ?_)
    · generalize co G w _ _ * cop G w = μ at *
      have : w ^ 9 * exp (-A.t) + 2 * w ^ 4 * exp (ξ - P - A.t) ≤ w ^ 19 * exp (-A.t) := by
        grw [show ξ - P - A.t ≤ -A.t by linarith, ← add_mul]; gcongr; linarith [k.gap 9 19, k.gap 4 19, (k.pow 19).pos]
      grw [this, mul_assoc _ _ (exp P), ← exp_add, show ξ - P - A.t + P = ξ + -A.t by ring, exp_add, ← show _ ≤ exp ξ from f, real_window,
        ((k.pow 13).weight far pr.le le_rfl).2]
      field_simp; norm_num
    rw [← expect_mul_right _ (A.F ω), ← Finset.expect_add_distrib, Finset.expect_div, ← Fintype.expect_const (ι := G) (E.size * (8 / w)), ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun g _ => ?_
    simp only [Copy.σ, shares, U.rk_K k S.fits, sub_sub_cancel]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos pm, div_add' _ _ _ pm.ne', mul_assoc E.size]; gcongr ?_ / _
    have near := E.sum_le (c.near_leaves (B := B) (ξ := ξ) U m o mem g)
    with_reducible exact abs_rk_sub_le_of (redAt ω.2 _) ((E.dist_le _ _).trans near)
  have eq (ω) : u (A.F ω) = ∑ y, (A.F ⁻¹' {y}).indicator (fun _ => u y) ω := by simp [indicator_apply]
  have int (y) (_ : y ∈ Finset.univ) := (integrable_const (μ := window D ((w : ℝ) ^ 26)⁻¹ P) (u y)).indicator (A.measurableSet_F {y})
  simp only [eq] at main
  replace main := main.integral_le (integrable_finsetSum _ int)
  simp only [integral_finsetSum _ int, integral_indicator_const _ (A.measurableSet_F _), smul_eq_mul] at main
  grw [← Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (col y) (by positivity : 0 ≤ u y), ← Finset.mul_sum, ← Fintype.card_mul_expect] at main
  have swap : 𝔼 y, u y = 𝔼 g', 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - U.σ B w (e ^ 5) h E (ξ - P) g'| :=
    (Finset.expect_comm ..).trans (Finset.expect_congr rfl fun g _ => Fintype.expect_equiv (.mulLeft g) _ _ fun _ => rfl)
  grw [← swap, ← show 36 * (w : ℝ)⁻¹ ≤ e by linarith [c.inv, c.gap 1 7]]
  generalize 𝔼 y, u y = a at *; field_simp at main ⊢; linarith

theorem exists_share (E) : ∃ a, ∀ ξ, Beyond (w ^ 6) ξ → 𝔼 g, |U.σ B w (e ^ 5) h E ξ g - a| ≤ 2 * (E.size * e) := by
  obtain ⟨ξ₁, f₁⟩ := (eventually_beyond (w ^ 6)).exists
  refine ⟨𝔼 g, U.σ B w (e ^ 5) h E ξ₁ g, fun ξ f => ?_⟩
  have low {ξ} f := (tendsto_atTop_add_const_left _ ξ tendsto_id).eventually (c.compare_low (ξ := ξ) U m x f E)
  obtain ⟨P, a, b⟩ := ((low f).and (low f₁)).exists
  simp only [id, sub_add_cancel_left] at a b
  generalize U.σ B w (e ^ 5) h E = σ at *
  refine le_trans ?_ ((add_le_add a b).trans_eq (two_mul _).symm)
  rw [← Finset.expect_add_distrib]; refine Finset.le_expect Finset.univ_nonempty fun y _ => ?_
  grw [Finset.expect_le_expect fun g _ => abs_sub_le (σ ξ g) (σ (-P) y) _, Finset.expect_add_distrib, Fintype.expect_const]; gcongr _ + ?_
  grw [← Finset.abs_expect_le, Finset.expect_sub_distrib, Fintype.expect_const, abs_sub_comm]

variable [Averages L] (z : ∀ k, On A.S (B.z k))
include z

omit [Locals L] in
theorem remove_average (f : Beyond (w ^ 5) ξ) (E) :
    𝔼 g, |shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - U.σ B w (e ^ 5) h E ξ g| ≤ E.size * (9 * e) := by
  have k := c.le; have fit := (c.short m).fits; have fit' := k.fits (k.pow 5); have := c.pos
  have pc : 0 < cop G w := fit'.co_pos; have pb := fit.co_pos (G := G)
  set K := U.K w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5))
  refine le_trans (Finset.expect_le_expect fun g _ => ?_) (E.expect_sum_le (f := fun g i =>
    dist (A.onStrips B w (e ^ 5) h ξ g i ⊔ K g) (U.leaves B w (e ^ 5) h ξ g i ⊔ K g) / (co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) * cop G w)) fun i => ?_)
  · rw [← shares_sup (S := A.C.sites ∪ A.S) (Y := perm U.ϖ (A.StripKernel w (w ^ 5) ξ g)) ?_ (On.inl (A.on_K ..)) (On.compl (On.image (A.on_K ..) _) U.disjoint)
      (by simpa [A.rk_K _ _ fit']), ← Copy.K]
    · simp only [Copy.σ, shares, U.rk_K k fit, sub_sub_cancel]
      grw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (mul_pos pb pc), abs_rk_sub_le, E.dist_le, E.sum_div]
    · rintro ⟨_ | _ | _ | _, j⟩
      exacts [On.inr (A.on_Y ..), (x j).on, On.inr (z j), On.inl (A.on_K ..)]
  obtain ⟨_ | _ | _ | _, j⟩ := i
  rotate_left; iterate 3 simp [this.le]
  have key (g) : dist (A.Y ξ g (B.τ j) ⊔ K g) (perm U.ϖ (B.X j) ⊔ K g) = (2 * exc (B.X j) (A.StripKernel w (w ^ 5) ξ g ⊔ A.Y ξ g (B.τ j)) +
      rk (A.Y ξ 1 (B.τ j)) * cop G w - exc (B.X j) (A.StripKernel w (w ^ 5) ξ g)) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) := by
    have i {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : Indep (perm U.ϖ (X ⊔ A.StripKernel w (w ^ 5) ξ g)) (A.Kb w (e ^ 5) h ξ g) :=
      On.indep (On.copy (On.mono ((On _).sup o (On.inl (A.on_K ..))) (union_comm ..).le) U.fix) (A.on_K ..)
        (A.disjoint.union_right (disjoint_union_left.1 U.disjoint).1).symm
    conv_lhs => rw [← On.fixed (A.on_Y ξ g (B.τ j)) U.fix]; simp only [K, Copy.K, sup_comm _ (perm U.ϖ (A.StripKernel ..)), ← sup_assoc]
    simp only [sup_comm (perm U.ϖ (A.StripKernel ..)), ← Hom.map_sup]
    have r := (On.indep (A.on_K w ξ (((w : ℝ) ^ 5) ^ 2)⁻¹ (((w : ℝ) ^ 5) ^ 5)⁻¹ g) (A.on_Y ξ g (B.τ j)) A.disjoint).rk_sup
    rw [dist_sup_indep (i (On.inr (A.on_Y ..))) (i (x j).on), Emb.dist_eq, A.rk_K _ _ fit, dist_comm, dist_eq_two_mul_excess, sup_comm (A.Y ξ g _)]
    simp only [exc, sup_assoc, sup_left_idem, r, A.rk_K _ _ fit', A.rk_Y ξ g]; ring
  simp only [onStrips, Copy.leaves, key, ← Finset.expect_div, ← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    ← Finset.mul_expect, Fintype.expect_const]
  grw [c.expect_excess_le₂ (x j).steady (x j).toBelow ((k.pow 5).far_pos f) f f (by simp [this.le]), ← (x j).probe f, (c.rk_mem (x j).steady f 1).2]
  generalize co G w (e ^ 5 * _) _ = μ at *; field_simp; linarith

variable [Stepanov L]

theorem any_window (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) P) (E : Term _) (n : E.size ≤ w) :
    𝔼 g, |∫ ω, shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P| ≤
      E.size ^ 3 * (21 * e ^ 6) := by
  have k := c.le; have S := c.short m; have pe := c.pos; have ph := S.thick; have pb := S.fits.co_pos (G := G)
  have far := c.far_leaves B m f f' ((k.pow 5).far_pos f').le (fun j => (x j).steady) (fun j => (x j).toBelow) z
  have int (g) (E : Term _) : Integrable (fun ω => shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)))
      (window D (e ^ 5) P) := (integrable_const _).sub (integrable_rk (meas_eval (A.meas_atPlace B h ξ g) E) ph)
  have rem := E.remark (e := 7 * e ^ 6) (d := fun E => -𝔼 g, ∫ ω,
    shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P) (by positivity) (fun a b => ?_) (fun i => ?_)
    fun t l => neg_le_neg (by grw [Finset.expect_le_expect fun _ _ => le_max_left _ 0, far t (l.trans n), ← le_self_pow₀ t.one_le_size two_ne_zero])
  · simp only [show ∀ x : ℝ, |x| = 2 * max x 0 - x by grind, Finset.expect_sub_distrib, ← Finset.mul_expect]
    nlinarith [far E n, le_self_pow₀ E.one_le_size three_ne_zero, c.gap 0 6]
  · simp only [← neg_add, ← Finset.expect_add_distrib, ← integral_add (int _ _) (int _ _)]
    congr! 4 with g - ω
    simp only [shares, Term.eval]
    linear_combination rk_sup_add_inf (a.eval fun i => A.onStrips B w (e ^ 5) h ξ g i ⊔ A.Kb w (e ^ 5) h ξ g)
      (b.eval fun i => A.onStrips B w (e ^ 5) h ξ g i ⊔ A.Kb w (e ^ 5) h ξ g) / (1 - rk (A.Kb w (e ^ 5) h ξ g)) -
        rk_sup_add_inf (a.eval (A.atPlace B h ξ g ω)) (b.eval (A.atPlace B h ξ g ω))
  rw [← integral_expect fun g => int g _, ← integral_neg]
  refine ((MeanLE.const _ (3 * e)).mono (by grw [(k.window_mem S f').2]; linarith [c.gap 6 11]) (ae_lies.mono fun ω o => ?_)).integral_le
    (integrable_expect fun g => int g _).neg
  have ind {Y : L.Sub Unit} (o : On A.S Y) (g) : (rk (Y ⊔ A.Kb w (e ^ 5) h ξ g) - rk (A.Kb w (e ^ 5) h ξ g)) / (1 - rk (A.Kb w (e ^ 5) h ξ g)) = rk Y := by
    rw [(On.indep o (A.on_K ..) A.disjoint.symm).rk_sup, A.rk_K _ _ S.fits, sub_sub_cancel, div_eq_iff pb.ne']; ring
  obtain ⟨_ | _ | _ | _, j⟩ := i <;> simp only [shares, Term.eval, onStrips, atPlace, Spec.rk_eq]
  · simp [ind (A.on_Y ..), pe.le]
  · have := (le_div_iff₀ pb).2 ((x j).strips f m)
    have u := Finset.expect_le Finset.univ_nonempty fun g _ => (c.rk_mem (x j).steady (f.mono (le_add_of_nonneg_right (log_prime_pos ω.1).le)) (g * A.F ω)).2
    simp only [exc, A.rk_K _ _ S.fits, sub_sub_cancel, Finset.expect_sub_distrib, ← Finset.expect_div] at this ⊢; linarith
  · simp [ind (z j), pe.le]
  obtain ⟨r, r'⟩ := B.mem j
  have a := thick_pos o ph (ξ - A.t); have := k.pos
  have fit : Fits w (e ^ 5 * (1 + e ^ 5)) (B.r j * h + h * e ^ 5) := ⟨S.fits.pos, S.fits.le, by positivity, by nlinarith [S.fits.thin]⟩
  rw [show D.thick (B.r j * h) (ξ - A.t) ω = B.r j * D.thick h (ξ - A.t) ω by simp [PrimeDivisors.thick, mul_assoc],
    rk_twistAt _ (by positivity) (mul_le_of_le_one_left a.le r')]
  simp only [fun g => sup_eq_left.2 (A.K_le ξ g S.fits fit.thick.le (by nlinarith) le_rfl le_rfl)]
  simp only [A.rk_K _ _ S.fits, A.rk_K _ _ fit, sub_sub_cancel, sub_sub_sub_cancel_left, Fintype.expect_const, co]; field_simp
  nlinarith [c.gap 1 5, c.gap 0 6]

theorem one_share (E : Term _) (n : E.size ≤ w) : ∃ a, ∀ ξ P, Beyond (w ^ 6) ξ → Beyond (w ^ 6) P →
    𝔼 g, |∫ ω, rk (E.eval (A.atPlace B h ξ g ω)) - a ∂window D (e ^ 5) P| ≤ E.size ^ 3 * (43 * e ^ 6) := by
  obtain ⟨U⟩ : Nonempty A.Copy := inferInstance
  obtain ⟨a, ha⟩ := c.exists_share U m x E
  have k := c.le; have S := c.short m; have pe := c.pos; have := E.size_pos
  have low {ξ} (f : Beyond (w ^ 6) ξ) := f.of_le (by positivity) (k.pow_le 5 6)
  refine ⟨a, fun ξ P f f' => ?_⟩
  have W : (window D (e ^ 5) P).real univ ≤ 2 * e ^ 5 := by linarith [k.window_mem S (low f'), c.gap 5 10]
  have u := add_le_add (c.any_window m x z (low f) (low f') E n)
    (mul_le_mul_of_nonneg_left (add_le_add (c.remove_average U m x z (low f) E) (ha ξ f)) (by positivity : 0 ≤ 2 * e ^ 5))
  rw [← Finset.expect_add_distrib, Finset.mul_expect, ← Finset.expect_add_distrib] at u
  refine le_trans (Finset.expect_le_expect fun g _ => ?_) (u.trans (by nlinarith [le_self_pow₀ E.one_le_size three_ne_zero, c.gap 0 6]))
  have i := integrable_rk (ℓ := e ^ 5) (P := P) (meas_eval (A.meas_atPlace B h ξ g) E) S.thick
  rw [integral_sub i (integrable_const _), integral_sub (integrable_const _) i, integral_const, integral_const]
  grw [← abs_sub_le, ← W, ← abs_of_nonneg (measureReal_nonneg (μ := window D (e ^ 5) P) (s := univ)), ← abs_mul, abs_sub_comm (_ • _), mul_sub,
    abs_of_nonneg measureReal_nonneg]
  exact abs_sub_le ..

end Scale
end Setup
end GaussianFoundations.Motives.Marks
