import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Binomials.LinearChange
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Binomials.SharedMarks
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.ThreeVariables
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.PolydiscFrame

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter Topology GaussianFoundations Maass Half Matrix MvPolynomial Thin Binomials

variable {σ : Scale} {R S α : Type} [CommRing R]

namespace Binomials

theorem exists_pow_le {B : ℝ} (p : 0 ≤ B) (l : ℕ) : ∃ c : ℝ, ∀ N n : ℕ, n ≤ l * N → B ^ n ≤ Real.exp (c * N) := ⟨l * B, fun N n h =>
  calc _ ≤ Real.exp B ^ n := by gcongr; linarith [Real.add_one_le_exp B]
    _ ≤ Real.exp B ^ (l * N) := pow_le_pow_right₀ (Real.one_le_exp p) h
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf⟩

theorem degree_expo_le₂ {n l N : ℕ} (h : n ≤ l * N) (e : Box n) : (expo e).degree ≤ 3 * l * N := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, mul_assoc]; change (e 0).1 + e 1 + e 2 ≤ _; omega

variable [Datum] {n t : σ → ℕ} {l : ℕ}

theorem null_pow_mul {β : σ → Type} {x : ∀ i, β i → Cl} (h : Adic.Null x) (ρ : Cl) {k : ∀ i, β i → ℕ} (le : ∀ i b, k i b ≤ l * σ.N i) :
    Adic.Null fun i b => ρ ^ k i b * x i b := by
  obtain ⟨c, hc⟩ := exists_pow_le (norm_nonneg ρ) l
  exact h.mono c (.of_forall fun i r _ a b => by grw [norm_mul, norm_pow, hc _ _ (le i b), a])

def Slight (n t : σ → ℕ) (g : σ → Pol (Pol Cl)) : Prop :=
  Adic.Null fun i (p : {e : Fin 3 →₀ ℕ // e.degree < t i} × Box (n i)) => ((g i).coeff p.1).coeff (expo p.2)

theorem Slight.change {g} (h : Slight n (fun i => l * σ.N i) g) (M) : Slight n (fun i => l * σ.N i) fun i => aeval (linear M) (g i) := by
  obtain ⟨B, o, k⟩ := exists_linear_le M
  obtain ⟨c, hc⟩ := exists_pow_le (zero_le_one.trans o) l
  intro b
  filter_upwards [h (b - c)] with i a ⟨⟨e, lt⟩, ε⟩
  refine (k (g i) e (expo ε) _ fun e' q => a (⟨e', q.trans_lt lt⟩, ε)).trans ?_
  rw [show b * σ.N i = c * σ.N i + (b - c) * σ.N i by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (hc _ _ lt.le) (Real.exp_nonneg _)

theorem bounded_plain (𝒢 : Grid R S) (f : R →+* Cl) {d : σ → ℕ} (le : ∀ᶠ i in σ.𝒰, d i ≤ l * σ.N i) (H T s) :
    Adic.Bounded fun i => (𝒢.plain (d i) (H * σ.N i) (T * σ.N i) s).map f := by
  open Fractions in
  have c (j) : Converges ((𝒢.coord s j).map f) := by
    simp only [Grid.coord, Grid.slide, Fin.sum_univ_three, map_add, _root_.map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
    repeat' with_reducible first | apply converges_C | apply converges_X | apply Converges.add | apply Converges.mul
  refine (Fractions.bounded_cube (H := H) (T := T) (f := fun i j (k : Fin (d i)) => (𝒢.coord s j).map f ^ min k.1 (l * σ.N i)) fun j =>
    Fractions.Mild.pow c (fun _ _ => j) _ fun _ _ => min_le_right ..).congr (le.mono fun i h => ?_)
  rw [Grid.plain, Fractions.cube_map]; congr! 3 with j k
  rw [_root_.map_pow, min_eq_left (k.2.le.trans h)]

theorem exists_matrix {𝕜 : Coef} {z : Fin 3 → Cl} {B} (h : HasBoundedDistortion z B) (hz : ∀ j, z j ∈ 𝕜) {v : Fin 3 → Fin 3 → Cl} (hv : ∀ l, moving z v l ∈ polys 𝕜)
    {M : Matrix (Fin 3) (Fin 3) Cl} (hM : ∀ i j, M i j ∈ 𝕜) {ρ} (hρ : ρ ∈ 𝕜) (T m : ℕ) (w : ℝ) (d : σ → ℕ) :
    ∃ U : ∀ i, Matrix (Box (T * σ.N i) × Idx (fun _ => m) w i) (Box (d i) × Box (T * σ.N i)) Cl, (∀ i a b, U i a b ∈ 𝕜) ∧ Adic.Bounded U ∧
      ∀ i, 3 * d i ≤ ⌈w * unitDeg (fun _ => m) i⌉₊ → ∀ {α : Type} (A : α → Addr → ℝ) a x e, ∀ r ∈ jetsOf m (σ.N i) (A a),
        (thick z v T (fun _ => m) w A a i *ᵥ U i *ᵥ x) (e, r) =
          ((shifted (fun j => ∑ l, matL r.1 j l • moving z v l) (aeval (linear M) (whole x ρ))).coeff r.2).coeff (expo e) := by
  obtain ⟨b, o, k⟩ := exists_expansion hv hM hz h m
  choose t p q using fun i => k (d i) ⌈w * unitDeg (fun _ => m) i⌉₊
  refine ⟨fun i => .of fun r u => onBox _ (t i) r u.swap * ρ⁻¹ ^ (expo u.2).degree,
    fun i _ _ => mul_mem (onBox_mem (fun _ _ => (p ..).1) ..) (pow_mem (inv_mem hρ) _), ?_, fun i l α A a x e r hr => ?_⟩
  · obtain ⟨c, hc⟩ := exists_pow_le (zero_le_one.trans o) ⌈w * ℓ ^ (3 * m)⌉₊
    obtain ⟨c', hc'⟩ := exists_pow_le (norm_nonneg ρ⁻¹) (3 * T)
    simp only [Adic.Bounded, of_apply]
    refine ⟨c + c', .of_forall fun i r u => ?_⟩
    rw [norm_mul, norm_pow, add_mul, Real.exp_add]
    refine mul_le_mul (.trans ?_ (hc _ ⌈w * unitDeg (fun _ => m) i⌉₊ ?_)) (hc' _ _ (degree_expo_le₂ le_rfl _)) (by positivity) (by positivity)
    · rw [onBox, of_apply, coeff_monomial_mul']; split
      · simpa using (le_gauss 1 _ _).trans (p i r.2 u.1).2
      · rw [norm_zero]; positivity
    · rw [Nat.ceil_le, unitDeg]; push_cast; grw [← Nat.le_ceil]; linarith
  · have : (of fun r u => onBox _ (t i) r u.swap * ρ⁻¹ ^ (expo u.2).degree : Matrix _ (Box (d i) × Box (T * σ.N i)) _) *ᵥ x = cut _ (t i *ᵥ lift x ρ) := by
      rw [← onBox_mulVec]; ext r
      exact Fintype.sum_equiv (.prodComm ..) _ _ fun u => by simp only [cut, coeff_lift, of_apply, mul_assoc]; rfl
    rw [this, thick_mulVec, ite_eq_left hr, aeval_whole]
    refine congrArg (fun g : Pol (Pol Cl) => ((shifted _ g).coeff r.2).coeff (expo e)) ?_
    simp only [← q i l, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, map_sum, C_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Binomials

variable [Datum] {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] [Finite S] [Finite α]

theorem plain_le_thick (𝒢 : Grid R S) (f : R →+* Cl) {𝕜 : Coef} (mem : ∀ x, f x ∈ 𝕜) (hρ : f 𝒢.ρ ≠ 0) (z : Hs) (hz : ∀ j, z.vec j ∈ 𝕜) (b : Fin 3 → D)
    {M : Matrix (Fin 3) (Fin 3) Cl} (det : M.det ≠ 0) (hM : ∀ i j, M i j ∈ 𝕜) (el : S → D) (mark : S → α)
    (pos : ∀ s, M *ᵥ site z.vec (matL (el s)) = f ∘ 𝒢.pos s) (vel : ∀ s k, M *ᵥ site z.vec (matL (el s * b k)) = f ∘ 𝒢.vel s k)
    {m H T : ℕ} (hT : 0 < T) {A : α → Addr → ℝ}
    (all : ∀ a δ, matL δ ∈ matricesWithRowsInSubgroup m → 0 < A a (addr δ) → A a (addr δ) ≤ H ∧ ∃ s, el s = δ ∧ mark s = a) (Y : α → K.Sub Unit)
    {d : σ → ℕ} {v w : ℝ} (hv : 0 < v) (hd : Tendsto (fun i => (d i / σ.N i : ℝ)) σ.𝒰 (𝓝 v)) (hw : 3 * v < w * ℓ ^ (3 * m)) :
    (v / (w * ℓ ^ (3 * m))) ^ 3 * passing 𝕜 (fun s => Y (mark s)) (fun s (i : σ) => (𝒢.plain (d i) (H * σ.N i) (T * σ.N i) s).map f) ≤
      passing 𝕜 Y (thick z.vec (fun k => site z.vec (matL (b k))) T (fun _ : σ => m) w A) := by
  have ℓ0 : (0 : ℝ) < ℓ := mod_cast ell_pos
  have N0 (i) : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  have w0 : 0 < w := pos_of_mul_pos_left (b := (ℓ : ℝ) ^ (3 * m)) (by linarith) (by positivity)
  obtain ⟨B, hB⟩ := exists_hasBoundedDistortion z.indep
  set dir := fun k => site z.vec (matL (b k))
  have fr : IsFrame 𝕜 B (‖dir‖ + 1)⁻¹ z.vec dir fun i (k : Idx (fun _ : σ => m) w i) => .C (denominatorInv z.vec m (k ·)) := by
    refine ⟨hB, hz, fun _ _ => site_mem hz .., fun k l => ?_, fun i k => C_mem_polys ?_, by simp⟩
    · exact mul_inv_le_one_of_le₀ (by linarith [norm_le_pi_norm dir k, norm_le_pi_norm (dir k) l]) (by positivity)
    · exact prod_mem fun j _ => prod_mem fun t _ => inv_mem (site_mem hz (fun _ => node m (k j) - node m t) 0)
  have bd {α : Type} (A : α → Addr → ℝ) (a) : Adic.Bounded (thick z.vec dir T (fun _ : σ => m) w A a) :=
    (fr.over (by positivity) w0 A (n := fun i => T * σ.N i) (T := T) (.of_forall fun i => ⟨mul_pos hT (σ.N_pos i), by simp⟩)).bounded.imp
      fun _ h => Eventually.mono h fun _ h => h a
  obtain ⟨l, hl⟩ := exists_nat_gt v
  have le : ∀ᶠ i in σ.𝒰, d i ≤ l * σ.N i := (hd.eventually_le_const hl).mono fun i h => mod_cast (div_le_iff₀ (N0 i)).1 h
  have big : ∀ᶠ i in σ.𝒰, 3 * d i ≤ ⌈w * unitDeg (fun _ => m) i⌉₊ := ((hd.const_mul 3).eventually_le_const hw).mono fun i h => by
    rw [← mul_div_assoc, div_le_iff₀ (N0 i)] at h
    exact Nat.cast_le.1 (le_trans (by simp only [unitDeg]; push_cast; linarith) (Nat.le_ceil (w * unitDeg (fun _ => m) i)))
  obtain ⟨U, memU, bU, hU⟩ := exists_matrix hB hz fr.moving_mem hM (mem 𝒢.ρ) T m w d
  have sJ := HasSize.self (ι := fun i : σ => Box (T * σ.N i)) (by simpa using ((Scale.Poly.const T).mul .N).pow 3)
    (.of_forall fun i => ⟨fun _ => ⟨0, mul_pos hT (σ.N_pos i)⟩⟩)
  have sP : HasSize (fun i => Box (d i)) (fun i => unitDeg (fun _ => m) i ^ 3) ((v / ℓ ^ (3 * m)) ^ 3) :=
    ⟨by simpa using (((Scale.Poly.const l).mul .N).mono le).pow 3, ((hd.div_const _).pow 3).congr fun i => by simp [unitDeg, div_div, div_pow]⟩
  have := portion_le_mul_portion_of_shared_mark (algebraMap 𝕜.field Cl) (fun _ => rfl) (adic K 𝕜) (sP.prod sJ)
    ((sJ.prod (hasSize_idx (m := fun _ => m) (.const _) w0.le)).congr (.of_forall fun _ => mul_comm ..))
    (bounded_plain 𝒢 f le H T) (bd A) mark Y U (fun i u v => ⟨⟨_, memU i u v⟩, rfl⟩) bU (fun x n => ?_) fun a x n => ?_
  · have k {a b : ℝ} (h : (v / ℓ ^ (3 * m)) ^ 3 * 1 * a ≤ 1 * w ^ 3 * b) : (v / (w * ℓ ^ (3 * m))) ^ 3 * a ≤ b :=
      le_of_mul_le_mul_left (by convert h using 1 <;> field_simp) (pow_pos w0 3)
    exact k this
  · have s : Slight (fun i => T * σ.N i) (fun i => (3 * l + 1) * σ.N i) fun i => aeval (linear M) (whole (x i) (f 𝒢.ρ)) := by
      refine ((bd (fun _ _ => (3 * l + 1 : ℕ)) ()).null n).comp (fun _ p => (p.2, 0, p.1.1)) |>.congr (big.mono fun i h => funext fun p => ?_)
      rw [hU i h _ _ _ _ _ ⟨by simp, mod_cast p.1.2⟩]; simp [← Pi.zero_def]
    have s := s.change M⁻¹
    simp only [aeval_linear_inv _ _ det] at s
    refine (null_pow_mul s (f 𝒢.ρ) fun i p => degree_expo_le₂ le_rfl p.2).mono 0 (le.mono fun i h r _ k u => ?_)
    have := k (⟨expo u.1, (degree_expo_le₂ h _).trans_lt (by linarith [σ.N_pos i])⟩, u.2)
    rw [coeff_whole, coeff_lift, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hρ)] at this; simpa
  · have key (s) (h : mark s = a) : Slight (fun i => T * σ.N i) (fun i => H * σ.N i) fun i =>
        shifted (fun j => ∑ l, matL (el s) j l • moving z.vec dir l) (aeval (linear M) (whole (x i) (f 𝒢.ρ))) := by
      have e (j) : ∑ k, C (M j k) * ∑ l, matL (el s) k l • moving z.vec dir l = moving (f ∘ 𝒢.pos s) (fun k => f ∘ 𝒢.vel s k) j := by
        simp only [← pos, ← vel, _root_.map_mul, ← site_site]; exact moving_site ..
      simp only [shifted_linear M _ hρ, e]
      refine Slight.change ?_ _
      refine (null_pow_mul (n s h) (f 𝒢.ρ)⁻¹ fun i p => degree_expo_le₂ le_rfl p.2).comp
        (fun i p => (fun j => ⟨p.1.1 j, (Finsupp.le_degree ..).trans_lt p.1.2⟩, p.2)) |>.congr (.of_forall fun i => funext fun p => ?_)
      dsimp only; rw [plain_mulVec _ _ _ hρ, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hρ)]; congr; ext; rfl
    intro c
    filter_upwards [big, eventually_all.2 fun s : {s // mark s = a} => key s s.2 c] with i h k ⟨e, r⟩
    by_cases hr : r ∈ jetsOf m (σ.N i) (A a)
    · obtain ⟨o, s, p, q⟩ := all a r.1 hr.1 (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hr.2) (N0 i).le)
      rw [hU i h _ _ _ _ _ hr, ← p]
      exact k ⟨s, q⟩ (⟨r.2, mod_cast hr.2.trans_le (mul_le_mul_of_nonneg_right o (N0 i).le)⟩, e)
    · obtain ⟨y, e⟩ := exists_cut (U i *ᵥ x i)
      rw [← e, thick_mulVec, ite_eq_right hr, norm_zero]; positivity

end SteinbergRankThree.Coordinates.Many.Thick
