import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.ExactQuasiIsogeny
import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.QuasiIsogenyRows

noncomputable section
namespace RamanujanBound.Tube.Hasse
open Matrix Setup RamanujanBound.Witt Filter
variable {𝔖 : Setup} {S : Type} [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Display S) {X : Mat 𝔖.m (𝔖.W₀ S)} {n c : ℕ} {z : 𝔖.W₀ S}

def Stable (X : Mat 𝔖.m (𝔖.W₀ S)) : Prop := ∀ i l, iteratedFirstCoordinate x l (X i) = 0

def nextMatrix (X : Mat 𝔖.m (𝔖.W₀ S)) : Mat 𝔖.m (𝔖.W₀ S) := .of fun i => next x (X i)

theorem stable_ϖ (X : Mat 𝔖.m (𝔖.W₀ S)) : Stable x (ϖ (𝔖.ι₀ S) • X) := fun _ _ => later_varpi_smul_eq_zero x

variable {x}

theorem Stable.next (h : Stable x X) (z : ∀ b, most x b = 0) : Stable x (nextMatrix x X) := fun i l => (iteratedFirstCoordinate_next x (h i 0)).trans (by simp [h i, z])

theorem Stable.slope (h : Stable x X) : nextMatrix x X * Setup.slope x.U.1 x.V.1 = ϖ (𝔖.ι₀ S) • X.map σ := funext fun i => next_slope x (h i 0)

theorem Stable.val (h : Stable x X) {s} {A : Mat 𝔖.m 𝔖.L} (e : A * X.map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s) :
    A.map 𝔖.σL * (nextMatrix x X).map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s := by
  have u : IsUnit ((Setup.slope x.U.1 x.V.1).map (𝔖.val s)) := by
    simpa [isUnit_iff_isUnit_det, AlgHom.map_det, ϖL_ne_zero] using ((det_slope x.U x.V).map (𝔖.val s)).isUnit
  apply u.mul_right_cancel
  rw [mul_assoc, ← Matrix.map_mul, h.slope, val_ϖ_σ, mul_smul_comm, ← Matrix.map_mul, e, smul_mul_assoc, ← x.eq, σL_smul, smul_comm]; simp

theorem val_iterate (s) (j : ℕ) : 𝔖.val s (σ^[j] z) = 𝔖.σL^[j] (𝔖.val s z) := Function.Semiconj.iterate_right (val_σ s) j z

theorem val_smul (s) : (z • X).map (𝔖.val s) = 𝔖.val s z • X.map (𝔖.val s) := Matrix.map_smul' _ _ _ (map_mul _)

variable [Algebra.FiniteType 𝔖.k S]

theorem eventually_dvd (h : ∀ s, ∃ w : 𝔖.F.W 𝔖.k, 𝔖.val s z = 𝔖.ϖL ^ c * algebraMap _ _ w) : ∀ᶠ j in atTop, ϖ _ ^ c ∣ σ^[j] z := by
  obtain ⟨e, k⟩ := 𝔖.exists_exponent S
  filter_upwards [eventually_ge_atTop (e + c)] with j l
  obtain ⟨d, l⟩ := Nat.exists_eq_add_of_le (l.trans (Nat.le_mul_of_pos_left _ 𝔖.F.f_pos))
  have eq (i : ℕ) : (σ^[j] z).coeff i = ((z.coeff i ^ 𝔖.F.p ^ e) ^ 𝔖.F.p ^ d) ^ 𝔖.F.p ^ c := by
    refine (Function.Semiconj.iterate_right (f := (Witt.coeff · i)) (gb := (· ^ 𝔖.F.q)) (coeff_σ · i) j z).trans ?_
    rw [pow_iterate, 𝔖.F.q_eq, ← pow_mul 𝔖.F.p, l]; ring
  refine dvd_of_roots (fun i => ⟨_, (eq i).symm⟩) (mem_tail.2 fun i l => ?_)
  rw [eq, k _ (nil_of_points (k := 𝔖.k) fun s => mem_tail.1 (mem_tail_of_dvd (x := 𝔖.point s z) ?_) i l)]
  · simp
  · exact (h s).imp fun w e => IsFractionRing.injective _ 𝔖.L (by simpa [← val_apply, ← ϖL_eq])

theorem exists_fixed (z : ∀ b, most x b = 0) (h : Stable x X) (e : ∀ s, X.map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s) :
    ∃ G : Mat 𝔖.m (𝔖.W₀ S), ϖ (𝔖.ι₀ S) • G.map σ = G * Setup.slope x.U.1 x.V.1 ∧ ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s := by
  have keep {X s} (h : Stable x X) : X.map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s → (nextMatrix x X).map (𝔖.val s) = 𝔖.ϖL ^ c • x.g s := by
    simpa using h.val (A := 1) (s := s) (c := c)
  obtain ⟨j, k⟩ : ∃ j, ∀ a b i, frob (𝔖.ι₀ S) j ((nextMatrix x X a b).coeff i) = frob (𝔖.ι₀ S) j ((X a b).coeff i) := by
    refine (𝔖.exists_exponent S).imp fun j k a b i => (RingHom.sub_mem_ker_iff _).1 (k _ (nil_of_points (k := 𝔖.k) fun s => ?_))
    have : 𝔖.point s (nextMatrix x X a b) = 𝔖.point s (X a b) := IsFractionRing.injective _ 𝔖.L congr($((keep h (e s)).trans (e s).symm) a b)
    simpa [sub_eq_zero] using congr(($this).coeff i)
  induction j generalizing X with
  | zero => exact ⟨X, by rw [← h.slope]; congr 1; ext; simpa using k .., e⟩
  | succ j ih =>
    refine ih (h.next z) (fun s => keep h (e s)) fun a b i => ?_
    let f : 𝔖.W₀ S →ₐ[𝔖.F.O] Witt ((frob (𝔖.ι₀ S) j).comp (𝔖.ι₀ S)) := Witt.map (frob (𝔖.ι₀ S) j) fun _ => rfl
    suffices f (next x (nextMatrix x X a) b) = f (next x (X a) b) from congr(($this).coeff i)
    simp only [next, vecMul, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => congrArg (· * _) ?_
    simp only [frob_apply] at k
    ext i; simp only [divided, ← φ_φ, f, coeff_map, frob_apply]; split_ifs <;> simp only [Step.coeff_φ, Step.coeff_δ]
    · convert congr($(k a 0 (i + 1)) ^ 𝔖.F.p ^ (𝔖.F.f - 2)) using 1 <;> ring
    · convert congr($(k a l i) ^ 𝔖.F.p ^ (𝔖.F.f - 2 + 1)) using 1 <;> ring

theorem exists_pole (z : ∀ b, most x b = 0) (p : x.PoleLE n) : ∃ G : Mat 𝔖.m (𝔖.W₀ S), ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ (n + 1) • x.g s := by
  obtain ⟨c, G, e⟩ := x.regular
  replace e (s a b) : 𝔖.val s (G a b) = 𝔖.ϖL ^ c * x.g s a b := congr($(e s) a b)
  obtain ⟨j, d⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => eventually_dvd (c := c) (z := ϖ _ ^ n * G a b) fun s =>
    (p s a b).imp fun w k => by simp [k, e, mul_left_comm]).exists
  choose H d using d
  obtain ⟨X, -, k⟩ : ∃ X, Stable x X ∧ ∀ s, (x.g s).map 𝔖.σL^[j] * X.map (𝔖.val s) = 𝔖.ϖL ^ 1 • x.g s := by
    clear d
    induction j with
    | zero => exact ⟨_, stable_ϖ x 1, by simp [val_smul]⟩
    | succ j ih => obtain ⟨X, h, k⟩ := ih; exact ⟨_, h.next z, fun s => by rw [Function.iterate_succ']; exact h.val (k s)⟩
  refine ⟨.of H * X, fun s => ?_⟩
  rw [Matrix.map_mul, pow_add, mul_smul, ← k, ← smul_mul_assoc]; congr 1; ext1 a b
  simpa [val_iterate, e, Function.iterate_fixed σL_ϖL, mul_left_comm (𝔖.ϖL ^ n), ϖL_ne_zero] using congr(𝔖.val s $((d a b).symm))

theorem exists_exact (z : ∀ b, most x b = 0) (p : x.PoleLE n) : ∃ y : Exact 𝔖 S (n + 3), y.display = x := by
  obtain ⟨X, e⟩ := exists_pole z p
  obtain ⟨G, eq, e⟩ := exists_fixed (c := n + 2) z (stable_ϖ x X) (by simp [val_smul, e, smul_smul, ← pow_succ'])
  replace e (s) : (ϖ (𝔖.ι₀ S) • G).map (𝔖.val s) = 𝔖.ϖL ^ (n + 3) • x.g s := by simp [val_smul, e, smul_smul, ← pow_succ']
  refine ⟨⟨x.U, x.V, ϖ (𝔖.ι₀ S) • G, by rw [Matrix.map_smul' _ _ _ (map_mul _), map_ϖ, eq, smul_mul_assoc], ?_⟩,
    Display.ext rfl rfl (by simp [Exact.display, e, ϖL_ne_zero])⟩
  have a : Associated (ϖ (𝔖.ι₀ S) • G).det (σ (ϖ (𝔖.ι₀ S) • G).det) := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), map_ϖ, eq, det_smul, det_mul, mul_comm, Fintype.card_fin]
    exact (det_slope ..).mul_left _
  choose u unit d using x.det_g
  replace e (s) : 𝔖.val s (ϖ (𝔖.ι₀ S) • G).det = 𝔖.ϖL ^ ((n + 3) * (𝔖.m + 1)) * algebraMap _ _ (u s) := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, e, det_smul, d, pow_mul, Fintype.card_fin]
  generalize (ϖ (𝔖.ι₀ S) • G).det = D at *
  have all (j : ℕ) : Associated D (σ^[j] D) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact a.trans (ih.map σ)
  obtain ⟨j, v, k⟩ := (eventually_dvd fun s => ⟨_, e s⟩).exists
  refine .trans (k ▸ associated_mul_unit_right _ v (Witt.isUnit_iff.2 (isUnit_of_points (k := 𝔖.k) fun s => ?_))) (all j).symm
  have : σ^[j] (u s) = 𝔖.point s v := IsFractionRing.injective _ 𝔖.L <| by
    rw [Function.Semiconj.iterate_right (fun w => (σL_algebraMap w).symm) j, ← val_apply]
    simpa [val_iterate, e, Function.iterate_fixed σL_ϖL, ϖL_ne_zero] using congr(𝔖.val s $k)
  rw [← res_point, ← this, ← AlgHom.coe_pow]; exact (((unit s).map _).map res).ne_zero

end RamanujanBound.Tube.Hasse
