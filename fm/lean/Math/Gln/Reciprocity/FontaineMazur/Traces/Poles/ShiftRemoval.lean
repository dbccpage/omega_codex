import Gln.Reciprocity.FontaineMazur.Traces.Pairing
import Gln.Reciprocity.FontaineMazur.Traces.Digits

noncomputable section

open Finset Real Function CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces.Poles

variable {ι V Seed G α : Type} [DecidableEq ι]

def kept (p : ι) (τ : Seed → Equiv.Perm V) (x : V × (ι → Seed)) : V × ({q // q ≠ p} → Seed) :=
  (τ (x.2 p) x.1, fun q => x.2 q)

theorem isFrame_kept (p : ι) (τ : Seed → Equiv.Perm V) : IsFrame (kept p τ) fun x => x.2 p where
  exists_pair x y := ⟨((τ (y.2 p)).symm (τ (x.2 p) x.1), update x.2 p (y.2 p)),
    Prod.ext (by simp [kept]) (funext fun q => update_of_ne q.2 ..), by simp⟩
  eq x y h seed := by
    obtain ⟨moved, others⟩ := Prod.mk.inj h
    refine Prod.ext (by simpa [seed] using moved) (funext fun q => ?_)
    obtain rfl | ne := eq_or_ne q p
    exacts [seed, congrFun others ⟨q, ne⟩]

variable [AddCommGroup G] {Z : V → G} {z : ι → Seed → G}

variable (Z z) in
def shifted (t : Finset ι) (x : V × (ι → Seed)) : G := Z x.1 + ∑ p ∈ t, z p (x.2 p)

variable (Z z) in
def Absorbs : Prop := ∀ p s, ∃ τ : Equiv.Perm V, ∀ v, Z (τ v) = Z v + z p s

omit [DecidableEq ι] in
theorem Absorbs.isIndependent (h : Absorbs Z z) (hZ : IsUniform Z) (t : Finset ι)
    {W : (ι → Seed) → α} (hW : IsUniform W) : IsIndependent (shifted Z z t) fun x => W x.2 := by
  choose T hT using fun s : ι → Seed => sum_induction (s := t) (fun p => z p (s p))
    (fun g => ∃ τ : Equiv.Perm V, ∀ v, Z (τ v) = Z v + g)
    (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b * a, fun v => by simp [ha, hb, add_assoc]⟩) ⟨1, by simp⟩
    fun p _ => h p (s p)
  refine ((hZ.isIndependent hW).comp_equiv (.prodCongrLeft T)).congr (fun x y => ?_) fun _ _ => .rfl
  simp only [shifted, ← hT]
  rfl

variable [Finite ι] [Finite V] [Nonempty V] [Finite Seed] [Nonempty Seed] (M : Model)

theorem norm_noise_kept_sq (p : ι) (τ : Seed → Equiv.Perm V) :
    ‖M.noise (kept p τ)‖ ^ 2 = log (Nat.card Seed) := by
  rw [(M.isOpposite_info_infoSubWhole_for_noise (isFrame_kept p τ).symm).norm_eq, M.norm_info_sq (isFrame_kept p τ).right]
  exact logRange_of_surjective fun s => ⟨(Classical.arbitrary V, fun _ => s), rfl⟩

theorem pair_noise_add_le (absorbs : Absorbs Z z) (hZ : IsUniform Z) {t : Finset ι} {p : ι} (hp : p ∈ t)
    {τ : Seed → Equiv.Perm V} (hτ : ∀ s v, Z (τ s v) = Z v + z p s) {q : ℕ} (v : M.Place q) (δ : ℝ)
    (h : M.Point V) :
    (M.atDepth v δ).pair (M.sum h 0) (M.noise (kept p τ)) + ⟪M.sum h 0, M.info (shifted Z z (t.erase p))⟫ ≤
      (M.atDepth v δ).pair (M.sum h 0) (M.info (shifted Z z t)) := by
  have independent (t) := absorbs.isIndependent hZ t (Discrete.isBalanced_eval p).isUniform
  have known : (shifted Z z t).FactorsThrough (kept p τ) := fun x y e => by
    obtain ⟨moved, others⟩ := Prod.mk.inj e
    simp only [shifted, ← add_sum_erase _ _ hp, ← add_assoc, ← hτ, moved]
    exact congrArg _ (sum_congr rfl fun q hq => congrArg _ (congrFun others ⟨q, ne_of_mem_erase hq⟩))
  rw [← M.noise_info_pair_coneAdd_infoSubWhole (isFrame_kept p τ) (independent t).left known, coneAdd_comm]
  refine le_trans (add_le_add le_rfl ?_) (M.le_pair_coneAdd v δ (M.noise_heightLE_infoSubWhole _) (M.height_info _) _)
  rw [M.info_eq_coneAdd (U := fun x => (shifted Z z t x, x.2 p)) (independent (t.erase p)) fun x y => ?_]
  · refine le_trans ?_ (inner_add_inner_le ..)
    simp [M.info_comp_snd fun s : ι → Seed => s p, M.inner_sum]
  · refine Prod.ext_iff.trans (and_congr_left fun (e : x.2 p = y.2 p) => ?_)
    simp only [shifted, ← sum_erase_add _ _ hp, ← add_assoc, e, add_left_inj]

theorem inner_le_inner_shifted {P : Finset ℕ} {z : P → Seed → G} (hZ : IsUniform Z) {h : M.Point V}
    {c δ L e : ℝ} (height : M.HeightLE h c) (hδ : 0 < δ) (hL : 0 < L)
    (large : ∀ p ∈ P, p.Prime ∧ L ≤ log p) (τ : ∀ p : P, M.Place p → Seed → Equiv.Perm V)
    (hτ : ∀ p v s x, Z (τ p v s x) = Z x + z p s)
    (unseen : ∀ p : P, -e ≤ 𝔼 v, (M.atDepth v δ).pair (M.sum h 0) (M.noise (kept p (τ p v)))) :
    ⟪h, M.info Z⟫ ≤ ⟪M.sum h 0, M.info (shifted Z z univ)⟫ + #P * e + c / (δ * L) * (1 + log #P) := by
  have absorbs : Absorbs Z z := fun p s => ⟨_, hτ p (Classical.arbitrary _) s⟩
  have hc := M.height_nonneg height
  let f (t : Finset P) : ℝ := ⟪M.sum h 0, M.info (shifted Z z t)⟫
  have step (t : Finset P) (ne : t.Nonempty) : ∃ p ∈ t, f (t.erase p) - f t - e ≤ c / (δ * L) / #t := by
    have law := M.liouville (s := t.map (.subtype _)) (forall_mem_map.2 fun p _ => (large p p.2).1) hδ
      (M.height_sum height M.height_zero) (M.height_info (shifted Z z t))
    simp only [mul_zero, sqrt_zero, add_zero, sum_map] at law
    refine exists_le_of_expect_le ne ?_
    rw [expect_eq_sum_div_card]
    gcongr ?_ / _
    rw [le_div_iff₀' (by positivity), mul_assoc, mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) hδ.le) law
    refine mul_le_mul_of_nonneg (large p p.2).2 ?_ hL.le
      (sub_nonneg.2 (le_expect univ_nonempty fun v _ => Points.Pairing.inner_le_pair ..))
    have mean := expect_le_expect (s := univ) fun v _ => pair_noise_add_le M absorbs hZ hp (hτ p v) v δ h
    rw [expect_add_distrib, Fintype.expect_const] at mean
    refine le_trans ?_ (sub_le_sub_right mean _)
    linarith [unseen p]
  have all (k : ℕ) : ∀ t, #t = k → f ∅ ≤ f t + k * e + c / (δ * L) * harmonic k := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro t ht
      obtain ⟨p, hp, le⟩ := step t (card_pos.1 (by omega))
      have := ih (t.erase p) (by simp [hp, ht])
      rw [ht, div_eq_mul_inv _ (_ : ℕ).cast] at le
      push_cast [harmonic_succ] at le ⊢
      linarith
  have empty : f ∅ = ⟪h, M.info Z⟫ := by
    have : shifted Z z ∅ = fun x => Z x.1 := funext fun _ => add_zero _
    simp [f, this, M.info_comp_fst, M.inner_sum]
  grw [← empty, all #P univ (by simp), harmonic_le_one_add_log]

variable {ℓ n : ℕ} (S : Digits ℓ n) {K : Set (ZMod (ℓ ^ n))} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V]

omit [Nonempty V] in
theorem exists_shift (zero : 0 ∈ K) (f : V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)) {one : V} (hone : f one = 1)
    (y : V) : ∃ τ : Equiv.Perm V, (∀ v, S.top (f (τ v)) = S.top (f v) + S.top (f y)) ∧
      ∀ v, ∃ x : S.carries K, τ v = v + (-x.1) • one + y := by
  let x (u) := S.top (u + f y) - S.top u - S.top (f y)
  have mem (u) : x u ∈ S.carries K := by simpa using S.top_add_add_sub_mem u (f y) zero
  have periodic (u) {t} (ht : t ∈ S.primePowerIdeal₂) : x (u + t) = x u := by
    simp only [x, add_right_comm u t, S.top_add_of_mem_highDigitSet _ ht]
    ring
  have read (v) : f (v + (-x (f v)) • one) = f v + -x (f v) := by simp [hone]
  have left : LeftInverse (fun v => v + x (f v) • one) fun v => v + (-x (f v)) • one := fun v => by
    dsimp only
    rw [read, periodic _ (neg_mem (mem _).1), neg_smul, neg_add_cancel_right]
  refine ⟨(Equiv.ofBijective _ left.injective.bijective_of_finite).trans (.addRight y), fun v => ?_,
    fun v => ⟨⟨_, mem (f v)⟩, rfl⟩⟩
  change S.top (f (v + (-x (f v)) • one + y)) = _
  rw [map_add, read, add_right_comm, S.top_add_of_mem_highDigitSet _ (neg_mem (mem _).1)]
  simp only [x]
  ring

theorem le_inner_noise_kept [NeZero ℓ] {J : Type} [Finite J] (f : J → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (uniform : IsUniform fun v j => S.top (f j v)) {one : V} {y : Seed → V} (hy : ∀ j s, f j (y s) ∈ K)
    {τ : Seed → Equiv.Perm V} (hτ : ∀ s v, ∃ x : S.carries K, τ s v = v + (-x.1) • one + y s) (p : ι) :
    -(2 * (Nat.card J + 1) * S.carry K) ≤
      ⟪M.noise (kept p τ), M.sum (M.info fun v j => S.top (f j v)) 0⟫ := by
  choose x hx using hτ
  let D (a : V × (ι → Seed)) (j) := S.top (f j a.1)
  let T : Equiv.Perm (V × (ι → Seed)) := .prodCongrLeft fun s => τ (s p)
  have hD : IsUniform D := uniform.comp_fst
  have differ (a) : ∃ c : S.carries K × (J → S.carries K),
      D (T a) = D a + fun j => S.top (f j ((-c.1.1) • one)) + c.2 j := by
    refine ⟨(x (a.2 p) a.1, fun j => ⟨_, S.top_add_add_sub_mem (f j a.1)
      (f j ((-(x (a.2 p) a.1).1) • one)) (hy j (a.2 p))⟩), funext fun j => ?_⟩
    change S.top (f j (τ (a.2 p) a.1)) = _
    simp only [hx, map_add, Pi.add_apply, D]
    ring
  choose c hc using differ
  have near := M.dist_info_sq_le hD (hD.comp_equiv T) c fun a b e => by rw [hc, hc, e, add_left_inj]
  have count := logRange_le_log_ncard (Z := c) Set.finite_univ fun _ => trivial
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, ← pow_succ', Nat.cast_pow, log_pow,
    Nat.card_coe_set_eq, Nat.cast_succ, ← Digits.carry] at count
  rw [EuclideanCone.inner_comm, ← M.info_comp_fst]
  refine le_trans (by linarith) (M.noise_neg_dist_sq_le_inner_infoSubWhole hD (hD.comp_equiv T) (isFrame_kept p τ).left
    (fun a b e => congrArg (fun v j => S.top (f j v)) (Prod.mk.inj e).1) (logRange_comp T.surjective).ge)

end FontaineMazurTheory.Traces.Poles
