import Gln.GaussianModel.Varieties.Relation.OmegaAction
import Gln.GaussianModel.Varieties.Transfer.Symmetry

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Omega
open TensorProduct MvPolynomial Filter Topology Blocks Marked
variable {S : Blocks} {n : ℕ} {m m' : S.Mark} {f : S.Ring}

variable (S) in
abbrev block (i : S.ι) : MvPolynomial (S.factor i).Var Qbar →+* S.Ring := (S.reduce.comp (rename (⟨i, ·⟩))).toRingHom

variable (n m) in
def raw : Ideal S.Ring := ⨆ i, ((m i).product (S.units n i)).map (block S i)

def away {A : Type} [CommRing A] (x : A) (I : Ideal A) : Ideal A := (I.map (algebraMap _ (Localization.Away x))).comap (algebraMap ..)

theorem mem_away {A : Type} [CommRing A] {x f : A} {I} : f ∈ away x I ↔ ∃ k : ℕ, x ^ k * f ∈ I := by
  simp [away, IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers x), Submonoid.mem_powers_iff]

theorem mem_mark (pos : 0 < n) : f ∈ (m.ideal (S.units n)).map S.reduce ↔ ∀ j, f ∈ away (axis S n j) (raw n m) := by
  refine ⟨fun h j => (?_ : _ ≤ away (axis S n j) (raw n m)) h, fun h => ?_⟩
  · refine Ideal.map_le_iff_le_comap.2 (iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun f h => ?_)
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_away]
    obtain ⟨k, h⟩ := h (S.axis j i)
    obtain ⟨p, x, q, y, e⟩ := Submodule.mem_sup.1 h
    have z : block S i q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (ideal_eq_iSup.ge (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ y)))
    refine ⟨k, Ideal.mem_of_dvd _ (a := block S i p) ?_ (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ x))⟩
    rw [eq_sub_of_add_eq e, map_sub, z, sub_zero, map_mul, map_pow]
    exact mul_dvd_mul_right (pow_dvd_pow_of_dvd (map_dvd S.reduce ((rename_X ..).dvd.trans ((dvd_pow_self _ (S.units_pos pos i).ne').trans
      (Finset.dvd_prod_of_mem (fun k => (X ⟨k, S.axis j k⟩ : S.Poly Qbar) ^ S.units n k) (Finset.mem_univ i))))) _) _
  · obtain ⟨k, h⟩ := (eventually_all.2 fun j => let ⟨k, h⟩ := mem_away.1 (h j)
      (eventually_ge_atTop k).mono fun _ l => Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ l) _) h).exists
    have : raw n m ≤ (m.ideal (S.units n)).map S.reduce := iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun f h =>
      Ideal.mem_map_of_mem S.reduce (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_sup_left h)⟩))
    exact Mark.mem_of_axes (v := (S.units n · * k)) fun j => this (by simpa [axis, axes, pow_mul, Finset.prod_pow, mul_comm f] using h j)

theorem sup_pow_le {A : Type} [CommRing A] {I N : Ideal A} {t} (z : N ^ (t + 1) = ⊥) {a b} (l : b = 0 ∨ b + t ≤ a) : (N ⊔ I) ^ a ≤ I ^ b := by
  obtain rfl | l := l; · simp
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  refine Finset.sup_le fun k _ => Ideal.mul_le_inf.trans (inf_le_left.trans (Ideal.mul_le_inf.trans ?_))
  obtain h | h := le_or_gt k t; exacts [inf_le_right.trans (Ideal.pow_le_pow_right (by omega)), inf_le_left.trans ((Ideal.pow_le_pow_right h).trans (z.trans_le bot_le))]

def adjust (φ : S.ι → ℝ → ℝ) (m : S.Mark) : S.Mark := fun i => (m i).map fun p => (p.1, φ i p.2)

theorem op_mem (pos : 0 < n) {D : Jets.FirstVariableOperator (S.var Qbar)} {t : S.ι → ℕ} (kills : ∀ i, D.Kills (Jets.affine (S.embedded Qbar) i ^ (t i + 1))) {φ : S.ι → ℝ → ℝ}
    (le : ∀ i, ∀ p ∈ m i, ⌈φ i p.2 * (S.units n i : ℕ)⌉₊ = 0 ∨ ⌈φ i p.2 * (S.units n i : ℕ)⌉₊ + t i ≤ ⌈p.2 * (S.units n i : ℕ)⌉₊) (h : f ∈ (m.ideal (S.units n)).map S.reduce) :
    D.hom (f ⊗ₜ[Qbar] (1 : S.Ring)) ∈ ((adjust φ m).ideal (S.units n)).map S.reduce := by
  let N (i) : Ideal (S.Ring ⊗[Qbar] S.Ring) := Jets.affine (S.embedded Qbar) i
  let π := Ideal.Quotient.mk (⨆ i, N i ^ (t i + 1))
  let x : S.Ring →+* _ := π.comp Algebra.TensorProduct.includeLeftRingHom
  let y : S.Ring →+* _ := π.comp Algebra.TensorProduct.includeRight.toRingHom
  have nil (i) : (N i).map π ^ (t i + 1) = ⊥ := (Ideal.map_pow ..).symm.trans (Ideal.map_mk_eq_bot_of_le (le_iSup_of_le i le_rfl))
  have near (i g) : x (block S i g) - y (block S i g) ∈ (N i).map π := Ideal.mem_map_of_mem π (x := block S i g ⊗ₜ 1 - 1 ⊗ₜ block S i g) <| Ideal.Quotient.eq.1 <|
    AlgHom.congr_fun (φ₁ := ((Ideal.Quotient.mkₐ Qbar (N i)).comp Algebra.TensorProduct.includeLeft).comp (S.reduce.comp (rename (⟨i, ·⟩))))
      (φ₂ := ((Ideal.Quotient.mkₐ Qbar (N i)).comp Algebra.TensorProduct.includeRight).comp (S.reduce.comp (rename (⟨i, ·⟩))))
      (algHom_ext fun j => by simp only [AlgHom.comp_apply, rename_X]; exact Ideal.Quotient.eq.2 (Jets.diff_mem (S.embedded Qbar) i j)) g
  have step (i) (I : Ideal _) : (I.map (block S i)).map x ≤ (N i).map π ⊔ (I.map (block S i)).map y := Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun g m => by
    rw [Ideal.mem_comap, Ideal.mem_comap]; exact Submodule.mem_sup.2 ⟨_, near i g, _, Ideal.mem_map_of_mem y (Ideal.mem_map_of_mem _ m), sub_add_cancel ..⟩
  have box : (raw n m).map x ≤ (raw n (adjust φ m)).map y := by
    simp only [raw, Ideal.map_iSup, adjust, Factor.Mark.product]
    refine iSup_mono fun i => ?_
    specialize le i; generalize m i = l at le
    induction l with
    | nil => simp [Ideal.map_top]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, Ideal.map_mul, Ideal.map_pow]
      exact Ideal.mul_mono ((Ideal.pow_right_mono (step i _) _).trans (sup_pow_le (nil i) (le p (by simp))))
        (ih fun p m => le p (by simp [m]))
  refine (mem_mark pos).2 fun j => mem_away.2 ?_
  obtain ⟨k, h⟩ := mem_away.1 ((mem_mark pos).1 h j)
  let K : Ideal _ := Submodule.comap (.mulRight _ (x f)) ((raw n (adjust φ m)).map y)
  obtain ⟨l, h⟩ : y (axis S n j) ∈ K.radical := by
    have e (i p) : Ideal.Quotient.mk K.radical (x (S.reduce (X ⟨i, p⟩))) = Ideal.Quotient.mk K.radical (y (S.reduce (X ⟨i, p⟩))) :=
      Ideal.Quotient.eq.2 ⟨t i + 1, (nil i).trans_le bot_le (Ideal.pow_mem_pow (by simpa using near i (X p)) _)⟩
    have : x (axis S n j) ∈ K.radical := ⟨k, by simpa [K] using box (Ideal.mem_map_of_mem x h)⟩
    simpa only [← Ideal.Quotient.eq_zero_iff_mem, axis, axes, map_prod, map_pow, e] using this
  replace h : π (1 ⊗ₜ (axis S n j ^ l) * f ⊗ₜ 1) ∈ ((raw n (adjust φ m)).map Algebra.TensorProduct.includeRight.toRingHom).map π := by
    rw [Ideal.map_map]; rwa [← map_pow] at h
  obtain ⟨p, a, q, b, e⟩ := Submodule.mem_sup.1 (Ideal.mem_quotient_iff_mem_sup.1 h)
  have key : ∀ r : S.Ring ⊗[Qbar] S.Ring, D.hom (p * r) ∈ raw n (adjust φ m) := by
    clear e
    induction a using Submodule.span_induction with
    | mem _ h => obtain ⟨g, h, rfl⟩ := h; exact fun r => Ideal.mem_of_dvd _ ⟨_, D.map_mul g r⟩ h
    | zero => exact fun _ => by rw [zero_mul]; exact Ideal.mem_of_dvd _ D.hom.map_zero.symm.dvd (zero_mem _)
    | add _ _ _ _ a b => exact fun r => by rw [add_mul]; exact Ideal.mem_of_dvd _ (D.hom.map_add ..).symm.dvd (add_mem (a r) (b r))
    | smul c _ _ a => exact fun r => by rw [smul_eq_mul, mul_comm c, mul_assoc]; exact a _
  refine ⟨l, Ideal.mem_of_dvd _ (Eq.dvd (.trans ?_ (D.map_mul ..))) (key 1)⟩
  rw [mul_one]; exact .trans ((D.hom.map_add p q).trans (add_eq_left.2 (Jets.FirstVariableOperator.Kills.iSup kills q b))).symm (congrArg D.hom e)

variable (S) in
def lowered (η : ℝ) (i : S.ι) (c : ℝ) : ℝ := if S.moving i ∧ 0 < c then max (c - η) (c / 2) else c

theorem near_lower {η} (pos : 0 < η) : m.Near η (adjust (lowered S η) m) := fun i =>
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => ⟨rfl, by unfold lowered; grind⟩)

theorem eventually_lower {η} (pos : 0 < η) (m : S.Mark) : ∀ᶠ δ in 𝓝 0, ∀ n (np : 0 < n) (d : δ ∈ Set.Ioc 0 1) (D : Jets.FirstVariableOperator (S.var Qbar)),
    (∀ i, D.Kills (Jets.affine (S.embedded Qbar) i ^ (size S np d).t i)) → ∀ f ∈ (m.ideal (S.units n)).map S.reduce,
      D.hom (f ⊗ₜ[Qbar] (1 : S.Ring)) ∈ ((adjust (lowered S η) m).ideal (S.units n)).map S.reduce := by
  filter_upwards [eventually_all.2 fun i => (eventually_all_finite (m i).finite_toSet).2 fun p _ => eventually_imp_distrib_left.2 fun h : S.moving i ∧ 0 < p.2 =>
    eventually_le_nhds (a := 0) (b := p.2 - lowered S η i p.2) (by unfold lowered; grind)] with δ small n np d D kills f
  refine op_mem np (t := ((size S np d).t · - 1)) (fun i => (Nat.sub_add_cancel ((size S np d).t_pos i)).symm ▸ kills i) fun i p k => ?_
  have x := (size S np d).le i; have y := (size S np d).t_pos i
  by_cases a : S.moving i
  · obtain b | b := le_or_gt p.2 0
    · simp [lowered, b.not_gt, mul_nonpos_of_nonpos_of_nonneg b, -cast_units]
    suffices (⌈lowered S η i p.2 * (S.units n i : ℕ)⌉₊ + (size S np d).t i : ℝ) < ⌈p.2 * (S.units n i : ℕ)⌉₊ + 2 by norm_cast at this; omega
    have u := (S.units n i).cast_nonneg (α := ℝ)
    dsimp only [size]
    nlinarith [Nat.ceil_lt_add_one (mul_nonneg d.1.le u), Nat.ceil_lt_add_one (mul_nonneg (a := lowered S η i p.2) (by unfold lowered; grind) u), Nat.le_ceil (p.2 * (S.units n i : ℕ)),
      small i p k ⟨a, b⟩]
  · rw [show (size S np d).u i = 1 from ite_eq_right a] at x; rw [lowered, ite_eq_right (by tauto)]; right; simp only [Nat.sub_eq_zero_of_le x, add_zero, le_rfl]

def mulAxisPower (c : S.ι → ℝ) (m : S.Mark) : S.Mark := fun i => ({X (S.axis 0 i)}, c i) :: m i

theorem product_cons {P : Factor} {g : MvPolynomial P.Var Qbar} {k} (h : g.IsHomogeneous k) (c l u) :
    Factor.Mark.product (({g}, c) :: l) u = .span {g ^ ⌈c * u⌉₊} * Factor.Mark.product l u := by
  rw [Factor.Mark.product, List.map_cons, List.prod_cons, Set.sep_eq_self_iff_mem_true.2 (by rintro _ rfl; exact ⟨_, h⟩), Ideal.span_singleton_pow]; rfl

variable (S n) in
abbrev power (c : ℝ) (i : S.ι) : Ideal S.Ring := .span {block S i (X (S.axis 0 i)) ^ ⌈c * (S.units n i : ℕ)⌉₊}

theorem raw_cornered_eq_iSup (c) : raw n (mulAxisPower c m) = ⨆ i, power S n (c i) i * ((m i).product (S.units n i)).map (block S i) := by
  simp only [raw, mulAxisPower, product_cons (isHomogeneous_X ..), Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow]

theorem raw_update_eq_map_product (pos : 0 < n) (i l) : raw n (Function.update Mark.zero i l) = (Factor.Mark.product l (S.units n i)).map (block S i) :=
  le_antisymm (iSup_le fun k => by obtain rfl | e := eq_or_ne k i; exacts [by simp, by simp [e, Mark.zero, Factor.Mark.product, Ideal.bot_pow (S.units_pos pos k).ne', -cast_units]])
    (le_iSup_of_le i (by simp))

theorem raw_corner_eq_power (pos : 0 < n) (c i) : raw n (corner S c i) = power S n c i := by
  rw [corner, raw_update_eq_map_product pos, product_cons (isHomogeneous_X ..)]; simp [Factor.Mark.product, Ideal.map_span, power, -cast_units]

variable {c : S.ι → ℝ} (pos : 0 < n)
include pos

theorem mul_mem_mulAxisPower {q} (h : ∀ i, q ∈ ((corner S (c i) i).ideal (S.units n)).map S.reduce) (k : f ∈ (m.ideal (S.units n)).map S.reduce) :
    q * f ∈ ((mulAxisPower c m).ideal (S.units n)).map S.reduce := (mem_mark pos).2 fun j => by
  choose e h using fun i => mem_away.1 ((mem_mark pos).1 (h i) j)
  obtain ⟨l, k⟩ := mem_away.1 ((mem_mark pos).1 k j)
  obtain ⟨E, le⟩ := Finite.exists_le e
  refine mem_away.2 ⟨E + l, ?_⟩
  rw [pow_add, mul_mul_mul_comm, raw_cornered_eq_iSup]
  refine (Submodule.mul_iSup ..).trans_le (iSup_mono fun i => Ideal.mul_mono_left ?_) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) k)
  exact (Ideal.span_singleton_le_iff_mem _).2 (raw_corner_eq_power pos (c i) i ▸ Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (le i)) _) (h i))

theorem mark_mono (l : raw n m ≤ raw n m') : (m.ideal (S.units n)).map S.reduce ≤ (m'.ideal (S.units n)).map S.reduce := fun _ h =>
  (mem_mark pos).2 fun j => Ideal.map_mono l ((mem_mark pos).1 h j)

theorem shift_le (E) : ((m.shift E).ideal (S.units n)).map S.reduce ≤ (m.ideal (S.units n)).map S.reduce :=
  mark_mono pos (iSup_mono fun _ => Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_right))

theorem raw_cornered_eq_shift_and_divisor (a : ℕ) : raw n (mulAxisPower (fun _ => a) m) = raw n (m.shift (S.exponents (Pi.single 0 a))) ∧ ∀ i, raw n (corner S a i) = raw n (.divisor (S.exponents (Pi.single 0 a)) i) := by
  have (i : _) (l) : Factor.Mark.product (({X (S.axis 0 i)}, a) :: l) (S.units n i) = Factor.Mark.product (({∏ j, X j ^ S.exponents (Pi.single 0 a) ⟨i, j⟩}, 1) :: l) (S.units n i) := by
    rw [show ∏ j, X j ^ S.exponents (Pi.single 0 a) ⟨i, j⟩ = X (R := Qbar) (S.axis 0 i) ^ a by
      have (j : _) : S.exponents (Pi.single 0 a) ⟨i, j⟩ = if S.axis 0 i = j then a else 0 := (Finset.sum_eq_single 0 (by simp +contextual) (by simp)).trans (by simp)
      simp [this], product_cons (isHomogeneous_X ..), product_cons (isHomogeneous_X_pow ..), ← pow_mul]
    norm_cast; simp only [Nat.ceil_natCast, one_mul]
  exact ⟨iSup_congr fun i => congrArg _ (this ..), fun i => by rw [corner, Mark.divisor, raw_update_eq_map_product pos, raw_update_eq_map_product pos, this]⟩

end GaussianVarieties.Omega
