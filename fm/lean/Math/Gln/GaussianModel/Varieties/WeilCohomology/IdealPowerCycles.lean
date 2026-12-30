import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerPolynomial
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Varieties.Jets.Main

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound Variety Finset Module

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Obj} [x : X.Moving] [Y.Moving] (I : Ideal X.var.A) [X.var.Homog I] {c : ℝ} {e : ℕ}

@[simp] theorem units_moving {N : Type} [One N] (n : N) : X.S.units n = fun _ => n := funext fun i => ite_eq_left (x.out i)

variable (X) in
theorem Obj.pure : X.var.PureDim X.dim := by simpa [Obj.dim, x.out] using! X.e.smooth.2

omit x in
theorem exists_good (c : ℝ) : ∃ C : ℕ, ∀ b ≤ c, ∀ n > 0, ∀ g : _ → ℤ, (∀ j, (C * n : ℕ) ≤ g j) → (X.var.O.sub (I ^ ⌈b * n⌉₊)).Good (X.e.degree g) := by
  obtain ⟨k, s, e⟩ := X.var.exists_forms (I := I) (IsNoetherian.noetherian _)
  obtain ⟨w, l⟩ := Finite.exists_le fun p : _ × _ => (X.e.degree.symm (s p.1).deg p.2).toNat
  obtain ⟨v, h⟩ := Jets.exists_goodFrom_prod X.var.O (fun _ : Unit => I) (fun _ => X.e.unit fun _ => w) fun _ => e.ge.trans <| Ideal.span_mono <|
    Set.range_subset_iff.2 fun i => ⟨e.le (Ideal.subset_span ⟨i, rfl⟩), fun j => (w - X.e.degree.symm (s i).deg j).toNat, by
      convert (s i).mem using 2
      exact X.e.degree.symm.injective (funext fun j => by have := l (i, j); simp [Embedded.unit] at this ⊢; omega)⟩
  obtain ⟨D, l⟩ := Finite.exists_le v
  refine ⟨D + ⌈c⌉₊ * w, fun b le n p g k => ?_⟩
  have : ⌈b * n⌉₊ ≤ ⌈c⌉₊ * n := Nat.ceil_le.2 (by push_cast; grw [le, ← Nat.le_ceil])
  have (j : X.S.ι) : (v j + ⌈b * n⌉₊ * w : ℕ) ≤ g j := (Nat.cast_le.2 (by nlinarith [l j, Nat.mul_le_mul_right w this])).trans (k j)
  convert h (fun _ => ⌈b * n⌉₊) (I ^ ⌈b * n⌉₊) (by simp) fun j => (g j - (v j + ⌈b * n⌉₊ * w : ℕ)).toNat
  exact X.e.degree.symm.injective (funext fun j => by have := this j; simp [Embedded.unit] at this ⊢; omega)

omit x in
variable {I} in
theorem ord_top (h : I = ⊤) : ClassSpace.ord R (X.var.O.sub I) = 1 :=
  (ClassSpace.isAdditive_ord R).of_bijective (.of_finite (by simp)) (X.var.O.incl _) ⟨Subtype.val_injective, fun a => ⟨⟨a, h ▸ trivial⟩, rfl⟩⟩

omit x in
theorem mem_of_good {g f} (G : (X.var.O.sub I).Good g) (O : X.var.O.Good g) (m : f ∈ X.var.deg g) (h : ∀ x ∈ X.var.irr, ∃ r : ℕ, x ^ r * f ∈ I) : f ∈ I :=
  have ⟨y, _, e⟩ := G.exact' (f := X.var.O.incl I) (g := X.var.O.toQuot I) (.of_exact I.injective_subtype (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective) O m
    fun x i => (h x i).imp fun _ => (Submodule.Quotient.mk_eq_zero I).2
  e ▸ y.2

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

def power (c : ℝ) : Λ X.var γ := γ.limCl fun i => ClassSpace.ord R (X.var.O.sub (I ^ ⌈c * γ.n i⌉₊))

theorem lim_power (c : ℝ) : γ.LimCl (fun i => ClassSpace.ord R (X.var.O.sub (I ^ ⌈c * γ.n i⌉₊))) (power I γ c) :=
  (γ.boundedCl_ideal _ ((exists_good I c).imp fun _ h => .of_forall fun i => by simpa only [units_moving] using h c le_rfl _ (γ.pos i))).lim

theorem isCycle_power (s : Set X.S.Mark) (sub : ∀ m ∈ s, ∀ᶠ n : ℕ in atTop, I ^ ⌈c * n⌉₊ ≤ (m.ideal fun _ => n).map X.e.reduce)
    (near : ∀ᶠ a : _ → ℝ in atTop, ∀ U ∈ 𝓝 (power I γ c), ∃ b ≤ c, power I γ b ∈ U ∧ ∃ t ⊆ s, t.Finite ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f ∈ X.var.deg (X.e.degree (⌈a · * n⌉)), (∀ m ∈ t, f ∈ (m.ideal fun _ => n).map X.e.reduce) → ∀ x ∈ X.var.irr, ∃ r : ℕ, x ^ r * f ∈ I ^ ⌈b * n⌉₊) :
    γ.IsCycle (α := Unit) ((·, 1) '' s) ∧ γ.cl (α := Unit) X.var ((·, 1) '' s) = power I γ c := by
  obtain ⟨C, good⟩ := exists_good I c
  have G {a : _ → ℝ} (high : (fun _ => (C : ℝ)) ≤ a) {b} (l : b ≤ c) (i) := good b l _ (γ.pos i) (fun j => ⌈a j * (X.S.units (γ.n i) j : ℕ)⌉) fun j => by
    rw [units_moving]; rify; grw [← Int.le_ceil, ← high j]
  replace sub (m) (k : m ∈ s) : ∀ᶠ i in γ.filter, I ^ ⌈c * γ.n i⌉₊ ≤ (m.ideal (X.S.units (γ.n i))).map X.e.reduce := by
    simpa only [units_moving] using γ.tendsto.eventually (sub m k)
  suffices Class.CutsOut γ s fun i => I ^ ⌈c * γ.n i⌉₊ from ⟨this.isCycle, this.cl_eq (lim_power I γ c)⟩
  refine ⟨sub, (near.and (eventually_ge_atTop fun _ => (C : ℝ))).mono fun a ⟨near, high⟩ => Class.CutsOut.tendsto_of_le sub fun ε p => ?_, eventually_atTop.2 ⟨_, fun _ h => G h le_rfl⟩⟩
  have lim {b} (l : b ≤ c) := Germs.tendsto_share_chi (lim_power I γ b) (G high l)
  obtain ⟨b, l, lt, t, le, fin, h⟩ := near _ ((show Continuous fun y => Λ.chi (Λ.line _ γ (X.S.round a) * y) - Λ.chi (Λ.line _ γ (X.S.round a) * power I γ c) by fun_prop).tendsto _
    |>.eventually_lt_const ((sub_self _).trans_lt p))
  refine ⟨t, le, fin, ((((lim l).sub (lim le_rfl)).eventually_le_const lt).and (γ.tendsto.eventually h)).mono fun i ⟨lt, h⟩ =>
    (div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono fun f m => ?_)) (γ.volAt_pos ..).le).trans (sub_le_iff_le_add'.1 lt)⟩
  refine ⟨mem_of_good _ (G high l i) ((Mod.good_congr (X.var.O.incl _) ⟨Subtype.val_injective, fun a =>
    ⟨⟨a, by simp [Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (min_le_right c 0) (γ.n i).cast_nonneg)]⟩, rfl⟩⟩).1 (G high (min_le_left c 0) i)) m.2 ?_, m.2⟩
  rw [units_moving] at m
  exact h f m.2 (by simpa using m.1)

theorem exists_lim {q : ℕ → ClassSpace X.var R} {N j} (h : ∀ᶠ m : ℕ in atTop, 1 - ClassSpace.ord R (X.var.O.sub (I ^ m)) = ∑ j ∈ range N, (m : ℝ) ^ j • q j) (l : j < N) :
    ∃ y, γ.LimCl (fun i => (γ.n i : ℝ) ^ j • q j) y := by
  obtain ⟨A, a⟩ : ∃ A : Submodule ℝ (ℕ → ClassSpace X.var R), ∀ s, s ∈ A ↔ ∃ y, γ.LimCl s y :=
    ⟨⟨⟨⟨{s | ∃ y, γ.LimCl s y}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, _, .zero⟩, fun c _ ⟨_, a⟩ => ⟨_, a.const_smul c⟩⟩, fun _ => .rfl⟩
  exact (a _).1 <| coeff_mem (q := fun j i => (γ.n i : ℝ) ^ j • q j) ((eventually_forall_ge_atTop.2 h).mono fun m h => (a _).2 ⟨_, (Germs.LimCl.one.sub (lim_power I γ m)).congr fun i =>
    have e : ⌈(m : ℝ) * γ.n i⌉₊ = m * γ.n i := by rw [← Nat.cast_mul, Nat.ceil_natCast]
    (h _ (e.ge.trans' (Nat.le_mul_of_pos_right _ (γ.pos i)))).trans (by simp [e, mul_pow, mul_smul])⟩) l

theorem lim_below {d j : ℕ} {y} (m : y ∈ below X.var R d) (l : d + j ≤ X.dim) : γ.LimCl (fun i => (γ.n i : ℝ) ^ j • y) 0 := by
  induction m using Submodule.span_induction with
  | zero => simpa using .zero
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa [smul_comm c] using a.const_smul c
  | mem _ m =>
    obtain ⟨V, o, rfl⟩ := m
    obtain _ | d := d
    · simpa [(ClassSpace.isAdditive_ord R).null (o.out.mono (T := ∅) nofun).null] using .zero
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le l
    convert (γ.boundedCl_ord o.out.1 fun _ m => Nat.le_of_lt_succ (o.out.2 m)).lim.smul ((tendsto_inv_atTop_nhds_zero_nat.comp γ.tendsto).pow (k + 1)) using 2 with i
    · rw [smul_smul, Blocks.volAt, X.vol, e]; congr 1; have := γ.pos i; simp; field_simp; ring
    · simp

theorem exists_terms (f : Y ⟶ X) [f.map.IsClosedImmersion] (d : Y.dim + e = X.dim) : ∃ y : ℕ → Λ X.var γ, ∃ N > e,
    (∀ c > 0, 1 - power f.map.imageIdeal γ c = ∑ j ∈ range N, c ^ j • y j) ∧
    ∀ j ≤ e, (e.factorial : ℝ) • y j = ((ascPochhammer ℝ e).coeff j * 0 ^ (e - j)) • Λ.push f.map 1 := by
  obtain ⟨q, N, l, h, mem⟩ := exists_coeff R f.map (d ▸ X.pure) Y.pure
  have sum {c : ℝ} (p : 0 < c) : γ.LimCl (fun i => ∑ j ∈ range N, (⌈c * γ.n i⌉₊ / γ.n i : ℝ) ^ j • (γ.n i : ℝ) ^ j • q j) (1 - power f.map.imageIdeal γ c) :=
    (Germs.LimCl.one.sub (lim_power _ γ c)).congr' <| ((tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.comp γ.tendsto).const_mul_atTop p)).eventually h).mono
      fun i e => by simpa [smul_smul, ← mul_pow, (γ.pos i).ne'] using e
  choose! y lim using fun j => exists_lim _ γ h (j := j)
  refine ⟨y, N, l, fun c p => ?_, fun j le => ?_⟩
  · have t : Tendsto (fun i => (⌈c * γ.n i⌉₊ / γ.n i : ℝ)) γ.filter (𝓝 c) := (tendsto_nat_ceil_mul_div_atTop p.le).comp (tendsto_natCast_atTop_atTop.comp γ.tendsto)
    exact (sum p).unique (.sum _ fun j m => Germs.LimCl.smul (lim j (mem_range.1 m)) (t.pow j)) fun _ => rfl
  have t : Tendsto (fun i => (γ.n i : ℝ)⁻¹) γ.filter (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.comp γ.tendsto
  refine sub_eq_zero.1 (((Germs.LimCl.const_smul (lim j (by omega)) _).sub ((Germs.LimCl.one.push f.map).smul ((t.pow _).const_mul _))).unique
    (lim_below (j := j) γ (mem j (by omega)) (by omega)) fun i => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have := γ.pos i
  simp only [Blocks.volAt, Obj.vol, ← d]; match_scalars <;> simp [pow_add, mul_comm]; field_simp

theorem power_eq (f : Y ⟶ X) [f.map.IsClosedImmersion] (d : Y.dim + e = X.dim) : ∃ p : ℝ → Λ X.var γ, Continuous p ∧ (e.factorial : ℝ) • p 0 = Λ.push f.map 1 ∧
    ∀ c > 0, power f.map.imageIdeal γ c = 1 - c ^ e • p c := by
  obtain ⟨y, N, l, h, low⟩ := exists_terms γ f d
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨fun c => ∑ j ∈ range (k + 1), c ^ j • y (e + j), by fun_prop, ?_, fun c p => ?_⟩
  · simp [sum_range_succ', low, show (ascPochhammer ℝ e).coeff e = 1 by simpa [ascPochhammer_natDegree] using (monic_ascPochhammer ℝ e).coeff_natDegree]
  rw [← sub_sub_cancel 1 (power _ γ c), h c p, add_assoc, sum_range_add _ e, sum_eq_zero (s := range e) fun j m => ?_]
  · simp [smul_sum, smul_smul, pow_add]
  · simp [show y j = 0 by simpa [Nat.factorial_ne_zero, Nat.sub_ne_zero_of_lt (mem_range.1 m)] using low j (mem_range.1 m).le]

theorem tendsto_power (f : Y ⟶ X) [i : f.map.IsClosedImmersion] :
    Tendsto (fun c : ℝ => ((X.dim - Y.dim).factorial / c ^ (X.dim - Y.dim)) • (1 - power f.map.imageIdeal γ c)) (𝓝[>] 0) (𝓝 (Λ.push f.map 1)) := by
  obtain l | l := le_or_gt Y.dim X.dim
  · obtain ⟨p, c, z, e⟩ := power_eq γ f (Nat.add_sub_cancel' l)
    exact z ▸ tendsto_nhdsWithin_congr (fun c (o : 0 < c) => by simp [e c o, smul_smul, o.ne']) (c.continuousWithinAt.tendsto.const_smul _)
  have := i.affine
  have : Subsingleton Y.var.A := subsingleton_of_zero_eq_one <| eq_of_coords (zero_mem _) Y.var.one_mem fun v =>
    have ⟨y, _, e⟩ := Y.pure.exists_le v.pt; (l.not_ge (e ▸ f.map.dim_pt y ▸ X.pure.dim_le _)).elim
  have (c : ℝ) : power f.map.imageIdeal γ c = 1 := (lim_power _ γ c).unique .one fun _ => ord_top <| by
    rw [(Ideal.eq_top_iff_one _).2 ((f.map.mem_imageIdeal X.var.one_mem).2 (Subsingleton.elim ..)), Ideal.top_pow]
  simp [this, Germs.LimCl.one.unique (γ := γ) .zero fun _ => (ClassSpace.isAdditive_ord R).null (V := Y.var.O) fun m => Subsingleton.elim 0 m ▸ zero_mem _]

end GaussianVarieties.Weil
