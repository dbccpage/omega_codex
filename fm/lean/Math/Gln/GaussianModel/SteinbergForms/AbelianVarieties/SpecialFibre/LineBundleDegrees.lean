import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.Homomorphisms
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.Duality

noncomputable section
namespace SteinbergForms.Abelian.Scheme
open MvPowerSeries
open scoped Pointwise ComplexOrder
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {R : Type} [CommRing R] {p : ℕ} {A : Torus V ι} {B : Torus W κ} {C : Torus U μ} {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} {Λ'' : Submodule ℤ U}
  {X : Scheme A Λ p R} {Y : Scheme B Λ' p R} {Z : Scheme C Λ'' p R} {S S' : Submodule R (tame Λ p → MvPowerSeries ι R)} {H G : Matrix ι ι ℂ}
  {H' : Matrix κ κ ℂ}

variable (X) in
structure State where
  toFun : Submodule R (tame Λ p → MvPowerSeries ι R) → ℝ
  mul {S S' : Submodule R (tame Λ p → MvPowerSeries ι R)} : X.Regular S → X.Regular S' → toFun (S * S') = toFun S + toFun S'
  mono {S S' : Submodule R (tame Λ p → MvPowerSeries ι R)} : X.Regular S → X.Regular S' → Below S S' → toFun S ≤ toFun S'

instance : CoeFun X.State fun _ => Submodule R (tame Λ p → MvPowerSeries ι R) → ℝ := ⟨State.toFun⟩

namespace State
variable (d : X.State)

theorem pow (r : X.Regular S) (k : ℕ) : d (S ^ k) = k * d S := by
  induction k with
  | zero => simpa using d.mul (r.pow 0) r
  | succ k ih => rw [pow_succ, d.mul (r.pow k) r, ih]; push_cast; ring

theorem nonneg (r : X.Regular S) : 0 ≤ d S := by simpa only [d.pow r, Nat.cast_zero, zero_mul] using d.mono (r.pow 0) r (pow_zero S ▸ r.1)

theorem Θ_add (h : A.Ample Λ H) (g : A.Ample Λ G) : d (X.Θ (H + G)) = d (X.Θ H) + d (X.Θ G) := by
  have a : ∀ i, A.Ample Λ (![H, G, H + G] i) := by simp [Fin.forall_fin_succ, h, g, h.add g]
  obtain ⟨c, l⟩ := X.le_mul _ a
  have e (k : Fin 3 → ℕ) (z : ∀ i, c < k i) (j) := by
    have b : A.Ample Λ (∑ i, k i • ![H, G, H + G] i) :=
      Finset.sum_induction_nonempty _ _ (fun _ _ => .add) Finset.univ_nonempty fun i _ => (a i).nsmul (z i).pos
    have := d.mul (X.regular b) (X.regular (a j))
    rw [← (l k j (z j).le).antisymm (X.mul_le b (a j)), Fin.sum_univ_three] at this
    exact this
  have x := e (fun _ => c + 1) (by simp) 0
  have y := e ![c + 2, c + 1, c + 1] (by simp [Fin.forall_fin_succ]) 1
  have z := e (fun _ => c + 1) (by simp) 2
  simp only [Matrix.cons_val] at x y z
  rw [show (c + 2) • H + (c + 1) • G + (c + 1) • (H + G) = (c + 1) • H + (c + 1) • G + (c + 1) • (H + G) + H by module, add_assoc _ H] at y
  linarith

theorem Θ_nsmul (h : A.Ample Λ H) {k : ℕ} (z : 0 < k) : d (X.Θ (k • H)) = k * d (X.Θ H) := by
  induction k, z using Nat.le_induction with
  | base => simp
  | succ k z ih => rw [succ_nsmul, d.Θ_add (h.nsmul z) h, ih]; push_cast; ring

theorem exists_cls : ∃ f : Matrix ι ι ℂ →ₗ[ℚ] ℝ, ∀ H, A.Ample Λ H → d (X.Θ H) = f H := by
  obtain z | ⟨G, g⟩ := forall_or_exists_not fun H => ¬A.Ample Λ H
  · exact ⟨0, by simp [z]⟩
  have g := of_not_not g
  let T := Submodule.span ℚ ((fun H => (H, d (X.Θ H))) '' {H | A.Ample Λ H})
  have t (x) (m : x ∈ T) : ∃ k > 0, ∃ H G, A.Ample Λ H ∧ A.Ample Λ G ∧ k • x = (H, d (X.Θ H)) - (G, d (X.Θ G)) := by
    obtain ⟨⟨k, z⟩, m⟩ := multiple_mem_span_of_mem_localization_span (Submonoid.pos ℤ) ℚ _ x m
    lift k to ℕ using le_of_lt z
    refine ⟨k, Int.natCast_pos.1 z, ?_⟩
    rw [Submonoid.mk_smul, natCast_zsmul] at m
    generalize k • x = y at m
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at m
    induction m using AddSubgroup.closure_induction with
    | mem _ m => obtain ⟨H, h, rfl⟩ := m; exact ⟨_, _, h.add g, g, by simp [d.Θ_add h g]⟩
    | zero => exact ⟨_, _, g, g, by simp⟩
    | add _ _ _ _ x y =>
      obtain ⟨_, _, a, b, rfl⟩ := x; obtain ⟨_, _, c, e, rfl⟩ := y
      exact ⟨_, _, a.add c, b.add e, by simp [d.Θ_add, a, b, c, e, sub_add_sub_comm]⟩
    | neg _ _ x => obtain ⟨_, _, a, b, rfl⟩ := x; exact ⟨_, _, b, a, neg_sub ..⟩
  have z (x) (m : x ∈ T) (e : x.1 = 0) : x.2 = 0 := by
    obtain ⟨k, z, H, G, -, -, f⟩ := t x m
    obtain rfl : H = G := sub_eq_zero.1 (by simpa [e] using (congrArg Prod.fst f).symm)
    simpa [z.ne'] using congrArg Prod.snd f
  obtain ⟨f, e⟩ := T.toLinearPMap.toFun.exists_extend
  refine ⟨f, fun H h => ?_⟩
  obtain ⟨y, a, b⟩ := (LinearPMap.mem_graph_iff _).1 ((T.toLinearPMap_graph_eq z).ge (Submodule.subset_span ⟨H, h, rfl⟩))
  exact b.symm.trans (congr($e y).symm.trans (congrArg f a))

def cls : Matrix ι ι ℂ →ₗ[ℚ] ℝ := d.exists_cls.choose

theorem Θ_eq (h : A.Ample Λ H) : d (X.Θ H) = d.cls H := d.exists_cls.choose_spec H h

theorem cls_nonneg [A.HasCM] [Λ.IsLattice ℚ] (r : A.Rational H) (h : H.PosSemidef) : 0 ≤ d.cls H := by
  obtain ⟨k, z, v⟩ := r.exists_divisible Λ 24 (by simp)
  obtain ⟨G, g⟩ := A.exists_ample Λ
  have a (j : ℕ) : A.Ample Λ (G + j • k • H) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      refine ⟨ih.1.add_posSemidef (Nat.cast_smul_eq_nsmul ℝ k H ▸ h.smul k.cast_nonneg), fun a x b y => ?_⟩
      obtain ⟨s, e⟩ := ih.2 a x b y; obtain ⟨t, f⟩ := v a x b y
      exact ⟨s + t, by rw [Int.cast_add, mul_add, ← e, ← f]; simp only [Torus.form, herm, Matrix.add_mulVec (G + _), dotProduct_add, Complex.add_im]⟩
  by_contra! l
  obtain ⟨j, b⟩ := exists_lt_nsmul (nsmul_pos (neg_pos.2 l) z.ne') (d.cls G)
  have := d.nonneg (X.regular (a j))
  rw [d.Θ_eq (a j), map_add, map_nsmul, map_nsmul] at this
  simp only [smul_neg] at b; linarith

theorem smul (r : X.Regular S) {u : tame Λ p → MvPowerSeries ι R} (i : IsUnit u) : X.Regular (u • S) ∧ d (u • S) = d S :=
  have a : Below (u • S) S := .of_le_smul i le_rfl
  have b : Below S (u • S) := .of_smul_le i le_rfl
  have s := r.of_below (r.1.trans b) a
  ⟨s, (d.mono s r a).antisymm (d.mono r s b)⟩

theorem pulls {φ : X.Hom Y} (h : φ.Pulls H' H) (a : B.Ample Λ' H') : d (φ.sys H') = d.cls H := by
  obtain ⟨u, i, -, G, g, b, e⟩ := h
  obtain ⟨r, f⟩ := d.smul (φ.regular_sys a) i
  simpa [e, f, d.Θ_eq b, d.Θ_eq g] using (d.mul r (X.regular g)).symm

@[simps] def push (φ : X.Hom Y) : Y.State where
  toFun S := d (pullSys φ.addr φ.germ S)
  mul a b := by rw [pullSys_mul, d.mul (φ.regular_pull a) (φ.regular_pull b)]
  mono a b h := d.mono (φ.regular_pull a) (φ.regular_pull b) (h.pull _ _)

theorem comp_sys (ψ : Y.Hom Z) (φ : X.Hom Y) (K) : d ((ψ.comp φ).sys K) = d.push φ (ψ.sys K) := by rw [Hom.comp_sys]; rfl
theorem sys_eq (φ : X.Hom Y) (a : B.Ample Λ' H') : d (φ.sys H') = (d.push φ).cls H' := (d.push φ).Θ_eq a

end State

theorem le_of_states (a : X.Regular S) (b : X.Regular S') (h : ∀ d : X.State, d S ≤ d S') : X.IsAsymptoticallyLeClass S S' := fun H m j => by
  classical
  let N : Submonoid (Submodule R (tame Λ p → MvPowerSeries ι R)) := ⟨⟨{S | X.Regular S}, .mul⟩, pow_zero S ▸ a.pow 0⟩
  obtain ⟨c, l⟩ := X.le_mul (r := 1) (fun _ => H) fun _ => m
  have g (k) : X.Θ ((c + 1 + k) • H) ≤ X.Θ ((c + 1) • H) * X.Θ H ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := l (fun _ => c + 1 + k) 0 (by omega)
      rw [Fin.sum_univ_one] at this
      rw [← add_assoc, succ_nsmul, pow_succ, ← mul_assoc]; exact this.trans (mul_le_mul' ih le_rfl)
  have m' := m.nsmul c.succ_pos
  have o : OrderUnit (fun x y : N => Below x.1 y.1) ⟨_, X.regular m'⟩ := ⟨fun _ => .refl _, .trans, .mul, fun x => x.2.1, fun x => by
    obtain ⟨k, e⟩ := Filter.eventually_atTop.1 (x.2.eventually m)
    refine ⟨k + 1, ((e _ (by omega)).trans (.of_le (g k))).trans ?_⟩
    rw [SubmonoidClass.coe_pow, pow_succ']
    exact .mul (.refl _) (.pow ((((X.regular m).pow c).1.mul_left _).trans (.of_le (pow_succ (X.Θ H) c ▸ X.pow_le m c.succ_pos))) k)⟩
  obtain ⟨k, z, e⟩ := o.exists_pow (a := ⟨_, (a.pow j).pow (c + 1 + (c + 1))⟩)
      (b := ⟨_, ((b.pow j).pow (c + 1 + (c + 1))).mul (X.regular m')⟩) fun f x y z => by
    let d : X.State := ⟨fun S => if h : X.Regular S then f ⟨S, h⟩ else 0, fun a b => by simp only [a, b, a.mul b, dite_true]; exact x ⟨_, a⟩ ⟨_, b⟩,
      fun a b => by simpa [a, b] using y ⟨_, a⟩ ⟨_, b⟩⟩
    have e (x : N) : f x = d x.1 := by simp [d, show X.Regular x.1 from x.2]
    simp only [e, d.mul ((b.pow j).pow _) (X.regular m'), d.pow, a, b, a.pow, b.pow] at z ⊢
    exact lt_add_of_le_of_pos (by gcongr; exact h d) z
  refine ⟨(c + 1 + (c + 1)) * k, by positivity, ?_⟩
  simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul] at e
  rw [mul_assoc, mul_pow] at e
  rw [pow_mul, pow_mul, mul_nsmul, add_nsmul]
  exact e.trans (.mul (.refl _) (.of_le ((pow_le_pow_left' (X.mul_le m' m') k).trans (X.pow_le (m'.add m') z))))

theorem IsAsymptoticallyLeClass.states (h : X.IsAsymptoticallyLeClass S S') (a : X.Regular S) (b : X.Regular S') (d : X.State) : d S ≤ d S' := by
  obtain ⟨H, m, -⟩ := a.2
  by_contra! l
  obtain ⟨j, l⟩ := exists_lt_nsmul (sub_pos.2 l) (d (X.Θ H))
  obtain ⟨k, z, e⟩ := h H m j
  have := d.mono ((a.pow j).pow k) (((b.pow j).pow k).mul (X.regular (m.nsmul z))) e
  simp only [d.mul ((b.pow j).pow _) (X.regular (m.nsmul z)), d.pow, a, b, a.pow, b.pow, d.Θ_nsmul m z, ← mul_add] at this
  have := le_of_mul_le_mul_left this (Nat.cast_pos.2 z)
  rw [nsmul_eq_mul] at l; linarith

theorem Regular.exists_bound (a : X.Regular S) (h : A.Ample Λ H) : ∃ C : ℝ, ∀ d : X.State, d S ≤ C * d (X.Θ H) :=
  let ⟨k, b, z⟩ := ((a.eventually h).and (Filter.eventually_gt_atTop 0)).exists
  ⟨k, fun d => d.Θ_nsmul h z ▸ d.mono a (X.regular (h.nsmul z)) b⟩

variable [A.HasCM] [Λ.IsLattice ℚ]

variable (X) in
theorem pulls_nsmul (h : A.Ample Λ H) {k : ℕ} (z : 0 < k) : (k • Hom.id X).Pulls H (k ^ 2 • H) := by
  obtain ⟨u, i, l, G, g, e⟩ := X.pull_mul h k z
  have a := h.nsmul (pow_pos z 2)
  rw [show pullSys (fun a : tame Λ p => k • a) (X.law.mul k) (X.Θ H) = (k • Hom.id X).sys H by
    rw [Hom.sys, Hom.nsmul_addr, ← natCast_zsmul (Hom.id X), Hom.zsmul_germ, Hom.id_germ, Germ.comp_id]; rfl] at l e
  exact ⟨u, i, fun _ => l, G, g, a.add g, ((mul_le_mul' l le_rfl).trans (X.mul_le a g)).antisymm e⟩

variable [B.HasCM] [Λ'.IsLattice ℚ]

namespace State
variable (d : X.State) (a : B.Ample Λ' H')
include a

variable (Y) in
theorem exists_pair : ∃ f : X.Hom Y →+ X.Hom Y →+ ℝ, (∀ x y, f x y = f y x) ∧ ∀ φ, f φ φ = d (φ.sys H') := exists_bilinear (fun φ ψ => by
  have b := a.nsmul two_pos
  have := d.mono (((φ + ψ).regular_sys a).mul ((φ - ψ).regular_sys a)) ((φ.regular_sys b).mul (ψ.regular_sys b))
    (Y.below_square a φ.addr ψ.addr ⟨φ.germ⟩ ⟨ψ.germ⟩)
  rw [d.mul (Hom.regular_sys _ a) (Hom.regular_sys _ a), d.mul (φ.regular_sys b) (ψ.regular_sys b)] at this
  exact this.trans_eq congr($((d.push φ).Θ_nsmul a two_pos) + $((d.push ψ).Θ_nsmul a two_pos))) fun φ => by
  rw [show φ + φ = (2 • Hom.id Y).comp φ from Hom.ext_addr (by simp [two_nsmul]), comp_sys, pulls _ (Y.pulls_nsmul a two_pos) a, map_nsmul, d.sys_eq φ a]
  norm_num

def pair : X.Hom Y →+ X.Hom Y →+ ℝ := (d.exists_pair Y a).choose

theorem pair_comm (φ ψ : X.Hom Y) : d.pair a φ ψ = d.pair a ψ φ := (d.exists_pair Y a).choose_spec.1 φ ψ
theorem pair_self (φ : X.Hom Y) : d.pair a φ φ = d (φ.sys H') := (d.exists_pair Y a).choose_spec.2 φ
theorem pair_nonneg (φ : X.Hom Y) : 0 ≤ d.pair a φ φ := d.pair_self a φ ▸ d.nonneg (φ.regular_sys a)

theorem abs_pair_le (φ ψ : X.Hom Y) : |d.pair a φ ψ| ≤ d (φ.sys H') + d (ψ.sys H') := by
  have x := d.pair_nonneg a (φ + ψ)
  have y := d.pair_nonneg a (φ - ψ)
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, d.pair_comm a ψ φ, pair_self] at x y
  exact abs_le.2 ⟨by linarith, by linarith⟩

end State

variable (X Y) [Nontrivial R]

theorem exists_discrete (h : A.Ample Λ H) (a : B.Ample Λ' H') : ∃ c : ℝ, 0 < c ∧ ∀ φ : X.Hom Y, (∀ d : X.State, d (φ.sys H') ≤ c * d (X.Θ H)) → φ = 0 := by
  obtain ⟨c, o⟩ := X.exists_order h
  refine ⟨((2 * c + 1 : ℕ) : ℝ)⁻¹, by positivity, fun φ l => Hom.ext_addr fun x => by_contra fun z => ?_⟩
  obtain ⟨k, w, b⟩ := le_of_states ((φ.regular_sys a).pow (2 * c + 1)) (X.regular h)
    (fun d => by rw [d.pow (φ.regular_sys a)]; exact (le_inv_mul_iff₀ (by positivity)).1 (l d)) H h 1
  obtain ⟨f, m, e, i⟩ := Y.separates a (φ.addr x) 0 z
  obtain ⟨u, j, b⟩ := b {0}
  rw [pow_one, pow_one, ← pow_mul] at b
  have m := X.mul_le (h.nsmul w) (h.nsmul w) (mul_le_mul' (X.pow_le h w) le_rfl (b _ (Submodule.pow_mem_pow _ (Submodule.mem_map_of_mem m) _)))
  rw [← add_nsmul] at m
  have := o _ (by omega) _ m x fun d l => mem_deep.1 (Ideal.mul_mem_left _ _ (pow_mem_deep (n := 1) (by simpa) _)) d (by nlinarith)
  have i := (j 0 (by simp)).mul ((i.map φ.germ.pull).pow ((2 * c + 1) * k))
  exact i.ne_zero (by simpa using congrFun this 0)

theorem exists_saturation {I : Type*} [Fintype I] (g : I → X.Hom Y) :
    ∃ N > 0, ∀ φ, ∀ k > 0, k • φ ∈ Submodule.span ℤ (Set.range g) → N • φ ∈ Submodule.span ℤ (Set.range g) := by
  obtain ⟨H, h⟩ := A.exists_ample Λ
  obtain ⟨H', a⟩ := B.exists_ample Λ'
  obtain ⟨c, z, e⟩ := exists_discrete X Y h a
  refine Abelian.exists_saturation (fun d : X.State => d.pair a) (fun d => c * d (X.Θ H)) (fun d => mul_nonneg z.le (d.nonneg (X.regular h))) g
    (fun φ ψ => ?_) (by simpa only [State.pair_self])
  obtain ⟨x, u⟩ := (φ.regular_sys a).exists_bound h
  obtain ⟨y, v⟩ := (ψ.regular_sys a).exists_bound h
  exact ⟨(x + y) / c, fun d => (d.abs_pair_le a φ ψ).trans ((add_le_add (u d) (v d)).trans_eq (by field_simp))⟩

end SteinbergForms.Abelian.Scheme
