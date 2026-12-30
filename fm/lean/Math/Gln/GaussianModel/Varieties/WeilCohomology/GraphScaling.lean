import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerCycles
import Gln.GaussianModel.Varieties.WeilCohomology.BlockMaps
import Gln.GaussianModel.Varieties.WeilCohomology.ActionOnClasses
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound Finset MvPolynomial CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {W X Y : Obj}
  {σ : Qbar ≃+* Qbar} {t c : ℝ} {φ : F →ₒ[Qbar] F}

def Conj (σ : Qbar ≃+* Qbar) (v w : X.Pt) : Prop := ∀ i j, w.eval ((X.e.system i).val j) = σ (v.eval ((X.e.system i).val j))

theorem exists_conj (σ) (v : X.Pt) : ∃ w, Conj σ v w :=
  have := RingHom.ker_isPrime v.eval
  (exists_coords X.e (fun s => σ (v.eval ((X.e.system s.1).val s.2))) (by simpa using! X.e.irr_le_iff.not.1 v.relevant) fun i f m => by
    dsimp only; rw [← map_aeval_int σ, ← map_aeval_int v.eval, X.e.aeval_system i f m]; simp).imp fun _ h i j => h ⟨i, j⟩

def Rational (f : X ⟶ Y) : Prop := ∀ σ (v w : X.Pt), Conj σ v w → Conj σ (v.map f.map) (w.map f.map)

theorem rational_id : Rational (𝟙 X) := fun _ _ _ h => h

theorem IsBlock.rational {f : X ⟶ Y} {π} (b : IsBlock f π) : Rational f := fun σ v w h i j =>
  have e := b.val i j (j.cast (by rw [b.factor])) rfl; (congrArg w.eval e).trans ((h ..).trans congr(σ (v.eval $e.symm)))

theorem Rational.lift {f : W ⟶ X} {g : W ⟶ Y} (a : Rational f) (b : Rational g) : Rational (lift f g) := by
  rintro σ v w h (i | i) j
  · rw [← (isBlock_fst X Y).val i j j rfl]; exact ((lift_fst f g).symm ▸ a) σ v w h i j
  · rw [← (isBlock_snd X Y).val i j j rfl]; exact ((lift_snd f g).symm ▸ b) σ v w h i j

theorem Conj.move [x : X.Moving] {v w : X.Pt} (h : Conj σ v w) (s) : (Jets.coordsMark v s).move σ t = Jets.coordsMark w (t • s) := funext fun i => by
  simp only [Blocks.Mark.move, x.out, ite_true, Jets.coordsMark, List.map_singleton]
  congr 2
  refine Set.ext ((map_surjective (σ : Qbar →+* Qbar) σ.surjective).forall.2 fun f => (map_injective _ σ.injective).mem_set_image.trans ?_)
  rw [show w.eval ∘ _ = (σ : Qbar →+* Qbar) ∘ v.eval ∘ _ from funext (h i), Set.mem_ofPred, Set.mem_ofPred, ← map_eval, map_eq_zero (σ : Qbar →+* Qbar)]

theorem pow_le_coordsMark (v : X.Pt) (s : X.S.ι → ℝ) (n : ℕ) : v.pt.ideal ^ (∑ i, ⌈s i * n⌉₊ + 1) ≤ ((Jets.coordsMark v s).ideal fun _ => n).map X.e.reduce := by
  let x (i) := v.eval ∘ (X.e.system i).val
  let m (i) := ((Ideal.span {f ∈ {f | eval (x i) f = 0} | ∃ n, f.IsHomogeneous n}).map (rename (R := Qbar) (⟨i, ·⟩ : _ → X.S.Var))).map X.e.reduce
  have le : v.pt.ideal ≤ ⨆ i ∈ univ, m i := Variety.le_of_forms fun ⟨g, a, d⟩ z => by
    replace z := (v.mem_pt d).1 z
    obtain ⟨g, rfl⟩ := X.e.degree.surjective g
    obtain ⟨f, h, rfl⟩ := (X.e.deg_eq g).le d
    let q := (Ideal.Quotient.mkₐ Qbar (⨆ i ∈ univ, m i)).comp X.e.reduce
    have := RingHom.ker_isPrime v.eval
    have (i : X.S.ι) : ∃ u, ∀ j, q (.X ⟨i, j⟩) = x i j • u :=
      have ⟨k, (n : x i k ≠ 0)⟩ := not_forall.1 (not_exists.1 (X.e.irr_le_iff.not.1 v.relevant) i)
      ⟨(x i k)⁻¹ • q (.X ⟨i, k⟩), fun j => by
        have : q (rename (⟨i, ·⟩) (.X j - (x i j * (x i k)⁻¹) • .X k)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 <| le_biSup m (mem_univ i) <|
          Ideal.mem_map_of_mem _ <| Ideal.mem_map_of_mem _ <| Ideal.subset_span ⟨by simp [n], 1, (isHomogeneous_X ..).sub ((homogeneousSubmodule ..).smul_mem _ (isHomogeneous_X ..))⟩
        simpa [sub_eq_zero, mul_smul] using this⟩
    choose u e using this
    suffices q f = v.eval (X.e.reduce f) • ∏ i, u i ^ (g i).toNat from Ideal.Quotient.eq_zero_iff_mem.1 (this.trans (smul_eq_zero_of_left z _))
    clear_value q
    rw [f.as_sum]; simp only [map_sum, sum_smul]
    refine sum_congr rfl fun d k => ?_
    have (i : X.S.ι) : (g i).toNat = ∑ j, d ⟨i, j⟩ := by
      simp [← h (mem_support_iff.1 k), Finsupp.weight_eq_sum, Fintype.sum_sigma, Pi.single_apply, ← Nat.cast_sum]
    simp [monomial_eq, C_mul', Fintype.prod_sigma, e, this, smul_pow, prod_smul, prod_pow_eq_pow_sum, mul_smul, x, Embedded.system]
  refine (Ideal.pow_right_mono le _).trans ?_
  induction (univ : Finset X.S.ι) using Finset.induction with
  | empty => simp
  | insert i t o ih =>
    rw [sum_insert o, Finset.iSup_insert, add_assoc]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ih)
    rw [← Ideal.map_pow, ← Ideal.map_pow]
    exact Ideal.map_mono (le_iSup_of_le i (Ideal.map_mono fun f h _ => ⟨0, Ideal.mem_sup_left (by simpa [Factor.Mark.product, Jets.coordsMark] using h)⟩))

variable (γ) in
theorem cl_empty (X : Obj) : γ.IsCycle (∅ : Problem X.S F Unit) ∧ γ.cl X.var (∅ : Problem X.S F Unit) = 1 := by
  simpa only [Set.image_empty] using And.intro (γ.cutsOut_empty X.var).isCycle ((γ.cutsOut_empty X.var).cl_eq (γ.limCl_top X.var))

instance (f : X ⟶ Y) : (lift (𝟙 X) f).map.IsClosedImmersion := Variety.Map.immersion_graph f.map

def marks (f : X ⟶ Y) (c : ℝ) : Set (X ⊗ Y).S.Mark := {m | ∃ (v : X.Pt) (s : _), 0 ≤ s ∧ ∑ i, s i < c ∧ Jets.coordsMark (v.map (lift (𝟙 X) f).map) s = m}

theorem exists_marks (f : X ⟶ Y) (a : (X ⊗ Y).S.ι → ℝ) {b : ℝ} (o : 0 < b) (l : b < c) : ∃ t ⊆ marks f c, t.Finite ∧ ∀ᶠ n : ℕ in atTop,
    ∀ y ∈ (X ⊗ Y).var.deg ((X ⊗ Y).e.degree (⌈a · * n⌉)), (∀ m ∈ t, y ∈ (m.ideal fun _ => n).map (X ⊗ Y).e.reduce) →
      ∀ x ∈ (X ⊗ Y).var.irr, ∃ r : ℕ, x ^ r * y ∈ (lift (𝟙 X) f).map.imageIdeal ^ ⌈b * n⌉₊ := by
  obtain ⟨⟨d, u, v⟩, B, le⟩ := And.intro (exists_between l) (Finite.exists_le a)
  obtain ⟨P, x, y⟩ := Jets.exists_points f.map (B + 1) o u
  have (n : ℕ) (o : 0 < n) (i) : ⌈a i * n⌉ ≤ (B + 1) * n := by grw [Int.ceil_lt_add_one, le i]; linarith [(Nat.one_le_cast (α := ℝ)).2 o]
  refine ⟨(fun q => Jets.coordsMark (q.1.map ((Variety.Map.id _).pair f.map)) q.2) '' SetLike.coe P, ?_, P.finite_toSet.image _,
    (eventually_gt_atTop 0).mono fun n o g m k => y n o (⌈a · * n⌉) (this n o) g m fun q m => Set.forall_mem_image.1 k m⟩
  exact fun _ ⟨q, m, e⟩ => ⟨q.1, q.2, (x q m).1, (x q m).2.trans_lt v, e⟩

theorem eventually_le_mark (f : X ⟶ Y) {m} (h : m ∈ marks f c) : ∀ᶠ n : ℕ in atTop, (lift (𝟙 X) f).map.imageIdeal ^ ⌈c * n⌉₊ ≤ (m.ideal fun _ => n).map (X ⊗ Y).e.reduce := by
  let g := (lift (𝟙 X) f).map
  obtain ⟨v, s, a, b, e⟩ := h
  filter_upwards [((tendsto_finsetSum univ fun i _ => (tendsto_nat_ceil_mul_div_atTop (a i)).comp tendsto_natCast_atTop_atTop).add
    tendsto_one_div_atTop_nhds_zero_nat).eventually_lt_const ((add_zero _).trans_lt b), eventually_gt_atTop 0] with n l o
  simp only [Function.comp, ← sum_div, ← add_div] at l
  refine e ▸ le_trans ((Ideal.pow_right_mono (Variety.le_of_forms fun a m => ((v.map g).mem_pt a.mem).2 ?_) _).trans (Ideal.pow_le_pow_right ?_)) (pow_le_coordsMark ..)
  exacts [(congrArg v.eval (g.imageIdeal_eq_zero m)).trans (map_zero _), (Nat.lt_ceil.2 (by push_cast; exact (div_lt_iff₀ (Nat.cast_pos.2 o)).1 l)).le]

variable (γ) in
theorem cl_marks [X.Moving] [Y.Moving] (f : X ⟶ Y) (c : ℝ) (pos : 0 < c) :
    γ.IsCycle (α := Unit) ((·, 1) '' marks f c) ∧ γ.cl (α := Unit) (X ⊗ Y).var ((·, 1) '' marks f c) = power (lift (𝟙 X) f).map.imageIdeal γ c :=
  have ⟨p, cont, _, k⟩ := power_eq γ (lift (𝟙 X) f) (X.dim_tensor Y).symm
  isCycle_power _ γ _
    (fun _ => eventually_le_mark f)
    (.of_forall fun a U m => by
      obtain ⟨b, ⟨m, o⟩, l⟩ := ((((show Continuous fun c => 1 - c ^ Y.dim • p c by fun_prop).tendsto c |>.eventually_mem (k c pos ▸ m)).and
        (lt_mem_nhds pos)).filter_mono (nhdsWithin_le_nhds (s := .Iio c)) |>.and self_mem_nhdsWithin).exists
      exact ⟨b, le_of_lt l, k b o ▸ m, exists_marks f a o l⟩)

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (h : γ.IsSymmetry σ t φ)

theorem move_one (X : Obj) : move h (1 : Λ X.var γ) = 1 := by rw [← (cl_empty γ X).2, move_cl h (cl_empty γ X).1, Problem.move, Set.image_empty]

theorem move_graph [X.Moving] [Y.Moving] {f : X ⟶ Y} (r : Rational f) : move h (Λ.push (lift (𝟙 X) f).map 1) = t ^ Y.dim • Λ.push (lift (𝟙 X) f).map 1 := by
  obtain ⟨p, cont, zero, eq⟩ := power_eq γ (lift (𝟙 X) f) (X.dim_tensor Y).symm
  have cycle := cl_marks γ f
  have e (c : ℝ) : Problem.move (α := Unit) σ t φ ((·, 1) '' marks f c) = (·, 1) '' marks f (t * c) := by
    have one : φ ∘ (1 : Unit → F) = 1 := funext fun _ => map_one φ
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨v, s, a, b, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨w, k⟩ := exists_conj σ v
      exact ⟨_, ⟨w, t • s, smul_nonneg h.pos.le a, by simpa [← mul_sum, h.pos], rfl⟩, Prod.ext ((rational_id.lift r σ v w k).move s).symm one.symm⟩
    · rintro _ ⟨_, ⟨w, s, a, b, rfl⟩, rfl⟩
      obtain ⟨v, k⟩ := exists_conj σ.symm w
      exact ⟨_, ⟨_, ⟨v, t⁻¹ • s, smul_nonneg (inv_pos.2 h.pos).le a, by simpa [← mul_sum, inv_mul_lt_iff₀ h.pos], rfl⟩, rfl⟩,
        Prod.ext (((rational_id.lift r σ v w fun i j => by simp [k i j]).move _).trans (congrArg _ (smul_inv_smul₀ h.pos.ne' s))) one⟩
  have : move h (p 0) = t ^ Y.dim • p (t * 0) := Set.EqOn.closure (s := .Ioi 0) (f := (move h <| p ·)) (g := fun c => t ^ Y.dim • p (t * c)) (fun c (o : 0 < c) => by
    have := move_cl (X := (X ⊗ Y).var) h (cycle c o).1
    rw [e, (cycle c o).2, (cycle _ (mul_pos h.pos o)).2, eq c o, eq _ (mul_pos h.pos o), map_sub, move_one, sub_right_inj, map_smul, mul_pow, mul_comm, mul_smul] at this
    exact smul_right_injective _ (pow_pos o _).ne' this) ((move h).continuous_of_finiteDimensional.comp cont) (by fun_prop) (by simp)
  rw [← zero, map_smul, this, mul_zero, smul_comm]

end GaussianVarieties.Weil
