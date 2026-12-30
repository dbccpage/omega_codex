import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Flatness

noncomputable section
namespace SteinbergForms.Abelian.Tate
open MvPowerSeries Module Function
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι] {q : ℕ} {fr : K →+* K} (hq : 1 < q) (hf : ∀ x, fr x = x ^ q)

include hq hf in
theorem span_fixed [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (dv : p ∣ q) (alg : ∀ x : K, ∃ k > 0, x ^ p ^ k = x) {E : Type*} [AddCommGroup E]
    [Module K E] (Φ : E →ₛₗ[fr] E) (inj : Injective Φ) {S : Submodule K E} (g : S.FG) (st : ∀ x ∈ S, Φ x ∈ S) : S ≤ .span K {x ∈ S | Φ x = x} := fun v m => by
  classical
  obtain ⟨e, pos, per⟩ : v ∈ periodicPts Φ := by
    obtain ⟨n, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
    choose a h using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (st _ (Submodule.subset_span ⟨i, rfl⟩))
    obtain ⟨c, k⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
    let := ZMod.algebra K p
    let R := Algebra.adjoin (ZMod p) (Set.range c ∪ Set.range (uncurry a))
    have : Module.Finite (ZMod p) R := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) fun x _ =>
      let ⟨k, z, e⟩ := alg x
      IsAlgebraic.isIntegral ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) z.ne' (Fact.out : p.Prime).one_lt, by simp [e]⟩
    have : Finite R := Module.finite_of_finite (ZMod p)
    have o (j) : Φ^[j] v ∈ Set.range fun c : Fin n → R => ∑ i, (c i).1 • b i := by
      induction j with
      | zero => exact ⟨fun i => ⟨c i, Algebra.subset_adjoin (.inl ⟨i, rfl⟩)⟩, k⟩
      | succ j ih =>
        obtain ⟨c, e⟩ := ih
        refine ⟨fun i => ∑ l, c l ^ q * ⟨a l i, Algebra.subset_adjoin (.inr ⟨(l, i), rfl⟩)⟩, ?_⟩
        rw [iterate_succ_apply', ← e]
        simpa [← h, hf, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm
    obtain ⟨i, j, l, e⟩ := (Set.finite_range _).exists_lt_map_eq_of_forall_mem o
    exact ⟨j - i, Nat.sub_pos_of_lt l, iterate_cancel inj e.symm⟩
  by_contra z
  obtain ⟨f, z, l⟩ := Submodule.exists_le_ker_of_notMem z
  have big := Nat.one_lt_pow pos.ne' hq
  have it (t : K) (i) : Φ^[i] (t • v) = t ^ q ^ i • Φ^[i] v := by
    induction i with
    | zero => simp
    | succ i ih => simp only [iterate_succ_apply', ih, map_smulₛₗ, hf, pow_succ, pow_mul]
  have : ∑ i ∈ Finset.range e, Polynomial.monomial (q ^ i) (f (Φ^[i] v)) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (ι := (.X ^ q ^ e - .X : Polynomial K).rootSet K) Subtype.val_injective (fun ⟨t, r⟩ => ?_) ?_
    · have r : t ^ q ^ e = t := by simpa [sub_eq_zero] using (Polynomial.mem_rootSet.1 r).2
      have := l (Submodule.subset_span (a := ∑ i ∈ Finset.range e, Φ^[i] (t • v)) ⟨sum_mem fun i _ => Set.MapsTo.iterate (f := Φ) (s := (S : Set E)) (fun x => st x) i (S.smul_mem t m), by
        have := (Finset.sum_range_succ' (fun i => Φ^[i] (t • v)) e).symm.trans (Finset.sum_range_succ ..)
        rw [it t e, r, per.eq] at this
        simpa only [map_sum, iterate_succ_apply', iterate_zero_apply, add_left_inj] using this⟩)
      simpa [it, Polynomial.eval_finsetSum, mul_comm] using this
    · rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ (dv.pow pos.ne')) (IsAlgClosed.splits _), FiniteField.X_pow_card_sub_X_natDegree_eq K big]
      exact (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := q ^ e - 1) fun i m => (Polynomial.natDegree_monomial_le _).trans
        (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right hq (Finset.mem_range.1 m)))).trans_lt (by omega)
  exact z (by simpa [Polynomial.coeff_monomial, hq.ne', pos] using congrArg (Polynomial.coeff · 1) this)

variable (fr) in
theorem exists_retraction : ∃ r : K →+ K, r 1 = 1 ∧ (∀ x, fr (r x) = r x) ∧ ∀ x y, fr y = y → r (x * y) = r x * y := by
  obtain ⟨r, e⟩ := Module.Projective.exists_dual_eq_one (fr.eqLocusField (.id K)) (one_ne_zero (α := K))
  exact ⟨.mk' (fun x => r x) (by simp), by simp [e], fun x => (r x).2, fun x y h => by
    rw [mul_comm, mul_comm _ y]; exact congrArg Subtype.val (r.map_smul ⟨y, h⟩ x)⟩

def Small (C : ℝ) (s : Set (MvPowerSeries σ K)) : Prop :=
  ∃ N : Submodule K (MvPowerSeries σ K), 1 ∈ N ∧ s ⊆ N ∧ N.FG ∧ ∀ j : ℕ, 0 < j → finrank K ↥(N ^ j) ≤ C * j ^ Fintype.card σ

theorem Small.mono {C} {s t : Set (MvPowerSeries σ K)} (h : Small C s) (l : t ⊆ s) : Small C t := h.imp fun _ h => ⟨h.1, l.trans h.2.1, h.2.2⟩

theorem small_ratios {T : Type} {C : ℝ} {S : Submodule K (T → MvPowerSeries σ K)}
    (h : ∀ j : ℕ, 0 < j → ∃ U, S ^ j ≤ U ∧ U.FG ∧ finrank K U ≤ C * j ^ Fintype.card σ) {g} (m : g ∈ S) {a} (u : IsUnit (g a)) :
    Small C {z | ∃ f ∈ S, f a = z * g a} := by
  obtain ⟨v, e⟩ := u.exists_left_inv
  let ev := Pi.evalAlgHom K (fun _ : T => MvPowerSeries σ K) a
  have l : {z | ∃ f ∈ S, f a = z * g a} ⊆ ((K ∙ v) * S.map ev.toLinearMap : Submodule K _) := fun z ⟨f, m, k⟩ =>
    Submodule.mem_span_singleton_mul.2 ⟨f a, ⟨f, m, rfl⟩, by linear_combination v * k + z * e⟩
  refine ⟨_, l ⟨g, m, by simp⟩, l, ?_, fun j z => ?_⟩
  · obtain ⟨U, l, f, -⟩ := h 1 one_pos
    exact (Submodule.fg_span_singleton v).mul ((f.of_le ((pow_one S).ge.trans l)).map _)
  obtain ⟨U, l, f, b⟩ := h j z
  have := Module.Finite.iff_fg.2 f
  refine le_trans (Nat.cast_le.2 ((Submodule.finrank_mono ?_).trans (U.finrank_map_le (.mulLeft K (v ^ j) ∘ₗ ev.toLinearMap)))) b
  rw [mul_pow, Submodule.span_pow, Set.singleton_pow, ← Submodule.map_pow]
  intro _ n
  obtain ⟨_, ⟨f, m, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 n
  exact ⟨f, l m, rfl⟩

variable (σ fr) in
def bounded (C : ℝ) : Set (MvPowerSeries σ K) := {z | z.map fr = z ∧ Small C (insert z (Set.range X))}

include hq hf in
theorem finite_bounded (C) : (bounded σ fr C).Finite := by
  classical
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ K)
  obtain ⟨j, l⟩ := exists_nat_gt (max (C * (Fintype.card σ + 1) ^ Fintype.card σ) 0)
  obtain ⟨l, pos⟩ := max_lt_iff.1 l
  let ex (d : σ → Fin j) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i
  have inj : Injective ex := fun a b h => funext fun i => Fin.ext congr($h i)
  let P (c : (σ → Fin j) × Fin j → K) : Polynomial (MvPowerSeries σ K) := ∑ k, .monomial k.2 (monomial (ex k.1) (c k))
  have fin : {x | fr x = x}.Finite := by
    simpa [hf, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K hq)
  refine (((Set.Finite.pi' fun _ => fin).sdiff (t := {0})).biUnion fun c m => Polynomial.finite_setOfPred_isRoot (p := P c) fun e => m.2 (funext fun k => ?_)).subset ?_
  · simpa [P, Polynomial.coeff_monomial, Fintype.sum_prod_type, Fin.val_inj, coeff_monomial, inj.eq_iff] using congr(coeff (ex k.1) (Polynomial.coeff $e k.2))
  rintro z ⟨fix, N, o, s, g, b⟩
  have pw {x} (m : x ∈ N) (k : Fin j) : x ^ k.1 ∈ N ^ j := pow_le_pow_right' (Submodule.one_le.2 o) k.2.le (Submodule.pow_mem_pow _ m _)
  have mem (k : (σ → Fin j) × Fin j) : monomial (ex k.1) 1 * z ^ k.2.1 ∈ N ^ (j * (Fintype.card σ + 1)) := by
    rw [pow_mul, pow_succ, monomial_one_eq, Finsupp.prod_fintype _ _ (by simp), ← Finset.card_univ]
    refine Submodule.mul_mem_mul ?_ (pw (s (.inl rfl)) _)
    induction (Finset.univ : Finset σ) using Finset.induction with
    | empty => simpa using Submodule.one_le.1 le_rfl
    | insert i t n ih => rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, pow_succ']; exact Submodule.mul_mem_mul (pw (s (.inr ⟨i, rfl⟩)) (k.1 i)) ih
  have := Module.Finite.iff_fg.2 (g.pow (j * (Fintype.card σ + 1)))
  obtain ⟨c, e, k, n⟩ := (Fintype.not_linearIndependent_iff (R := K) (v := fun k => (⟨_, mem k⟩ : ↥(N ^ (j * (Fintype.card σ + 1)))))).1 fun h => by
    have := (Nat.cast_le.2 h.fintype_card_le_finrank).trans (b _ (mul_pos (Nat.cast_pos.1 pos) (Nat.succ_pos _)))
    simp [mul_pow] at this
    linarith [mul_lt_mul_of_pos_left l (pow_pos pos (Fintype.card σ))]
  obtain ⟨r, one, f, m⟩ := exists_retraction fr
  refine Set.mem_biUnion (x := fun i => r ((c k)⁻¹ * c i)) ⟨fun _ => f _, fun h => by simpa [n, one] using congrFun h k⟩ ?_
  have ev (c) : (P c).eval z = ∑ k, c k • (monomial (ex k.1) 1 * z ^ k.2.1) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← smul_mul_assoc, ← map_smul, smul_eq_mul, mul_one]
  refine (ev _).trans (MvPowerSeries.ext fun d => ?_)
  have t (i : (σ → Fin j) × Fin j) (x) := m x (coeff d (monomial (ex i.1) 1 * z ^ i.2.1)) (by rw [← coeff_map]; congr 1; simp [fix])
  simpa [Finset.mul_sum, ← mul_assoc, t] using congr(r ((c k)⁻¹ * coeff d ($e).1))

theorem mem_bounded {C} {x w : Germ σ σ K} {z} (e : x.comp w = .id) (a : w.map fr = w) (b : MvPowerSeries.map fr z = z) (s : Small C (insert z (Set.range x))) :
    w.pull z ∈ bounded σ fr C := by
  obtain ⟨N, o, s, g, l⟩ := s
  refine ⟨by rw [Germ.map_pull, a, b], N.map w.pull.toLinearMap, ⟨1, o, map_one w.pull⟩, ?_, g.map _, fun j z => le_trans ?_ (l j z)⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨z, s (.inl rfl), rfl⟩, ⟨_, s (.inr ⟨i, rfl⟩), congr($e i)⟩]
  · have := Module.Finite.iff_fg.2 (g.pow j)
    rw [← Submodule.map_pow]; exact Nat.cast_le.2 (Submodule.finrank_map_le ..)

include hq hf in
theorem exists_frequently [DecidableEq ι] {I : Type} [Finite I] (G : Law ι K) (ε : I → Germ ι ι K) (S : ℕ → Submodule K (MvPowerSeries ι K)) (C C₀ : ℝ) (C' : I → ℝ)
    (fG : G.add.map fr = G.add) (fε : ∀ k, (ε k).map fr = ε k) (fS : ∀ j, S j ≤ .span K {f ∈ S j | f.map fr = f})
    (coords : ∀ j i, ∃ f ∈ S j, constantCoeff f = 0 ∧ ∀ k, coeff (.single k 1) f = if i = k then 1 else 0) (small : ∀ j, Small C₀ (S j : Set (MvPowerSeries ι K)))
    (law : ∀ j, Small C (G.add.pull '' S j ∪ ((Germ.proj .inl).pull '' S j ∪ (Germ.proj .inr).pull '' S j)))
    (ends : ∀ j k, Small (C' k) ((ε k).pull '' S j ∪ S j)) :
    ∃ i, ∃ᶠ j in Filter.atTop, ∃ ψ : Germ ι ι K, IsUnit (jacobian ψ) ∧ G.IsHom G ψ ∧ (∀ k, (ε k).comp ψ = ψ.comp (ε k)) ∧ (S j).map ψ.pull.toLinearMap = S i := by
  obtain ⟨r, one, f, m⟩ := exists_retraction fr
  have c (j i) : ∃ f ∈ S j, f.map fr = f ∧ constantCoeff f = 0 ∧ ∀ k, coeff (.single k 1) f = if i = k then 1 else 0 := by
    obtain ⟨g, n, a, b⟩ := coords j i
    obtain ⟨N, c, v, e⟩ := Submodule.mem_span_set'.1 (fS j n)
    have t (d) : coeff d (∑ k, r (c k) • (v k).1) = r (coeff d g) := by
      have this (k x) := m x (coeff d (v k).1) congr(coeff d $((v k).2.2))
      simp [← e, this]
    refine ⟨∑ k, r (c k) • (v k).1, sum_mem fun k _ => Submodule.smul_mem _ _ (v k).2.1, by ext; rw [coeff_map, t, f], (t 0).trans (by simp [a]), fun k => ?_⟩
    rw [t, b]; split <;> simp [one]
  choose y mem fix z jac using c
  let x (j) : Germ ι ι K := ⟨y j, z j⟩
  have u (j) : IsUnit (jacobian (x j)) := (show jacobian (x j) = 1 from Matrix.ext (jac j)) ▸ isUnit_one
  have fw (j) : (x j).inv.map fr = (x j).inv := by rw [Germ.map_inv (u j), show (x j).map fr = x j from Germ.ext (fix j)]
  let sq (ψ : Germ ι ι K) : Germ (ι ⊕ ι) (ι ⊕ ι) K := .pair (ψ.comp (.proj .inl)) (ψ.comp (.proj .inr))
  have sqc (a b) : (sq a).comp (sq b) = sq (a.comp b) := by simp [sq, Germ.comp_assoc]
  have a (j i) : (sq (x j).inv).pull (G.add.pull (y j i)) ∈ bounded _ fr C :=
    mem_bounded (x := sq (x j)) (by rw [sqc, Germ.comp_inv (u j)]; ext1 i; cases i <;> simp [sq]) (by simp [sq, fw]) (by rw [Germ.map_pull, fG, fix]) <|
      (law j).mono <| by rintro _ (rfl | ⟨i | i, rfl⟩); exacts [.inl ⟨_, mem j i, rfl⟩, .inr (.inl ⟨_, mem j i, rfl⟩), .inr (.inr ⟨_, mem j i, rfl⟩)]
  have b (j k i) : (x j).inv.pull ((ε k).pull (y j i)) ∈ bounded _ fr (C' k) :=
    mem_bounded (Germ.comp_inv (u j)) (fw j) (by rw [Germ.map_pull, fε, fix]) <|
      (ends j k).mono <| by rintro _ (rfl | ⟨i, rfl⟩); exacts [.inl ⟨_, mem j i, rfl⟩, .inr (mem j i)]
  have c (j) : (x j).inv.pull '' {f ∈ S j | f.map fr = f} ∈ 𝒫 bounded _ fr C₀ := Set.image_subset_iff.2 fun f h =>
    mem_bounded (Germ.comp_inv (u j)) (fw j) h.2 ((small j).mono (Set.insert_subset h.1 (Set.range_subset_iff.2 (mem j))))
  have (σ : Type) [Fintype σ] (C) := (finite_bounded (σ := σ) hq hf C).to_subtype
  have := (finite_bounded (σ := ι) hq hf C₀).powerset.to_subtype
  obtain ⟨t, inf⟩ := Finite.exists_infinite_fiber fun j => (fun i => (⟨_, a j i⟩ : bounded _ fr C), fun k i => (⟨_, b j k i⟩ : bounded _ fr (C' k)),
    (⟨_, c j⟩ : 𝒫 bounded _ fr C₀))
  have inf := Set.infinite_coe_iff.1 inf
  obtain ⟨i, e⟩ := inf.nonempty
  refine ⟨i, (Nat.frequently_atTop_iff_infinite.2 inf).mono fun j h => ?_⟩
  have e := Eq.trans h e.symm
  have a : ((x j).comp G.add).comp (sq (x j).inv) = ((x i).comp G.add).comp (sq (x i).inv) := Germ.ext fun l => congr((($e).1 l).1)
  have b (k) : ((x j).comp (ε k)).comp (x j).inv = ((x i).comp (ε k)).comp (x i).inv := Germ.ext fun l => congr((($e).2.1 k l).1)
  have s (j) := (fS j).antisymm' (Submodule.span_le.2 fun _ => And.left)
  have c : (S j).map (x j).inv.pull.toLinearMap = (S i).map (x i).inv.pull.toLinearMap := by
    rw [← s j, ← s i, Submodule.map_span, Submodule.map_span]; exact congr(Submodule.span K ($e).2.2.1)
  have k {σ} (ψ : Germ σ ι K) : (x j).inv.comp ((x j).comp ψ) = ψ := by rw [← Germ.comp_assoc, Germ.inv_comp (u j), Germ.id_comp]
  refine ⟨(x j).inv.comp (x i), by rw [Germ.jacobian_comp]; exact (Germ.isUnit_inv (u j)).mul (u i), ?_, fun l => ?_, ?_⟩
  · have := congr((x j).inv.comp (($a).comp (sq (x i))))
    simp only [Germ.comp_assoc, k, sqc, Germ.inv_comp (u i), show sq .id = .id by ext1 i; cases i <;> simp [sq], Germ.comp_id] at this
    exact (Germ.comp_assoc ..).trans this.symm
  · simpa only [Germ.comp_assoc, k, Germ.inv_comp (u i), Germ.comp_id] using congr((x j).inv.comp (($(b l)).comp (x i)))
  · rw [show ((x j).inv.comp (x i)).pull.toLinearMap = (x i).pull.toLinearMap ∘ₗ (x j).inv.pull.toLinearMap from LinearMap.ext (Germ.comp_pull _ _),
      Submodule.map_comp, c, ← Submodule.map_comp]
    convert Submodule.map_id _; exact LinearMap.ext fun f => by simp [← Germ.comp_pull, Germ.inv_comp (u i)]

end SteinbergForms.Abelian.Tate
