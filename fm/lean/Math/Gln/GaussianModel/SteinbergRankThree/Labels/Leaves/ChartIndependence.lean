import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Pencil

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open Fintype (card)
open Maass.Adic (incl)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι V W : σ → Type} {a : Pencil P K}
  {R : Chart V} {R' : Chart W} {μ μ' : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ρ : ℕ} {θ C r : ℝ} {φ : Bop K → ℝ}

theorem SmallOn.of_entries {V' W' : σ → Type} {μ : ∀ i, (P → Cl) → Matrix (V i) (V' i) Cl} {ν : ∀ i, (P → Cl) → Matrix (W i) (W' i) Cl}
    (h : SmallOn ρ θ μ) (e : ∀ i f (p : Cl → Prop), p 0 → (∀ u v, p (μ i f u v)) → ∀ u v, p (ν i f u v)) : SmallOn ρ θ ν := fun 𝕜 =>
  let ⟨c, h⟩ := h 𝕜
  ⟨|c|, h.mono fun i h f a B p b => e i f (‖·‖ ≤ _) (by rw [norm_zero]; positivity) fun u v =>
    (h f a B p b u v).trans (by gcongr; exact le_abs_self c)⟩

theorem SmallOn.norm_le {m : P → ∀ i, Matrix (ι i) (ι i) Cl} (s : SmallOn ρ θ μ) (R) (h : IsAnalytic m) (p : 0 < r)
    (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖m z i u v‖ ≤ r ^ σ.N i) : ‖ordOp K R (actOn μ m)‖ ≤ r * (ℓ : ℝ) ^ (-θ) := by
  obtain ⟨𝕜, f⟩ := h.isFn
  obtain ⟨c, s⟩ := s 𝕜
  refine norm_ordOp_le_of_mul R (by positivity) c ?_
  filter_upwards [s, l] with i s l u v
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← mul_assoc]
  exact s _ (f _ _ _) _ (by positivity) (fun z m => l z m _ _) _ _

omit [Leaf P] in
theorem actOn_mul_mul [∀ i, Fintype (V i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (u : ∀ i, Matrix (W i) (V i) Cl)
    (v : ∀ i, Matrix (V i) (W i) Cl) (m : P → ∀ i, Matrix (ι i) (ι i) Cl) :
    actOn (fun i f => u i * μ i f * v i) m = fun i => u i ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) * actOn μ m i * v i ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) := by
  ext; simp [actOn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem norm_ordOp_submatrix_one [∀ i, DecidableEq (W i)] (R : Chart V) (e f : ∀ i, V i → W i) :
    ‖ordOp K R fun i => submatrix 1 (e i) (f i)‖ ≤ 1 :=
  norm_ordOp_le_one (C := 1) R (.of_forall fun _ _ _ => by simp only [submatrix_apply, Matrix.one_apply]; split <;> simp)

namespace Pencil

theorem Off.tens (o : a.Off R.sites) (o' : a.Off R'.sites) (d) : a.Off (R.tens R' d).sites :=
  ⟨Finset.disjoint_union_left.2 ⟨o.chart, o'.chart⟩, fun j => by simpa using (o.coef j).inter (o'.coef j)⟩

theorem op_of_not (o : ¬a.Off R.sites) (μ) : a.op R μ = 0 := by simp [op, o]

theorem Off.on_op {S} (k : a.Off S) (d : Disjoint R.sites S) (μ) : (a.op R μ).On (↑S)ᶜ := by
  unfold op; split
  · exact .sum fun j _ => (k.coef j).mul ((on_ordOp ..).mono
      (Finset.disjoint_coe.2 (Finset.disjoint_union_left.2 ⟨d, k.chart.symm⟩)).subset_compl_right)
  · simp

theorem op_add (h : Acts μ := by acts) (k : Acts μ' := by acts) : (a.op R fun i f => μ i f + μ' i f) = a.op R μ + a.op R μ' := by
  unfold op; split
  · simp only [← Finset.sum_add_distrib, ← mul_add, ← ordOp_add _ (h.ordinary (a.analytic _)) (k.ordinary (a.analytic _))]; rfl
  · simp

theorem op_sub (h : Acts μ := by acts) (k : Acts μ' := by acts) : (a.op R fun i f => μ i f - μ' i f) = a.op R μ - a.op R μ' := by
  rw [eq_sub_iff_add_eq, ← op_add (h.sub k) k]; simp

@[simp] theorem op_zero : a.op R (fun _ _ => 0) = 0 := by simpa using op_sub (a := a) (R := R) .zero .zero

theorem op_sum {α : Type} (s : Finset α) {μ : α → ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} (h : ∀ x, Acts (μ x)) :
    (a.op R fun i f => ∑ x ∈ s, μ x i f) = ∑ x ∈ s, a.op R (μ x) := by
  induction s using Finset.cons_induction with
  | empty => exact op_zero
  | cons x s _ k => simp only [Finset.sum_cons, op_add (h x) (.sum h), k]

theorem norm_op_le_mul (p : 0 ≤ C) (s : SmallOn ρ θ μ) (R)
    (n : ∀ j, ∃ r > (0 : ℝ), ‖a.coef j‖ * r ≤ C ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖a.mat j z i u v‖ ≤ r ^ σ.N i) :
    ‖a.op R μ‖ ≤ C * (ℓ : ℝ) ^ (-θ) := by
  unfold op; split
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    obtain ⟨r, p, l, h⟩ := n j
    grw [norm_mul_le, s.norm_le _ (a.analytic j) p h, ← mul_assoc, l]
  · rw [norm_zero]; positivity

theorem norm_op_le (n : a.IsIntegral ρ) (s : SmallOn ρ θ μ) (R) : ‖a.op R μ‖ ≤ (ℓ : ℝ) ^ (-θ) :=
  (norm_op_le_mul zero_le_one s R n).trans (one_mul _).le

variable (a) in
theorem exists_norm_op_le (ρ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {V : σ → Type} (R : Chart V) (μ θ), SmallOn ρ θ μ → ‖a.op R μ‖ ≤ (ℓ : ℝ) ^ (c - θ) := by
  have p : (1 : ℝ) < ℓ := mod_cast one_lt_ell
  choose C h using fun j => (a.analytic j).bounded ρ
  obtain ⟨c, l⟩ := (eventually_all.2 fun j => (tendsto_pow_atTop_atTop_of_one_lt p).eventually_ge_atTop (‖a.coef j‖ * Real.exp (C j))).exists
  refine ⟨c, by simp, fun R μ θ s => ?_⟩
  rw [sub_eq_add_neg, Real.rpow_add (one_pos.trans p), Real.rpow_natCast]
  exact norm_op_le_mul (by positivity) s R fun j => ⟨_, Real.exp_pos _, l j, by simpa only [← Real.exp_nat_mul, mul_comm] using h j⟩

theorem op_kronecker_left {u : ∀ i, Matrix (W i) (W i) Cl} (o : a.Off R.sites) (o' : a.Off R'.sites) (d) (k : Ordinary u) (h : Acts μ) :
    (a.op (R'.tens R d) fun i f => u i ⊗ₖ μ i f) = ordOp K R' u * a.op R μ := by
  rw [op_eq o, op_eq (o'.tens o d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have c : Disjoint R'.sites (R.tens a.chart o.chart).sites := Finset.disjoint_union_right.2 ⟨d, o'.chart⟩
  rw [← ((o'.coef j).commute_ordOp R' disjoint_compl_left u).left_comm,
    ← ordOp_kronecker R' (R.tens a.chart o.chart) c k (h.ordinary (a.analytic j)),
    ← ordOp_tens_assoc R' R a.chart d (o'.tens o d).chart]
  rfl

theorem op_kronecker {u : ∀ i, Matrix (W i) (W i) Cl} (o : a.Off R.sites) (o' : a.Off R'.sites) (d) (k : Ordinary u) (h : Acts μ) :
    (a.op (R.tens R' d) fun i f => μ i f ⊗ₖ u i) = ordOp K R' u * a.op R μ := by
  rw [← ((o'.on_op d μ).commute_ordOp R' disjoint_compl_left u).eq, op_eq o, op_eq (o.tens o' d), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← ordOp_tens_comm R a.chart, ← ordOp_tens_comm (R.tens R' d) a.chart,
    ← ordOp_kronecker (a.chart.tens R _) R' (Finset.disjoint_union_left.2 ⟨o'.chart.symm, d⟩) ((h.ordinary (a.analytic j)).submatrix _ _) k,
    ← ordOp_tens_assoc a.chart R R' o.chart.symm (Finset.disjoint_union_left.2 ⟨o'.chart.symm, d⟩)]
  rfl

variable [∀ i, Fintype (V i)] {u v : ∀ i, Matrix (V i) (V i) Cl}

theorem op_mul (ou : Ordinary u := by fun_prop) (ov : Ordinary v := by fun_prop) (h : Acts μ := by acts) :
    (a.op R fun i f => u i * μ i f * v i) = ordOp K R u * a.op R μ * ordOp K R v := by
  unfold op; split
  next o =>
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h.ordinary (a.analytic j)
    rw [actOn_mul_mul, ordOp_mul _ ((ou.kronecker .one).mul this) (ov.kronecker .one), ordOp_mul _ (ou.kronecker .one) this,
      ordOp_kronecker_one a.chart_one _ ou, ordOp_kronecker_one a.chart_one _ ov,
      ← ((o.coef j).commute_ordOp R disjoint_compl_left u).left_comm, ← mul_assoc]
  next => simp

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

theorem op_mul_left (ou : Ordinary u := by fun_prop) (h : Acts μ := by acts) : (a.op R fun i f => u i * μ i f) = ordOp K R u * a.op R μ := by
  have k := op_mul (a := a) (R := R) .one .one h
  simp only [one_mul, mul_one] at k
  have e : a.op R μ * ordOp K R (fun _ => 1) = a.op R μ := by rw [k, mul_assoc, ordOp_one_mul]
  simpa only [mul_one, mul_assoc, e] using op_mul (a := a) (R := R) ou .one h

theorem op_mul_right (ov : Ordinary v := by fun_prop) (h : Acts μ := by acts) : (a.op R fun i f => μ i f * v i) = a.op R μ * ordOp K R v := by
  simpa only [← op_mul_left .one h, one_mul] using op_mul (a := a) (R := R) .one ov h

omit [∀ i, DecidableEq (V i)] in
theorem op_comap (o : a.Off R'.sites) (e : ∀ i, V i ↪ W i) (h : Acts μ := by acts) :
    a.op (R'.comap e) μ = a.op R' fun i f => incl Cl (e i) * μ i f * (incl Cl (e i))ᵀ := by
  rw [op_eq o, op_eq (R := R'.comap e) o]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have k i : incl Cl ((e i).prodMap (.refl (a.Basis i))) = incl Cl (e i) ⊗ₖ (1 : Matrix (a.Basis i) (a.Basis i) Cl) := by
    ext; simp only [incl, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]; aesop
  refine (ordOp_comap (R'.tens a.chart o.chart) (fun i => (e i).prodMap (.refl _)) (h.ordinary (a.analytic j))).trans ?_
  rw [actOn_mul_mul]; simp only [k, ← kroneckerMap_transpose, transpose_one]

theorem size_op_le {R' : Chart V} (s : Bop.IsSize φ) (o : a.Off R.sites) (o' : a.Off R'.sites) (d : Disjoint R.sites R'.sites) (h : Acts μ) :
    (ordOp K R fun _ => 1).rank * φ (a.op R' μ) ≤ (ordOp K R' fun _ => 1).rank * φ (a.op R μ) := by
  have n (R : Chart V) : ‖ordOp K R fun _ => 1‖ ≤ 1 := norm_ordOp_submatrix_one R (fun _ => id) fun _ => id
  rw [← s.idem_mul (n R) (by simp) (on_ordOp ..) (o.on_op d.symm μ), ← s.idem_mul (n R') (by simp) (on_ordOp ..) (o'.on_op d μ),
    ← op_kronecker_left o' o d .one h, ← op_kronecker o o' d .one h]
  refine le_of_eq_of_le ?_ (s.mul_le _ (norm_ordOp_submatrix_one (R.tens R' d) (fun _ => Prod.swap) fun _ => id)
    (norm_ordOp_submatrix_one (R.tens R' d) (fun _ => id) fun _ => Prod.swap))
  rw [← op_mul]
  congr 2; ext
  simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply (n := V _ × V _)]
  simp [mul_comm]; exact .inl rfl

variable [HasChart V]

theorem size_op (s : Bop.IsSize φ) (o : a.Off R.sites) (h : Acts μ) : φ (a.op R μ) = (ordOp K R fun _ => 1).rank * ⨆ R, φ (a.op R μ) := by
  have k {R R' : Chart V} (o : a.Off R.sites) (o' : a.Off R'.sites) (d : Disjoint (R.sites : Set Site) R'.sites) (e : ordMap K R' (fun _ => 1) = 1) :
      φ (a.op R μ) = (ordOp K R fun _ => 1).rank * φ (a.op R' μ) := by
    rw [Finset.disjoint_coe] at d
    simpa [ordOp_eq_one.2 e] using (size_op_le s o' o d.symm h).antisymm (size_op_le s o o' d h)
  obtain ⟨R₀, o₀, -, e₀⟩ := a.exists_chart V Set.countable_empty
  have k {R : Chart V} (o : a.Off R.sites) : φ (a.op R μ) = (ordOp K R fun _ => 1).rank * φ (a.op R₀ μ) := by
    obtain ⟨R', o', d, e⟩ := a.exists_chart V (R.sites.countable_toSet.union R₀.sites.countable_toSet)
    rw [Set.disjoint_union_left] at d
    simp [k o o' d.1 e, k o₀ o' d.2 e, ordOp_eq_one.2 e₀]
  have l (R : Chart V) : φ (a.op R μ) ≤ φ (a.op R₀ μ) := by
    by_cases o : a.Off R.sites
    · exact (k o).trans_le (mul_le_of_le_one_left (s.nonneg _) (Bop.rank_le_one _))
    · rw [op_of_not o, s.zero]; exact s.nonneg _
  have : Nonempty (Chart V) := ⟨R⟩
  rw [k o, (ciSup_le l).antisymm (le_ciSup ⟨_, Set.forall_mem_range.2 l⟩ R₀)]

theorem len_op (o : a.Off R.sites) (e : ordMap K R (fun _ => 1) = 1) (θ) (h : Acts μ := by acts) : (a.op R μ).len θ = a.len μ θ := by
  simpa [ordOp_eq_one.2 e, Pencil.len] using size_op (Bop.isSize_len θ) o h

theorem rank_op (o : a.Off R.sites) (e : ordMap K R (fun _ => 1) = 1) (h : Acts μ := by acts) : (a.op R μ).rank = a.rank μ := by
  simpa [ordOp_eq_one.2 e, Pencil.rank] using size_op Bop.isSize_rank o h

end Pencil
end SteinbergRankThree
