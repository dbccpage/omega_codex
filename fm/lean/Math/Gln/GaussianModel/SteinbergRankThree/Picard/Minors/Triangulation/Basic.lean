import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.BuildingPowers

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology
open scoped Pointwise

variable [Datum] {ι ι' κ κ' : Type} {v : κ' → Corner ι} {x : κ → Pt ι} {p : Pt ι → Prop} {f : Pt ι → ℝ}

@[simp] theorem type_smul_vertex (γ : Γ) (u : Vertex) : type (γ • u) = type u := by
  rw [smul_vertex, type_smul, show (unitMat γ).1.det = 1 from (Γ.toSL γ).2]; simp

theorem pos_surjective : Surjective pos := fun x => x.out.imp fun _ e => Pos.ext e.symm

theorem smul_pos_eq (γ : Γ) (z) : γ • pos z = pos (unitMat γ • z) := by
  ext u; rw [Pos.smul_val, pos_val, pos_val, ← hat_smul (unitMat γ), ← smul_vertex, smul_inv_smul]

theorem exists_rat_logb (r : Half.Cl) : ∃ q : ℚ, Real.logb ℓ ‖r‖ = q := by
  rcases eq_or_ne r 0 with rfl | n
  · exact ⟨0, by simp⟩
  have c := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) r) n
  refine ⟨1 / (minpoly ℚ_[ℓ] r).natDegree * -((minpoly ℚ_[ℓ] r).coeff 0).valuation, ?_⟩
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, Real.logb_rpow_eq_mul_logb_of_pos (norm_pos_iff.2 c), logb_padic c]
  simp

namespace Pos

theorem nonneg (x : Pos) (u) : 0 ≤ x u := by obtain ⟨z, rfl⟩ := pos_surjective x; exact hat_nonneg ..

theorem le_one (x : Pos) (u) : x u ≤ 1 := by obtain ⟨z, rfl⟩ := pos_surjective x; exact hat_le_one ..

theorem pos_iff {x : Pos} {u} : 0 < x u ↔ x u ≠ 0 := (x.nonneg u).lt_iff_ne'

theorem isSimplex (x : Pos) : IsSimplex (support x) := by
  obtain ⟨z, rfl⟩ := pos_surjective x; exact isSimplex_iff_hat.2 ⟨z, fun _ => hat_ne_zero_iff.1⟩

theorem finite (x : Pos) : (support x).Finite := let ⟨_, h⟩ := x.isSimplex; (Set.finite_range _).subset h

theorem sum (x : Pos) : ∑ᶠ u, x u = 1 := by obtain ⟨z, rfl⟩ := pos_surjective x; simpa [affine] using affine_const 1 z

theorem exists_ne (x : Pos) : ∃ u, x u ≠ 0 := by by_contra! h; simpa [h] using x.sum

theorem near (x : Pos) {u w} (a : x u ≠ 0) (b : x w ≠ 0) : IsSimplex {u, w} := x.isSimplex.mono (Set.pair_subset a b)

theorem exists_rat (x : Pos) (u) : ∃ q : ℚ, x u = q := by
  obtain ⟨z, rfl⟩ := pos_surjective x
  obtain ⟨s, m⟩ := exists_inv_smul_mem z
  by_cases n : hat u z = 0
  · exact ⟨0, by simpa⟩
  obtain ⟨k, rfl⟩ := support_hat_subset m n
  choose q e using exists_rat_logb
  rw [pos_val, hat_corner_eq, hat_corner m, e, e]
  generalize q _ = a; generalize q _ = b
  exact ⟨![1 + a, b - a, -b] k, by fin_cases k <;> simp⟩

theorem finsum_eq (x : Pos) {S : Finset Vertex} (h : ∀ u, x u ≠ 0 → u ∈ S) (m : Vertex → ℝ) : ∑ᶠ u, m u * x u = ∑ u ∈ S, m u * x u :=
  finsum_eq_sum_of_support_subset _ fun u n => h u (right_ne_zero_of_mul n)

theorem exists_eq {c : Vertex → ℝ} (p : ∀ u, 0 ≤ c u) (r : ∀ u, ∃ q : ℚ, c u = q) (s : IsSimplex (support c)) (e : ∑ᶠ u, c u = 1) :
    ∃ x : Pos, ∀ u, x u = c u := by
  obtain ⟨s, h⟩ := s
  choose q r using r
  have k {c : Vertex → ℝ} (h : support c ⊆ Set.range (corner s)) : ∑ᶠ u, c u = ∑ k, c (corner s k) := by
    rw [finsum_eq_sum_of_support_subset c (s := .image (corner s) .univ) (by simpa using h), Finset.sum_image (corner_injective s).injOn]
  rw [k h] at e
  obtain ⟨z, a⟩ := exists_hat_eq s (a := fun k => q (corner s k)) (fun k => by simpa [r] using p (corner s k)) (by simp only [r] at e; exact_mod_cast e)
  simp only [← r] at a
  refine ⟨pos z, fun u => ?_⟩
  by_cases m : u ∈ Set.range (corner s)
  · obtain ⟨k, rfl⟩ := m; exact a k
  have l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁ := insert u (.image (corner s) .univ)) (s₂ := (pos z).finite.toFinset))
    fun u _ _ => (pos z).nonneg u
  rw [Finset.sum_insert (by simpa using m), Finset.sum_image (corner_injective s).injOn, ← finsum_eq_sum_of_support_subset (pos z) (by simp +contextual), Pos.sum] at l
  rw [notMem_support.1 fun n => m (h n)]
  exact le_antisymm (by simpa [a, e] using l) (nonneg ..)

@[simp] theorem log_pos (z a) : (pos z).log a = Real.logb ℓ ‖z.form a‖ := affine_form a z

end Pos

theorem exists_lead : ∃ f : Pos → Vertex, (∀ x : Pos, 0 < x (f x)) ∧ ∀ (γ : Γ) x, f (γ • x) = γ • f x := by
  choose f a b using fun x : Pos => Classical.epsilon_spec (p := fun t => ∃ u, x u ≠ 0 ∧ type u = t) (let ⟨u, h⟩ := x.exists_ne; ⟨_, u, h, rfl⟩)
  refine ⟨f, fun x => Pos.pos_iff.2 (a x), fun γ x => (γ • x).isSimplex.injOn_type (a _) (by simpa using a x) ?_⟩
  rw [type_smul_vertex, b, b]
  congr! 2
  rw [(MulAction.surjective γ).exists]; simp

def lead (x : Pt ι) : Corner ι := fun i => exists_lead.choose (x i)

theorem sees_lead (x : Pt ι) : (lead x).Sees x := fun _ => exists_lead.choose_spec.1 _

@[simp] theorem lead_smul (γ : ι → Γ) (x : Pt ι) : lead (γ • x) = γ • lead x := funext fun _ => exists_lead.choose_spec.2 ..

theorem Corner.pt_val (v : Corner ι) (i u) : v.pt i u = if u = v i then 1 else 0 := hat_pt ..

@[simp] theorem Corner.pt_smul (γ : ι → Γ) (v : Corner ι) : (γ • v).pt = γ • v.pt := by ext; simp [pt_val, inv_smul_eq_iff]

@[simp] theorem together_smul (γ : ι → Γ) : Together (γ • v) (γ • x) ↔ Together v x := forall_congr' fun i => by
  refine .trans (iff_of_eq (congrArg _ (Set.ext ((MulAction.surjective (γ i)).forall.2 fun u => ?_)))) (isSimplex_smul (unitMat (γ i)))
  refine .trans ?_ Set.smul_mem_smul_set_iff.symm
  simp

theorem finite_near {F : Set Vertex} (h : F.Finite) : {w | ∃ u ∈ F, IsSimplex {u, w}}.Finite :=
  (h.biUnion fun u _ => finite_star u).subset fun _ => by simp

theorem log_mem_affines (i : ι) (a) : (fun z : Pt ι => (z i).log a) ∈ affines ι := by
  rcases eq_or_ne a 0 with rfl | n
  · convert (affines ι).zero_mem; simp [Pos.log]
  · exact Submodule.subset_span ⟨i, a, n, rfl⟩

theorem const_mem_affines [Nonempty ι] (c : ℝ) : (fun _ => c) ∈ affines ι := by
  convert (affines ι).smul_mem (-c) (log_mem_affines (Classical.arbitrary ι) ((ℓ : ℚ_[ℓ]) • Pi.single 2 1)) with x
  obtain ⟨z, e⟩ := pos_surjective (x (Classical.arbitrary ι))
  simp [← e, norm_smul]

theorem smul_mem_affines (h : f ∈ affines ι) (γ : ι → Γ) : (fun z => f (γ • z)) ∈ affines ι := by
  refine (Submodule.span_le (p := (affines ι).comap (.funLeft ℝ ℝ (γ • ·)))).2 ?_ h
  rintro _ ⟨i, a, n, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  convert sub_mem (log_mem_affines i (Matrix.vecMul a (unitMat (γ i)).1)) (log_mem_affines i ((unitMat (γ i)).1 2))
  ext x
  obtain ⟨z, e⟩ := pos_surjective (x i)
  have n := (Hs.form_eq_zero (z := unitMat (γ i) • z)).not.2 n
  rw [Hs.form_smul, inv_mul_eq_div, div_eq_zero_iff, not_or] at n
  simp only [LinearMap.funLeft_apply, Pi.smul_apply', Pi.sub_apply, ← e, smul_pos_eq, Pos.log_pos, Hs.form_smul, inv_mul_eq_div, norm_div]
  exact Real.logb_div (norm_ne_zero_iff.2 n.1) (norm_ne_zero_iff.2 n.2)

theorem comp_mem_affines (h : f ∈ affines ι) (e : ι → ι') : (fun z => f (z ∘ e)) ∈ affines ι' :=
  (Submodule.span_le (p := (affines ι').comap (.funLeft ℝ ℝ (· ∘ e)))).2 (by rintro _ ⟨i, a, -, rfl⟩; exact log_mem_affines (e i) a) h

theorem isClosed_affineOn [Finite ι] (v : Corner ι) (h : ∀ x, p x → Together ![v] ![x]) : IsClosed {f | AffineOn p f} := by
  let R := LinearMap.funLeft ℝ ℝ (Subtype.val (p := p))
  let V := Submodule.span ℝ (Set.range fun (s : Σ i, (finite_star (v i)).toFinset) (x : Subtype p) => x.1 s.1 s.2)
  have : FiniteDimensional ℝ V := .span_of_finite _ (Set.finite_range _)
  have : FiniteDimensional ℝ ((affines ι).map R) := Submodule.finiteDimensional_of_le (S₂ := V) <| (Submodule.map_span_le ..).2 <| by
    rintro _ ⟨i, a, -, rfl⟩
    convert V.sum_mem fun u m => V.smul_mem (Real.logb ℓ ‖(Vertex.pt u).form a‖) (x := fun x => x.1 i u) (Submodule.subset_span ⟨⟨i, u, m⟩, rfl⟩)
    ext x
    rw [Finset.sum_apply]
    exact (x.1 i).finsum_eq (fun u n => (Set.Finite.mem_toFinset _).2 ((h x x.2 i).mono (by simp [Set.pair_subset_iff, n]))) _
  convert ((affines ι).map R).closed_of_finiteDimensional.preimage (f := R) (continuous_pi fun _ => continuous_apply _)
  ext f
  simp [AffineOn, R, funext_iff, eq_comm]

namespace Mesh

variable (M : Mesh ι) {y z : Pt ι}

theorem finite_support (z) : (support (M.hat · z)).Finite := (M.finite (lead z)).subset fun _ h => ⟨z, sees_lead z, h⟩

def cell (z : Pt ι) : Finset (Pt ι) := (M.finite_support z).toFinset

@[simp] theorem mem_cell : y ∈ M.cell z ↔ M.hat y z ≠ 0 := Set.Finite.mem_toFinset _

theorem finsum_eq {S : Finset (Pt ι)} (h : ∀ x, M.hat x z ≠ 0 → x ∈ S) (f : Pt ι → ℝ) : ∑ᶠ x, M.hat x z * f x = ∑ x ∈ S, M.hat x z * f x :=
  finsum_eq_sum_of_support_subset _ fun x n => h x (left_ne_zero_of_mul n)

theorem finsum_cell (z) (f : Pt ι → ℝ) : ∑ᶠ x, M.hat x z * f x = ∑ x ∈ M.cell z, M.hat x z * f x := M.finsum_eq (by simp) f

theorem hat_mul_le (y z i u) : M.hat y z * y i u ≤ z i u := M.coord z i u ▸
  single_le_finsum (f := fun x => M.hat x z * x i u) y ((M.finite_support z).subset fun _ => left_ne_zero_of_mul) fun _ => mul_nonneg (M.nonneg ..) (Pos.nonneg ..)

theorem pos_of_hat (h : M.hat y z ≠ 0) {i u} (n : y i u ≠ 0) : 0 < z i u :=
  (mul_pos ((M.nonneg y z).lt_of_ne' h) (Pos.pos_iff.2 n)).trans_le (M.hat_mul_le ..)

end Mesh

end SteinbergRankThree.Picard.Minors
