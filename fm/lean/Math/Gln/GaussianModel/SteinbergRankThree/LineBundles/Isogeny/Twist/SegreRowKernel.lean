import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRankOne
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Interiors
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles Filter Submodule
open scoped ENNReal
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

variable (K) in
theorem exists_diffuse [AdicField σ K] {S : Set Site} (c : S.Countable) : ∃ (t : Bop K) (U : Set Site), U.Finite ∧ Disjoint S U ∧ IsDiffuse t U := by
  obtain ⟨R, d, o⟩ := exists_chart_one (K := K) (ι := fun i => Fin (σ.N i + 1)) (by simpa using Scale.Poly.N.add (.const 1))
    (.of_forall fun _ => ⟨0⟩) c
  let t (i) : Matrix (Fin (σ.N i + 1)) _ Cl := .diagonal fun k => k.1
  let g (e : ∀ i, Fin (σ.N i + 1)) (i) : Matrix (Fin (σ.N i + 1)) (Fin (σ.N i + 1)) Cl := .of fun u v => if v = u + e i then 1 else 0
  have T : Ordinary t := .of_int ⊥ fun i u v => by simp [t, Matrix.diagonal_apply, ite_mem]
  have G (e) : Ordinary (g e) := .of_int ⊥ fun i u v => by simp [g, ite_mem]
  have e : ordOp K R (g fun _ => 1) * ordOp K R (g fun _ => -1) = 1 := by
    rw [← ordOp_mul R (G _) (G _), ← ordOp_eq_one.2 o]; congr 1; ext i u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (u + 1)] <;> simp +contextual [g, Matrix.one_apply, eq_comm (a := v)]
  refine ⟨ordOp K R t, R.sites, R.sites.finite_toSet, d, on_ordOp .., norm_ordOp_le_one R (C := 1) (.of_forall fun i u v => ?_),
    ⟨_, _, e, mul_eq_one_comm.1 e⟩, on_ordOp .., norm_ordOp_le_one R (C := 1) (.of_forall fun i u v => ?_), ?_⟩
  · by_cases h : u = v <;> simp [t, h, IsUltrametricDist.norm_natCast_le_one]
  · by_cases h : v = u + 1 <;> simp [g, h]
  have G := G fun _ => 1
  dsimp only
  rw [add_mul, one_mul, ← ordOp_mul R, ← ordOp_mul R, ← ordOp_add R, ← sub_eq_zero, ← ordOp_sub R, ← Bop.rank_eq_zero]
  refine le_antisymm ((rank_ordOp_le ..).trans (ordRank_le_of_rank (.of_forall fun _ => ⟨0⟩) fun s p => ?_)) (Bop.rank_nonneg _)
  filter_upwards [(σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1] with i l
  rw [show g (fun _ => 1) i * t i - (t i * g (fun _ => 1) i + g (fun _ => 1) i) = .vecMulVec (Pi.single (.last _) 1) (Pi.single 0 (-(σ.N i + 1))) by
    ext u v
    obtain ⟨u, rfl⟩ | rfl := u.eq_castSucc_or_eq_last
    · by_cases h : v = u.succ <;> simp [t, g, h, Matrix.vecMulVec_apply]
    · by_cases h : v = 0 <;> simp [t, g, h, Matrix.vecMulVec_apply]]
  grw [Matrix.rank_vecMulVec_le]; simp; linarith

variable {A V G : Type*} [CommRing A] [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [Module A V] [AddCommMonoid G] {T : G → Submodule (UnitBallSubring₆ K) V}
  {m : Matrix (Fin 2) (Fin 2) A} {μ a : G} {s : V}

theorem disjoint_span_of_disjoint_integral_submodules {M N : Submodule (UnitBallSubring₆ K) V} (h : Disjoint M N) : Disjoint (span (Bop K)ᵐᵒᵖ (M : Set V)) (span _ N) := by
  simp only [disjoint_def, mem_span_iff_deep]
  rintro x ⟨s, m⟩ ⟨t, n⟩
  simpa [h.eq_bot] using (deep_inf (min s t) M N).ge ⟨deep_mono inf_le_left le_rfl m, deep_mono inf_le_right le_rfl n⟩

theorem IsRankOne.eq_zero (h : IsRankOne T m μ) (o : s ∈ T a) (z : ∀ i k, m i k • s = 0) : s = 0 := by
  obtain ⟨X, Y, d, e, _, p, q, -, g⟩ := h.gen
  have k (i j) : X i • Y j • s = 0 := by
    obtain ⟨c, -, e⟩ := g i j
    rw [← mul_smul, ← e]; simp [add_smul, mul_smul, z]
  replace k (j) := p.isPencil.inj _ _ (q.deg j o) (k ..) (k ..)
  exact q.isPencil.inj a s o (k 0) (k 1)

theorem IsRankOne.no_kernel [AdicField σ K] [SMulCommClass A (UnitBallSubring₆ K) V] (h : IsRankOne T m μ) {t : A} (k : HasDeg T t 0) (g : V →ₗ[(Bop K)ᵐᵒᵖ] V)
    (inj : ∀ s, g s = 0 → s = 0) (l : ∀ s ∈ T a, g s ∈ T a) (c : ∀ i k s, g (m i k • s) = m i k • g s) (e : ∀ s, g (t • s) = (t + 1) • g s)
    (full : Lam.Full (⊥ : Submodule (Bop K)ᵐᵒᵖ V)) (fin : dim (span (Bop K)ᵐᵒᵖ (T a : Set V)) ≠ ⊤) (o : s ∈ T a)
    (z : ∀ k, (m 0 k + t * m 1 k) • s = 0) : s = 0 := by
  obtain ⟨C, mem⟩ : ∃ C : ℕ → G → Submodule (UnitBallSubring₆ K) V, ∀ {n a s}, s ∈ C n a ↔ s ∈ T a ∧ ∀ k, (m 0 k + (t + n) * m 1 k) • s = 0 :=
    ⟨fun n a => T a ⊓ ⨅ k, LinearMap.ker (DistribSMul.toLinearMap _ V (m 0 k + (t + n) * m 1 k)), by simp⟩
  have deg {f : A} {d} (h : HasDeg T f d) (n) : HasDeg (C n) f d := fun a s o => mem.2 ⟨h (mem.1 o).1, fun k => by rw [smul_comm, (mem.1 o).2, smul_zero]⟩
  have mono : Monotone fun n => dim (span (Bop K)ᵐᵒᵖ (C n a : Set V)) := monotone_nat_of_le_succ fun n => by
    rw [← dim_map_eq (f := g) fun s _ => inj s, map_span]
    refine dim_mono (span_mono (Set.image_subset_iff.2 fun s o => mem.2 ⟨l s (mem.1 o).1, fun k => ?_⟩))
    have := congr(g $((mem.1 o).2 k))
    simp only [add_smul, mul_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul, c, e, map_zero] at this
    linear_combination (norm := module) this
  have key (N : ℕ) : ∃ U ≤ T, (∀ (f : A) d, HasDeg T f d → HasDeg U f d) ∧ (∀ n ≥ N, ∀ a, ∀ s ∈ U a, s ∈ C n a → s = 0) ∧
      N * dim (span (Bop K)ᵐᵒᵖ (C 0 a : Set V)) ≤ dim (span (Bop K)ᵐᵒᵖ (U a : Set V)) := by
    induction N with
    | zero => exact ⟨⊥, by simp [HasDeg]⟩
    | succ N i =>
      obtain ⟨U, l, d, z, i⟩ := i
      refine ⟨U ⊔ C N, sup_le l fun _ _ o => (mem.1 o).1, fun f _ h a s o => ?_, fun n p a s o q => ?_, ?_⟩
      · obtain ⟨u, p, v, q, rfl⟩ := mem_sup.1 o
        rw [smul_add]; exact add_mem_sup (d _ _ h p) (deg h N q)
      · have w (j) : (m 0 j + (t + N) * m 1 j) • s = 0 := by
          obtain ⟨u, r, v, o, e⟩ := mem_sup.1 o
          have f := (h.deg 0 j).add ((k.add (g := (N : A)) fun _ _ o => by simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem o N).const_mul (h.deg 1 j))
          exact z n (by omega) _ _ (by rw [← e, smul_add, (mem.1 o).2, add_zero]; exact d _ _ f r) (deg f n q)
        have b (j) : m 1 j • s = 0 := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le p
          refine ((algebraMap Cl (Bop K)ᵐᵒᵖ).isUnit_map (.mk0 _ (Nat.cast_ne_zero.2 r.succ_ne_zero))).smul_eq_zero.1 ?_
          rw [map_natCast, Nat.cast_smul_eq_nsmul]; linear_combination (norm := module) (mem.1 q).2 j - w j
        exact h.eq_zero (mem.1 q).1 (Fin.forall_fin_two.2 ⟨fun j => by simpa [add_smul, mul_smul, b] using w j, b⟩)
      · rw [Nat.cast_succ, add_mul, one_mul]
        refine (add_le_add i (mono N.zero_le)).trans ?_
        rw [← dim_sup_of_disjoint (disjoint_span_of_disjoint_integral_submodules (disjoint_def.2 (z N le_rfl a)))]
        exact dim_mono (sup_le (span_mono fun _ => mem_sup_left) (span_mono fun _ => mem_sup_right))
  have : dim (span (Bop K)ᵐᵒᵖ (C 0 a : Set V)) = 0 := by_contra fun n =>
    let ⟨N, p⟩ := ENNReal.exists_nat_mul_gt n fin
    let ⟨U, l, _, _, q⟩ := key N
    p.not_ge (q.trans (dim_mono (span_mono (l a))))
  exact full.le_of_dim_le (A := span _ (C 0 a)) (by simp [this]) (by simp [this]) (subset_span (mem.2 ⟨o, by simpa using z⟩))

end SteinbergRankThree.Isogeny
