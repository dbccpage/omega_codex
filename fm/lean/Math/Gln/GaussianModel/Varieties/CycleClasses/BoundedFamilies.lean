import Gln.GaussianModel.Varieties.CycleClasses.Ring

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Class

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {X : Variety Qbar} {S : Blocks} [e : Embedded X S] (γ : Germs F R) {g : ℕ → S.ι → ℤ} {a : S.ι → ℝ}

private theorem dim_le : X.dim ≤ S.dim := ciSup_le' e.smooth.2.dim_le

theorem limCl_ω (j) : γ.LimCl (fun i => ClassSpace.logLine (e.degree (Pi.single j (S.units (γ.n i : ℤ) j)))) (Λ.ω X γ j) := BoundedCl.lim <| by
  obtain ⟨C, C0, l⟩ := Class.exists_norm_twist_le R X 1 1
  have := ((BoundedCl.one (γ := γ)).of_le C0.le fun i => l _ _ (generated_unit X (Pi.single j (S.units (γ.n i) j)))
    (by rw [one_smul]; exact generated_sub fun k => by by_cases h : k = j <;> simp [h]) 1).lim
  refine (LimCl.sum (.range S.dim) fun k _ => ((LimCl.one.sub this).pow (k + 1)).const_smul (k + 1 : ℝ)⁻¹).neg.bounded.congr fun i => ?_
  have k (g) (n : ℕ) : ((1 - ClassSpace.twist g) ^ n : ClassSpace X R →L[ℝ] _) 1 = (1 - ClassSpace.twist g 1) ^ n := by
    induction n with
    | zero => simp
    | succ n h => rw [pow_succ', pow_succ', ← h, sub_mul (1 : ClassSpace X R), ← ClassSpace.twist_eq_mul]; simp
  rw [show e.degree (Pi.single j (S.units (γ.n i : ℤ) j)) = e.unit (Pi.single j (S.units (γ.n i) j)) from congrArg _ (funext <| by simp [Pi.single_apply]),
    ClassSpace.logLine, ClassSpace.chern_eq_sum _ dim_le]
  simp [k]

theorem limCl_logLine (h : ∀ j, Tendsto (fun i => g i j / S.units (γ.n i : ℝ) j) γ.filter (𝓝 (a j))) :
    γ.LimCl (fun i => ClassSpace.logLine (e.degree (g i))) (∑ j, a j • Λ.ω X γ j) := by
  refine (LimCl.sum _ fun j _ => (γ.limCl_ω j).smul (h j)).congr fun i => ?_
  let L := (AddMonoidHom.mk' (ClassSpace.logLine (R := R)) ClassSpace.logLine_add).comp e.degree.toAddMonoidHom
  have k (j) (n : ℤ) : L (Pi.single j n) = (n : ℝ) • L (Pi.single j 1) := by rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  change ∑ j, _ • L _ = L _
  conv_rhs => rw [← Finset.univ_sum_single (g i), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [k, k j (g i j), smul_smul, ← Blocks.cast_units (N := ℤ), Int.cast_natCast, Blocks.cast_units, div_mul_cancel₀ _ (S.units_pos (Nat.cast_pos.2 (γ.pos i)) j).ne']

theorem limCl_twist (h : ∀ j, Tendsto (fun i => g i j / S.units (γ.n i : ℝ) j) γ.filter (𝓝 (a j))) :
    γ.LimCl (fun i => ClassSpace.twist (e.degree (g i)) 1) (Λ.line X γ a) :=
  (LimCl.sum _ fun k _ => ((γ.limCl_logLine h).pow k).const_smul _).congr fun i => by
    simp only [ClassSpace.twist_eq_sum _ (Nat.lt_succ_of_le (dim_le (X := X))), sum_apply, smul_apply, ClassSpace.chern_pow_eq_mul, mul_one]

theorem boundedCl_ord {V : X.Mod} {m : ℕ} (c : X.Coherent V) (h : ∀ x ∈ X.supp V, x.dim ≤ m) :
    γ.BoundedCl fun i => (S.volAt (γ.n i) / γ.n i ^ m) • ClassSpace.ord R V := by
  obtain ⟨k, z⟩ := (eventually_ordinary c 0).exists
  have p : e.Positive ((V.times R R).twist (k • e.unit 1)) := fun v => Rep.fine_twist.2 (Rep.fine_times R c (z v)).cast
  obtain ⟨C, C0, l⟩ := Class.exists_norm_cl_le R X k
  obtain ⟨P, d, q⟩ := c.exists_polynomial h 0 ((S.width + 1 + k) • e.unit 1)
  refine ⟨C * ((S.width + 1) * ∑ j ∈ .range (m + 1), |(P.coeff j : ℝ)|), .of_forall fun i => ?_⟩
  have n0 := γ.pos i
  have := γ.volAt_pos S i
  have b : (V.times R R).dimH 0 ((γ.n i : ℤ) • (S.width + 1 + k) • e.unit 1) ≤ (∑ j ∈ .range (m + 1), |(P.coeff j : ℝ)|) * γ.n i ^ m := by
    have f : (V.times R R).Fine ((γ.n i : ℤ) • (S.width + 1 + k) • e.unit 1) := by
      obtain ⟨n, h⟩ := Nat.exists_eq_add_one.2 n0
      exact (Rep.fine_twist.1 (p.fine ((generated_unit X 1).nsmul (n * (S.width + 1 + k) + (S.width + 1))))).cast (by rw [h]; module)
    rw [← f.chi, ← ClassSpace.chi_twist_cl (Rep.isSheaf_times R c), ← ClassSpace.ord, ClassSpace.twist_ord, ClassSpace.chi_ord (M := V.twist _) c, Mod.euler_twist, ← Rat.cast_intCast, q,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.sum_mul]
    push_cast
    gcongr with j m
    exacts [le_abs_self _, mod_cast n0, Finset.mem_range_succ_iff.1 m]
  grw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), ClassSpace.ord, l _ _ fun v => Rep.fine_twist.2 <| (Rep.fine_twist.1
    (p.fine ((generated_unit X v).add ((generated_sub (u := 1) (S.units_pos n0)).nsmul k)))).cast (by module),
    dimH_le (Rep.isSheaf_times R c) (h := (γ.n i : ℤ) • (S.width + 1 + k) • e.unit 1) (generated_cast ((generated_sub (u := S.units (γ.n i)) (v := γ.n i • 1)
      fun j => by by_cases m : S.moving j <;> simp [Blocks.units, m]; exact n0).nsmul (S.width + 1 + k)) (by rw [unit_nsmul]; module)), b]
  exact le_of_eq (by field)

theorem boundedCl_ideal (I : ℕ → Ideal X.A) [∀ i, X.Homog (I i)]
    (r : ∃ C : ℕ, ∀ᶠ i in γ.filter, ∀ g : S.ι → ℤ, (∀ j, (C * S.units (γ.n i) j : ℕ) ≤ g j) → (X.O.sub (I i)).Good (e.degree g)) :
    γ.BoundedCl fun i => ClassSpace.ord R (X.O.sub (I i)) := by
  obtain ⟨m, g⟩ := r
  obtain ⟨C, C0, a⟩ := Class.exists_norm_ord_le R X m
  obtain ⟨D, -, b⟩ := e.exists_finrank_le fun _ => (m + (S.width + 1) : ℕ)
  refine ⟨C * D, g.mono fun i g => (a _ _ .of_finite fun v => by rw [← unit_nsmul, ← unit_add]; exact g _ (by simp)).trans ?_⟩
  rw [mul_assoc, ← unit_nsmul]
  have fin (g) := Module.Finite.iff_fg.2 (X.fg_deg g)
  refine mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.2 (LinearMap.finrank_le_finrank_of_injective (f := (X.O.incl (I i)).part _)
    fun _ _ h => Subtype.ext (Subtype.ext congr(($h).1)))) ((b _ _ (S.units_pos (γ.pos i)) (by simp [-Blocks.cast_units])).trans (by simp [Blocks.volAt]))) C0.le

end GaussianVarieties.Germs
