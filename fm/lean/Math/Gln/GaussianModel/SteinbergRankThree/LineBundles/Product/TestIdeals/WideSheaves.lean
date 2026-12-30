import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Flatness
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.NoCommonKernel
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

section

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  (L : Label K P Γ H)

theorem Line.Nef.exists_rdim_sections_le_twist {μ : Line P Γ H} (h : μ.Nef) :
    ∃ m : ℕ, ∀ (j : Cocycle σ P Γ) (k : ℕ), 0 < k → realModuleDim₂ (L.sections j) ≤ m * realModuleDim₂ (L.sections (j * μ.cocycle 1 ^ k)) := by
  obtain ⟨W, rfl⟩ := h
  refine ⟨W.m, fun j k p => ?_⟩
  replace p : (0 : ℝ) < k := mod_cast p
  rw [← L.sections_congr (j := j * W.line.cocycle k) (j' := j * W.line.cocycle 1 ^ k) fun _ => (eventually_exponent_nat_mul k 1).mono fun i e => funext fun z => by
    rw [mul_one] at e; simp only [Cocycle.mul_apply, Cocycle.pow_apply, Line.cocycle_toFun, e, pow_mul']]
  let q := LinearMap.pi fun c => (W.sect c).scalar L.toCuts k
  have l := (dim_map_eq (f := q) (A := L.sections j) fun _ m e => W.eq_zero p (Label.mem_sections.1 m).1 (congrFun e)).ge.trans
    (dim_mono (B := .pi .univ fun _ => L.sections (j * W.line.cocycle k)) (Submodule.map_le_iff_le_comap.2 fun _ m c _ =>
      W.line_sect c ▸ (W.sect c).scalar_mem L m p))
  simp only [dim_pi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at l
  simpa [realModuleDim₂] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (L.dim_sections_ne_top _)) l

private theorem exists_le (p : Polarisation P Γ) (j : Cocycle σ P Γ) (n : ℕ) (c : Prop) [Decidable c] : ∃ C : ℝ, ∀ k : ℕ, 0 < k →
    realModuleDim₂ (L.sections (j * if c then p.cocycle 1 ^ (n * k) else 1)) ≤ C * if c then (k : ℝ) ^ Fintype.card (Var P) else 1 := by
  by_cases h : c
  swap; · exact ⟨realModuleDim₂ (L.sections j), by simp [h]⟩
  obtain ⟨C, o, l⟩ := L.exists_realModuleDim_sections_le p j
  refine ⟨C * (1 + n) ^ Fintype.card (Var P), fun k m => ?_⟩
  simp only [h, ↓reduceIte]
  rw [← L.sections_congr ((Cocycle.Same.refl j).mul (p.cocycle_nat_mul (n * k) 1)), mul_assoc, ← mul_pow]
  refine (l _ (by positivity)).trans ?_
  gcongr
  have : (1 : ℝ) ≤ k := mod_cast m
  push_cast; linarith

end

variable [TatePeriod] {A : Type} [Fintype A] {w : A → ℝ} {r : Sheaf σ A} (B : Type) [Fintype B]

theorem Sheaf.cocycle_apply (γ : ProductGroup A B) (i : σ) (z : Pt A B) :
    Sheaf.cocycle B w γ i z = (∏ a, canonical (w a) (γ.x a) i (z.x a)) * ∏ b, Torus.polarisation.cocycle 1 (γ.y b) i (z.y b) := rfl

theorem Sheaf.weight_apply (i : σ) (g : Tr A B) (z : Pt A B) :
    Sheaf.weight B w r i g z = (∏ a, metric (w a) i (g.x a) (z.x a)) * r i g.x z.x * ∏ b, Torus.polarisation.weight 1 i (g.y b) (z.y b) := rfl

theorem Sheaf.Wide.isWide (h : r.Wide w) : IsWide (polar A B).ω (Sheaf.weight B w r) := by
  obtain ⟨v, l, h⟩ := h
  have x := h.isWide l
  have y := IsWide.pi (p := fun _ : B => Torus.polarisation) fun _ => Torus.polarisation.isWide (σ := σ) (H := Odometer) one_pos
  obtain ⟨ε, ⟨a, b⟩, p⟩ := (((x.eventually (Polarisation.ample _)).and (y.eventually (Polarisation.ample _))).and self_mem_nhdsWithin).exists
  let e := Pt.kinds A B
  have m : Measurable e.base.fst := measurable_pi_iff.2 Tr.measurable_x
  have n : Measurable e.base.snd := measurable_pi_iff.2 Tr.measurable_y
  refine ⟨(x.1.comp e.continuous_fst m e.leaf.isFn_fst).mul (y.1.comp e.continuous_snd n e.leaf.isFn_snd), ε, p, ?_⟩
  convert ((a.isNef (Polarisation.ample _)).comp e.continuous_fst m e.leaf.isFn_fst).mul
    ((b.isNef (Polarisation.ample _)).comp e.continuous_snd n e.leaf.isFn_snd) using 4 with i g z
  rw [polar_ω, mul_pow, div_mul_div_comm]; rfl

theorem Sheaf.Wide.keeps (h : r.Wide w) : (Sheaf.cocycle B w).Keeps (Sheaf.weight B w r) := by
  obtain ⟨_, _, h⟩ := h
  unfold Sheaf.cocycle Sheaf.weight
  generalize Pt.kinds A B = e
  have x := (h.keeps_mul w).comap (u := .mk' _ e.fst_mul) e.leaf.isFn_fst e.leaf_fst_smul e.base_fst_smul
  have y := (Cocycle.Keeps.pi fun _ : B => Torus.polarisation.keeps_weight (σ := σ) (H := Odometer) 1).comap (u := .mk' _ e.snd_mul) e.leaf.isFn_snd
    e.leaf_snd_smul e.base_snd_smul
  exact (x.mul y :)

theorem Sheaf.Wide.isGood (h : r.Wide w) : IsGood (polar A B) (Sheaf.cocycle B w) (Sheaf.weight B w r) := (h.isWide B).isGood (h.keeps B)

variable {I : Type} [Fintype I] {τ : Twist K} {Z : τ.Stage I}

variable (τ I) in
theorem Twist.exists_stage {S : Set Site} (c : S.Countable) : ∃ Z : τ.Stage I, Disjoint Z.sites S := by
  obtain ⟨g, h, d⟩ := exists_copies I Set.countable_empty τ.countable_siteSet c (Set.empty_disjoint _)
  exact ⟨⟨g, h.pairwise⟩, Set.disjoint_iUnion_left.2 fun a => (d a).symm⟩

theorem Twist.Stage.Row.slow [DecidableEq I] [DecidableEq A] [τ.Sound] (R : Z.Row A) (w : A → ℝ) : R.toOver.Slow (Sheaf.cocycle (I × Fin 2) w) := by
  intro μ a ν _ _
  obtain ⟨μ', m, x, e⟩ := μ.2.1
  obtain ⟨ν', n, y, d⟩ := ν.2.1
  obtain ⟨c, x⟩ := (R.toOver.map.nef x).exists_rdim_sections_le_twist R.pi
  obtain ⟨c', y⟩ := (R.toOver.map.nef (((power I).map a).nef y)).exists_rdim_sections_le_twist R.pi
  let j (b : A) := canonical (σ := σ) (w b) * ∏ v, if R.active v = b then polarisation.cocycle 1 ^ m else 1
  let t := Torus.polarisation.cocycle (σ := σ) 1
  choose C h using fun b => exists_le (R.label b) polarisation (j b) n (R.active a = b)
  choose C' h' using fun b => exists_le (Z.torus b) Torus.polarisation (t * t ^ m) n (a = b.1)
  refine ⟨c * (c' * ((∏ b, C b) * ∏ b, C' b)), (eventually_gt_atTop 0).mono fun k p => ?_⟩
  let J : ∀ c : A ⊕ I × Fin 2, Cocycle σ (LeafOf c) (GroupOf c)
    | .inl b => j b * if R.active a = b then polarisation.cocycle 1 ^ (n * k) else 1
    | .inr b => t * t ^ m * if a = b.1 then t ^ (n * k) else 1
  have l : realModuleDim₂ (R.pi.sections (.pi J)) ≤ (∏ b, C b) * (∏ b, C' b) * k ^ 4 := by
    have u := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => realModuleDim_nonneg₂ _) fun b _ => h b k p
    rw [R.apart_all.realModuleDim_sections_pi, Fintype.prod_sum_type]
    refine (mul_le_mul u (Finset.prod_le_prod₀ (fun _ _ => realModuleDim_nonneg₂ _) fun b _ => h' b k p) (Finset.prod_nonneg fun _ _ => realModuleDim_nonneg₂ _)
      ((Finset.prod_nonneg fun _ _ => realModuleDim_nonneg₂ _).trans u)).trans_eq ?_
    simp only [Finset.prod_mul_distrib, Fintype.prod_prod_type_right, Fintype.prod_ite_eq, Fin.prod_univ_two, show Fintype.card (Var Hs) = 2 from rfl,
      show Fintype.card (Var Clˣ) = 1 from rfl]
    ring
  grw [x _ 1 one_pos, y _ k p, mul_assoc (c : ℝ), mul_assoc (c' : ℝ), ← l]
  refine le_of_eq (congrArg (fun j => c * (c' * realModuleDim₂ (R.pi.sections j))) (Cocycle.ext (funext₃ fun γ i z => ?_)))
  trans Sheaf.cocycle _ w γ i z * (R.toOver.map.cocycle ((polar _ _).cocycle 1) γ i z) ^ m *
    (R.toOver.map.cocycle (((power I).map a).cocycle ((polar _ _).cocycle 1)) γ i z) ^ (n * k)
  · have {a b c d p q s : Cl} {N : ℕ} (e : a * b = p ^ m) (f : c * d = q ^ n) :
        s * (a * c ^ k) ^ N * (b ^ N) ^ 1 * (d ^ N) ^ k = s * (p ^ N) ^ m * (q ^ N) ^ (n * k) := by
      rw [pow_right_comm p, pow_mul, pow_right_comm q, ← e, ← f]; ring
    refine Eq.trans ?_ (this (e ..) (d ..))
    simp only [Cocycle.mul_apply, Cocycle.pow_apply, Line.cocycle_toFun, Map.line_apply_factor, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Line.factor_add,
      Line.factor_nsmul]
    rfl
  · have f {A B : Type} [Fintype A] [Fintype B] (γ : ProductGroup A B) (z : Pt A B) :
        (polar A B).cocycle 1 γ i z = (∏ a, polarisation.cocycle 1 (γ.x a) i (z.x a)) * ∏ b, t (γ.y b) i (z.y b) := by
      rw [Polarisation.cocycle_pi]; exact Fintype.prod_sum_type _
    have o {P Γ : Type} [Leaf P] [Group Γ] [MulAction Γ P] (c : Prop) [Decidable c] (j : Cocycle σ P Γ) (γ z) :
        (if c then j else 1) γ i z = if c then j γ i z else 1 := by split <;> rfl
    change _ * (polar _ _).cocycle 1 _ i _ ^ m * (polar _ _).cocycle 1 _ i _ ^ _ = _
    rw [f, f, Sheaf.cocycle_apply, Cocycle.pi_toFun, Fintype.prod_sum_type]
    simp only [J, j, Cocycle.mul_apply, Cocycle.prod_apply, o, Cocycle.pow_apply, Finset.prod_mul_distrib]
    rw [Finset.prod_comm, Fintype.prod_prod_type_right fun b : I × Fin 2 => if a = b.1 then _ else _]
    simp only [Fintype.prod_ite_eq, Fintype.prod_unique, Finset.prod_pow, mul_pow]
    exact (congrArg (· * _) (mul_mul_mul_comm ..)).trans (mul_mul_mul_comm ..)

end SteinbergRankThree.Bundles
