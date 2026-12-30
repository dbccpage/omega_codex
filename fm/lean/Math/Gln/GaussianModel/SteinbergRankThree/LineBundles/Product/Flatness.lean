import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModuleOfWeight
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.FlatModuleNumber
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Basic

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H I : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] [Fintype I] {τ : Twist K} {L : Label K P Γ H}
  {p : Polarisation P Γ} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {x : L.Fun}

private theorem deep_lat (t) : deep t (L.lat j ρ) = L.lat j (bulk (-t) * ρ) := Submodule.ext fun x => mem_deep.trans
  ⟨fun ⟨_, l, _, m, e⟩ => e ▸ L.smul_mem_lat m l, fun m => ⟨dilate K (-t), (norm_dilate _).le, op (dilate K t) • x,
    by simpa [← mul_assoc, ← bulk_add] using (L.dilate_mem_lat (t := t)).2 m, by simp [← mul_smul, ← op_mul, ← dilate_add]⟩⟩

private theorem akin_const (n : ℕ) : Akin (bulk n) ((vert Γ fun (_ : H) (_ : P) => n).weight (σ := σ) 1) := (akin_bulk _).trans <| .of_eq <|
  (eventually_exponent_nat_mul (σ := σ) n 1).mono fun i e g z => by simp_all [Line.weight, Line.ω, IsVertical.natCast, pow_mul, exponent_eq_zero_of_nonpos]

variable [TatePeriod]

def tori : Line.tame (Tr Unit (Fin 2)) (polar Unit (Fin 2)) := ∑ b, ⟨_, Map.tame_y Unit b⟩

theorem nef_tori : tori.1.Nef := by rw [tori, AddSubgroup.val_finsetSum]; exact .sum fun _ _ => Map.nef _ (nef_line _)

private def combo {A : Type} [AddCommGroup A] (v : I → A) : A × (I → ℤ) →+ A := .mk' (fun μ => μ.1 + ∑ a, μ.2 a • v a) fun _ _ => by
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]; abel

def flatten (d : ℕ) : (weights I).Λ →+ Line.tame (Tr I (I × Fin 2)) (polar I (I × Fin 2)) := combo fun a => ((power I).pull a (d • tori)).1

theorem flatten_eq (d) (μ : (weights I).nef) : flatten d μ.1 = μ.1.1 + ∑ a, (μ.1.2 a).toNat • ((power I).pull a (d • tori)).1 :=
  congrArg (μ.1.1 + ·) (Finset.sum_congr rfl fun a _ => by rw [← natCast_zsmul _ (μ.1.2 a).toNat, Int.toNat_of_nonneg (μ.2.2 a)])

theorem nef_flatten (d) (μ : (weights I).nef) : (flatten d μ.1).1.Nef := by
  rw [flatten_eq, AddSubgroup.coe_add, AddSubgroup.val_finsetSum]; exact μ.2.1.add (.sum fun _ _ => .nsmul (Map.nef _ (nef_tori.nsmul d)) _)

theorem flatten_cone (d) {a : I} {μ} (m : μ ∈ (power I).cone a) : ∃ ν, ν.1.Nef ∧ flatten d μ = ((power I).pull a ν).1 := by
  classical
  induction m using AddSubmonoid.closure_induction with
  | mem _ m =>
    obtain rfl | ⟨ν, n, rfl⟩ := m
    exacts [⟨d • tori, nef_tori.nsmul d, by simp [flatten, combo, Pi.single_apply]⟩, ⟨ν, n, add_eq_left.2 (Finset.sum_eq_zero fun _ _ => zero_zsmul _)⟩]
  | zero => exact ⟨0, .zero, by simp⟩
  | add _ _ _ _ a b => obtain ⟨⟨u, a, e⟩, v, b, f⟩ := And.intro a b; exact ⟨u + v, a.add b, by rw [map_add, map_add, e, f]; rfl⟩

private theorem sections_of_lat {X : τ.Setup L I} (h : X.Regular) {A : Type} [AddCommMonoid A] (S : A → Cocycle σ P Γ) (e : ∀ μ ν, S (μ + ν) = S μ * S ν)
    (Y : I → ℕ → A) (s : ∀ a (d : ℕ), (∏ k, (X.y a k).cocycle d).Same (S (Y a d))) (j : Cocycle σ P Γ) :
    ∃ d, ∀ μ ρ c, ∀ x ∈ X.lat (j * S μ) ρ c, x ∈ L.sections (j * S (∑ a, Y a τ.margin + (μ + ∑ a, c a • Y a d))) := h.raises.imp fun d r μ ρ c x m => by
  classical
  have t (F : Finset I) : (j * S μ * ∏ a ∈ F, ∏ k, (X.y a k).cocycle τ.margin).Same (j * S (∑ a ∈ F, Y a τ.margin + μ)) := by
    induction F using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, mul_one, zero_add]
    | insert a F n h => rw [Finset.prod_insert n, Finset.sum_insert n, add_rotate, e, mul_left_comm, mul_comm, ← mul_assoc j]; exact h.mul (s a _)
  rw [← add_assoc]
  replace t := L.sections_congr (t .univ)
  generalize _ + μ = ν at t ⊢
  refine X.twist_le (M := fun c => (L.sections (j * S (ν + ∑ a, c a • Y a d))).restrictScalars _) (fun x m => ?_) (fun a b c x m => ?_) c m
  · simpa only [Finsupp.zero_apply, zero_nsmul, Finset.sum_const_zero, add_zero, Submodule.restrictScalars_mem] using t.le m.1.1
  · simp only [Finsupp.add_apply, add_nsmul, Finset.sum_add_distrib, Finsupp.single_apply, ite_smul, one_nsmul, zero_nsmul, Fintype.sum_ite_eq]
    rw [add_left_comm, add_comm, e, ← mul_assoc]; exact (L.sections_congr ((Cocycle.Same.refl _).mul (s a d))).le ((r a b).mem m)

namespace Twist.Over

variable (X : τ.Over L I)

def Slow (j : Cocycle σ P Γ) : Prop := ∀ (μ : Line.tame (Tr I (I × Fin 2)) (polar I (I × Fin 2))) (a ν), μ.1.Nef → ν.1.Nef →
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, realModuleDim₂ (L.sections (j * (X.map.line (μ + k • ((power I).pull a ν).1).1).cocycle 1)) ≤ C * k ^ 4

theorem same_tori (a) (d : ℕ) : (∏ k, (X.setup.y a k).cocycle (σ := σ) d).Same ((X.map.line ((power I).pull a (d • tori)).1).cocycle 1) := fun γ =>
  (eventually_exponent_nat_mul (σ := σ) d 1).mono fun i e => funext fun z => by
    rw [mul_one] at e
    simp only [Fin.prod_univ_two, Cocycle.mul_apply, Character.cocycle, Cocycle.comap_toFun, Polarisation.cocycle_toFun, e, pow_mul, ← mul_pow,
      Line.cocycle_toFun, map_nsmul, Prod.smul_fst, AddSubgroup.coe_nsmul, Line.factor_nsmul, tori, Fin.sum_univ_two]; rfl

theorem exists_sections : ∃ (d : ℕ) (ν : Line.tame (Tr I (I × Fin 2)) (polar I (I × Fin 2))), ν.1.Nef ∧
    ∀ μ : (weights I).nef, ∀ x ∈ X.obj j ρ μ, x ∈ L.sections (j * (X.map.line (ν + flatten d μ.1).1).cocycle 1) := by
  obtain ⟨d, h⟩ := sections_of_lat (X.regular X.setup) (fun μ : Line.tame _ (polar I (I × Fin 2)) => (X.map.line μ.1).cocycle 1)
    (fun μ ν => (X.map.line μ.1).add_cocycle (X.map.line ν.1) 1) (fun a d => ((power I).pull a (d • tori)).1) X.same_tori j
  refine ⟨d, ∑ a, ((power I).pull a (τ.margin • tori)).1, ?_, fun μ x m => ?_⟩
  · rw [AddSubgroup.val_finsetSum]; exact .sum fun _ _ => Map.nef _ (nef_tori.nsmul _)
  · rw [flatten_eq]; exact h μ.1.1 _ (Finsupp.equivFunOnFinite.symm fun a => (μ.1.2 a).toNat) x m

theorem deep_obj (n : ℕ) (μ : (weights I).Λ) : deep n (X.obj j ρ μ) = X.obj j ρ (uniformizerPowWeight I n + μ) := by
  obtain ⟨μ, rfl⟩ := add_left_surjective ((weights I).wt (constant I n)) μ
  have e : X.map.line ((weights I).wt (constant I n) + μ).1 = (vert Γ fun _ _ => n) + X.map.line μ.1 :=
    (X.map.line.map_add ..).trans (congrArg (· + _) (X.map.line_vert (.natCast n)))
  rw [coe_negConstWeight, neg_add_cancel_left]
  refine (X.setup.map_twist X.setup _ (U := fun _ => True) (by simp) (fun _ _ => (map_eq_zero_iff _ (mulPower_injective _)).1)
    (by simp [mulPower]) (by simp [mulPower])).trans (congrArg₂ _ ((deep_lat _).trans ?_) (by ext a; exact congrArg Int.toNat (zero_add (μ.2 a))))
  rw [e, Line.add_cocycle, Line.vert_cocycle, one_mul, Line.add_weight]
  refine L.lat_congr (.refl _) (((Akin.refl _).mul (((Akin.refl _).mul ((akin_const n).symm.mul (.refl _))).mul (.refl _))).trans ?_)
  rw [mul_left_comm ρ, mul_assoc, ← mul_assoc, ← bulk_add, neg_add_cancel, bulk_zero, one_mul]

omit [Datum] [TatePeriod] [Fintype I] in
@[elab_as_elim] theorem _root_.SteinbergRankThree.Bundles.degree_induction {p : (I →₀ ℕ) → Prop} (c) (zero : p 0) (succ : ∀ a c, p c → p (.single a 1 + c)) : p c :=
  c.induction zero fun a n c _ z h => by
    clear z
    induction n with
    | zero => simpa
    | succ n h => rw [add_comm n, Finsupp.single_add, add_assoc]; exact succ _ _ h

theorem isLat (g : IsGood p j ρ) (μ : (weights I).nef) : IsLat (X.obj j ρ μ) := by
  have : Nonsingular K L.Fun := .of_forms L.jetAt fun _ h => Jets.Fun.ext h
  unfold obj Setup.lat
  induction Finsupp.equivFunOnFinite.symm fun a => (μ.1.2 a).toNat using degree_induction with
  | zero =>
    simp only [Setup.twist_zero, Setup.solutions, ← LinearMap.ker_pi]
    exact (L.isLat_lat ((g.isNefApproximable_of_isGood.mul ((X.map.nef μ.2.1).isFair_of_nef 1)).mul (X.setup.isFair_cocycle_weight _))).inf_ker _
  | succ a c h =>
    rw [X.setup.twist_succ (X.regular X.setup).commute]
    exact (congrArg _ (eq_of_forall_ge_iff (by simp))).mp ((h.map ((X.setup.pencil a 0).restrictScalars _)).sup (h.map ((X.setup.pencil a 1).restrictScalars _)))

theorem exists_deep (g : IsGood p j ρ) {a b : (weights I).nef} {δ} (w : b - a = (weights I).wt δ) : ∃ n : ℕ, ∀ c, deep n (X.obj j ρ ↑(b + c)) ≤ X.obj j ρ ↑(a + c) :=
  δ.2.exists_le.imp fun n l c => (X.deep_obj ..).trans_le <|
    (X.pieces g).mono (a := uniformizerPowWeight I n + (b + c)) (δ := constant I n - δ) (sub_nonneg.2 fun g z => le_of_abs_le (l g z)) <| by
      have r {A : Type} [AddCommGroup A] (a b c x : A) : a + c - (-x + (b + c)) = x - (b - a) := by abel
      rw [map_sub, ← w]; exact r a.1 b.1 c.1 _

theorem lattices (g : IsGood p j ρ) (s : X.Slow j) : (X.pieces g).Lattices := by
  refine ⟨⟨X.exact g, fun {a b δ} _ w => ?_⟩, X.isLat g, fun n a => X.deep_obj n a⟩
  have : Nonsingular K L.Fun := .of_forms L.jetAt fun _ h => Jets.Fun.ext h
  obtain ⟨n, l⟩ := X.exists_deep g w
  have f c := (X.isLat g c).relLength_ne_top ⟨n, le_rfl⟩
  refine ⟨fun c => (X.isLat g _).relLength_ne_top ⟨n, l c⟩, ?_⟩
  rintro _ c μ ⟨i, rfl⟩ m
  obtain ⟨d, u, nu, h⟩ := X.exists_sections (j := j) (ρ := ρ)
  obtain ⟨v, nv, e⟩ := flatten_cone d m
  obtain ⟨C, k⟩ := s (u + flatten d (b + c).1) i v (nu.add (nef_flatten ..)) nv
  refine ⟨n * C, k.mono fun k r => (realLength_mono le_rfl (l _) (f _)).trans ?_⟩
  rw [(X.isLat g _).rlen_deep_eq_mul_rdim n.cast_nonneg, mul_assoc]
  rw [← e, ← map_nsmul, add_assoc, ← map_add] at r
  exact mul_le_mul_of_nonneg_left ((realModuleDim_mono₂ (L.dim_sections_ne_top _) (Submodule.span_le.2 (add_assoc b .. ▸ h (b + c + k • μ)))).trans r) n.cast_nonneg

theorem flat (g : IsGood p j ρ) (s : X.Slow j) : (X.pieces g).mod.Flat := (X.lattices g s).mod

end Twist.Over
end SteinbergRankThree.Bundles
