import Gln.GaussianModel.Varieties.Product.ThickDiagonalSolutions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent Function Marked Module
open GaussianVarieties.Class (Order)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} {W : Problem S F α}

def thick (W : Problem S F α) : Problem (S.prod S) F α := W.inl S ∪ diagonal F α .univ

theorem diagonal_mono {F : Type} [OpField F] {s t : Set S.Spot} (l : s ⊆ t) : diagonal F α s ⊆ diagonal F α t := Set.range_subset_iff.2 fun k => ⟨(⟨_, l k.1.2⟩, k.2), rfl⟩

open Classical in
theorem inl_range {F K : Type} [OpField F] (m : K → S.Mark) (c : K → α → F) (s) : Problem.inl S (.range fun k => (m k, c k)) ∪ diagonal F α s = .range fun k : K ⊕ s × α =>
    (k.elim (m · |>.sum .zero) fun k => k.1.1.mark.sum (k.1.1.dual 1), fun a => k.elim (c · a) fun k => if a = k.2 then 1 else 0) := by
  rw [Sum.range_eq, Problem.inl, ← Set.range_comp]; rfl

theorem hom_sub {V σ : Type} [AddCommGroup V] [Module R V] [Fintype σ] [LinearOrder σ] (x : σ → End R V) {A B : Finset σ → Submodule R V} [∀ U, FinDim R (A U)] [∀ U, FinDim R (B U)]
    (l : ∀ U, B U ≤ A U) : |Omega.hom x A - Omega.hom x B| ≤ ∑ U, (rdim R (A U) - rdim R (B U)) := by
  have le := Submodule.pi_mono (s := .univ) fun U _ => l U
  refine (Omega.homology_sub ..).trans_eq ?_
  rw [excess_eq_zero_of_le₂ le, excess_of_ge₃ le, add_zero, GaussianVarieties.rdim_pi_univ_eq_sum, GaussianVarieties.rdim_pi_univ_eq_sum, ← Finset.sum_sub_distrib]

theorem vol_square (n : ℕ) : (S.prod S).vol ((S.prod S).units n) = S.volume n * S.volume n := by rw [S.cast_volume]; exact S.vol_prod S _

theorem thick_le (u) (s : Finset S.Spot) : (S.embedded Qbar).thick u ≤ ⨅ p ∈ s, Jets.pairIdeal (S.var Qbar) 1 u p :=
  le_iInf₂ fun p _ => by simpa using Jets.thick_le_pairIdeal (X := S.var Qbar) 1 u p

theorem thickDiagonalSolutions_le (W : Problem S R α) {n} (pos : 0 < n) (s : Finset S.Spot) (g) : thickDiagonalSolutions n W g ≤ Problem.sol (W.inl S ∪ diagonal R α s) ((S.prod S).units n) g :=
  fun _ m => (sol_diagonal W pos s g).ge ⟨m.1, mem_inside.2 fun a μ => thick_le _ s (mem_inside.1 m.2 a μ)⟩

variable (γ) in
def Tracks {I : Type} (l : Filter I) (i : I → ℕ) (P : I → Problem S R α) (W : Problem S F α) (a : (S.prod S).ι → ℝ) : Prop :=
  Tendsto (fun k => rdim R (thickDiagonalSolutions (γ.n (i k)) (P k) (γ.round a (i k))) / (S.volume (γ.n (i k)) * S.volume (γ.n (i k)))) l (𝓝 (γ.dim (thick W) a)) ∧
    Tendsto (fun k => thickDiagonalHom (γ.n (i k)) (P k) (γ.round a (i k)) / (S.volume (γ.n (i k)) * S.volume (γ.n (i k)))) l (𝓝 (γ.defect (thick W) a))

variable (γ S) in
theorem eventually_null : ∀ᶠ c : ℕ in atTop, ∀ {α : Type} [Fintype α] (P : ℕ → Problem S R α) (a : (S.prod S).ι → ℝ), (∀ k, c ≤ a k) →
    Tendsto (fun q : Finset S.Spot × ℕ => (Problem.size a ((P q.2).inl S ∪ diagonal R α q.1) (γ.un _ q.2) - rdim R (thickDiagonalSolutions (γ.n q.2) (P q.2) (γ.round a q.2))) /
      (S.volume (γ.n q.2) * S.volume (γ.n q.2))) (atTop.curry γ.filter) (𝓝 0) := by
  filter_upwards [eventually_excess (S.var Qbar)] with c H α _ P a l
  obtain ⟨B, x, y⟩ := ((γ.exists_Icc (l <| .inl ·)).and (γ.exists_Icc (l <| .inr ·))).exists
  refine tendsto_zero (Fintype.card α) (fun q => div_nonneg (sub_nonneg.2 (realModuleDim_mono (thickDiagonalSolutions_le _ (γ.pos _) ..))) (by positivity)) fun ε p => ?_
  obtain ⟨s, H⟩ := H B ε p
  refine (eventually_ge_atTop s).mono fun t le => (γ.tendsto.eventually H).mono fun i H => ?_
  obtain ⟨v, hv, x⟩ := Omega.exists_natural (x i)
  obtain ⟨w, hw, y⟩ := Omega.exists_natural (y i)
  replace H := H v hv w hw
  erw [show (S.embedded Qbar).unit v = _ from x, show (S.embedded Qbar).unit w = _ from y, Blocks.volAt, ← S.cast_volume, sq] at H
  refine (div_le_iff₀ (mul_pos (γ.volume_pos S i) (γ.volume_pos S i))).2 ((sub_le_sub_right (realModuleDim_mono (Problem.sol_anti (W := (P i).inl S ∪ diagonal R α s)
    (Set.union_subset_union_right _ (diagonal_mono (Finset.coe_subset.2 le))))) _).trans ?_)
  rw [sol_diagonal _ (γ.pos i), mul_assoc]
  exact (thickDiagonalProduct_excess _ (thick_le _ s) _).trans (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _))

theorem tendsto_thick {I : Type} [Fintype I] {φ : Problem (S.prod S) R α → _} {d : I → _} (tame : Problem.Tame φ d) {P} (A : γ.Approx P W) {f : (Finset S.Mark × Finset F) × ℕ → ℝ}
    (h : ∀ t, Tendsto (fun q : Finset S.Spot × ℕ => (φ ((P (t, q.2)).inl S ∪ diagonal R α q.1) (γ.un _ q.2) - f (t, q.2)) / (S.volume (γ.n q.2) * S.volume (γ.n q.2))) (atTop.curry γ.filter) (𝓝 0)) :
    Tendsto (fun k => f k / (S.volume (γ.n k.2) * S.volume (γ.n k.2))) (γ.both S) (𝓝 (γ.limit φ (thick W))) := by
  obtain ⟨V, fin, is, all, eq⟩ := A
  have := fun t => (fin t).to_subtype
  let W' (t) : Problem S F α := .range fun v : V t => (v.1.1, v.1.2.1)
  refine tendsto_curry (f := fun t i => f (t, i) / (S.volume (γ.n i) * S.volume (γ.n i))) (g := fun t => γ.limit φ (thick (W' t))) (fun t => ?_) (γ.tendsto_limit_of_subset tame (fun t => ?_) ?_)
  on_goal 2 => exact Set.union_subset_union_left _ (Set.image_mono (Set.range_subset_iff.2 fun v => (is t v.1 v.2).1))
  on_goal 2 => rintro _ (⟨w, m, rfl⟩ | m); exacts [(all w m).mono fun t ⟨x, h⟩ => .inl ⟨w, ⟨⟨_, h⟩, rfl⟩, rfl⟩, .of_forall fun _ => .inr m]
  refine tendsto_of_approx (l := atTop) (g := fun (s : Finset S.Spot) i => γ.scaled φ ((P (t, i)).inl S ∪ diagonal R α s) i) (c := fun s => γ.limit φ ((W' t).inl S ∪ diagonal F α s)) (fun s => ?_)
    (γ.tendsto_limit_of_subset tame (fun s => Set.union_subset_union_right _ (diagonal_mono (Set.subset_univ _))) ?_) ?_
  · classical
    simp only [eq, W', Set.image_eq_range _ (V t), inl_range]
    refine tendsto_family tame (fun _ _ => rfl) ?_
    rintro (v | k) a <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    exacts [(is t _ v.2).2 a, by split_ifs; exacts [.one, .zero]]
  · rintro _ (m | ⟨k, rfl⟩)
    exacts [.of_forall fun _ => .inl m, (eventually_ge_atTop {k.1.1}).mono fun s h => .inr ⟨(⟨k.1.1, Finset.singleton_subset_iff.1 h⟩, k.2), rfl⟩]
  simpa only [Germs.scaled, vol_square, sub_div, neg_sub, neg_zero] using (h t).neg

variable (γ S) in
theorem eventually_tracks : ∀ᶠ c : ℕ in atTop, ∀ (a : (S.prod S).ι → ℝ), (∀ k, c ≤ a k) → ∀ {α : Type} [Fintype α] {P} {W : Problem S F α}, γ.Approx P W → Tracks γ (γ.both S) Prod.snd P W a := by
  filter_upwards [eventually_null S γ] with c H a l α _ P W A
  classical
  unfold Tracks Germs.dim Germs.defect
  have x := tendsto_thick (f := fun k => rdim R (thickDiagonalSolutions (γ.n k.2) (P k) (γ.round a k.2))) (Problem.tame_size (R := R) (α := α) a) A
  have y := tendsto_thick (f := fun k => thickDiagonalHom (γ.n k.2) (P k) (γ.round a k.2)) (Problem.tame_homology (R := R) (α := α) a) A
  dsimp only at x y
  refine ⟨x fun t => ?_, y fun t => ?_⟩
  · have := H (fun i => P (t, i)) a l
    exact this
  have z := tendsto_finsetSum .univ fun (U : Finset (Fin ((S.prod S).width + 1))) _ => H (fun i => P (t, i)) (a · + U.card) fun k => le_add_of_le_of_nonneg (l k) (Nat.cast_nonneg _)
  rw [Finset.sum_const_zero] at z
  refine squeeze_zero_norm (fun q => ?_) z
  rw [← Finset.sum_div, norm_div, Real.norm_of_nonneg (mul_self_nonneg _), homology_eq]
  have h := hom_sub (Omega.mul R α <| Omega.axis (S.prod S) (γ.n q.2) ·) fun U => thickDiagonalSolutions_le (P (t, q.2)) (γ.pos q.2) q.1 fun k => γ.round a q.2 k + U.card * γ.un (S.prod S) q.2 k
  refine div_le_div_of_nonneg_right (h.trans_eq (Finset.sum_congr rfl fun U _ => ?_)) (mul_self_nonneg _)
  rw [← round_add (S := S.prod S) γ a (fun _ => U.card) q.2, Problem.size]

variable (γ) in
structure Estimates (a : (S.prod S).ι → ℝ) (b : S.ι → ℝ) (D : ℝ) : Prop where
  dim {α : Type} [Fintype α] (W V : Problem S F α) : γ.dim (thick W) a ≤ D * γ.dim W (a ∘ .inl) ∧
    γ.dim (thick W) a - γ.dim (thick (W ∪ V)) a ≤ D * (γ.dim W (a ∘ .inl) - γ.dim (W ∪ V) (a ∘ .inl))
  defect : ∃ (m : ℕ) (C : ℝ), ∀ {α : Type} [Fintype α] (W : Problem S F α), γ.defect (thick W) a ≤ C * ∑ q ≤ m, γ.defect W (b · + q)
  exact : ∃ (m : ℕ) (C : ℝ), ∀ {α β : Type} [Fintype α] [Fintype β] (W : Problem S F α) (W' : Problem S F β) u,
    γ.dim (thick (W ∪ .ker u)) a + γ.dim (thick W') a - γ.dim (thick (W ∪ W'.comap u)) a ≤ C * ∑ q ≤ m, (γ.defect (W ∪ W'.comap u) (b · + q) + γ.defect (W ∪ .ker u) (b · + q)) +
      D * (γ.dim (W ∪ .ker u) (a ∘ .inl) + γ.dim W' (a ∘ .inl) - γ.dim (W ∪ W'.comap u) (a ∘ .inl))

variable (γ S) in
theorem eventually_estimates : ∀ᶠ c : ℕ in atTop, ∀ a : (S.prod S).ι → ℝ, (∀ k, c ≤ a k) → ∃ D, Estimates γ a (fun k => a (.inl k) - c) D := by
  filter_upwards [eventually_tracks S γ, thickDiagonalHom_le S R, thick_exact S R] with c T hom ex a l
  replace T := @T a l
  obtain ⟨B, mem⟩ := (γ.exists_Icc (l <| .inr ·)).exists
  obtain ⟨C, -, h⟩ := γ.exists_finrank_le (a ∘ .inr)
  obtain ⟨D, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (γ.filter.map fun i => (finrank Qbar (S.sections (γ.round (a ∘ .inr) i)) : ℝ) / S.volume (γ.n i))
    (Eventually.of_forall (f := γ.filter.1) fun i => show _ ∈ Set.Icc 0 C from ⟨by positivity, by simpa only [S.cast_volume] using h i⟩)
  replace t := tendsto_curry (l := (atTop : Filter (Finset S.Mark × Finset F))) (k := γ.filter) (g := fun _ => D)
    (f := fun _ i => (finrank Qbar (S.sections (γ.round (a ∘ .inr) i)) : ℝ) / S.volume (γ.n i)) (fun _ => t) tendsto_const_nhds
  have eq (i : ℕ) : γ.round (S := S.prod S) a i = Sum.elim (fun k => γ.round (fun k => a (.inl k) - c) i k + c * γ.un S i k) (γ.round (a ∘ .inr) i) := by
    rw [← round_add γ _ fun _ => c, ← round_elim]; exact congrArg (γ.round · i) (funext (Sum.rec (by simp) (by simp)))
  have v (i) := γ.volume_pos S i
  refine ⟨D, fun W V => ⟨le_of_tendsto_of_tendsto' (T (γ.approx W)).1 (t.mul ((γ.approx W).dim _)) fun k => ?_, le_of_tendsto_of_tendsto'
    ((T (γ.approx W)).1.sub (T ((γ.approx W).union (γ.approx V))).1) (t.mul (((γ.approx W).dim _).sub (((γ.approx W).union (γ.approx V)).dim _))) fun k => ?_⟩,
    (hom B).imp fun m => .imp fun C H α _ W => le_of_tendsto_of_tendsto' (T (γ.approx W)).2 ((tendsto_finsetSum _ fun _ _ => (γ.approx W).defect _).const_mul C) fun k => ?_,
    (ex B).imp fun m => .imp fun C H α β _ _ W W' u => ?_⟩
  · rw [div_mul_div_comm]; exact div_le_div_of_nonneg_right ((realModuleDim_mono inf_le_left).trans_eq (Frame.rdim_times_eq_finrank_mul ..)) (by positivity)
  · rw [← sub_div, ← sub_div, div_mul_div_comm]; exact div_le_div_of_nonneg_right (thickDiagonalProduct_sub (Problem.sol_anti Set.subset_union_left)) (by positivity)
  · simp only [← Finset.sum_div, round_add γ _ fun _ => _]
    rw [eq]
    refine (div_le_div_of_nonneg_right (H _ (γ.pos _) _ _ _ (fun q l => Finset.single_le_sum (f := fun q : ℕ => (γ.cut W k).homology (γ.un S k.2) fun j => γ.round (fun k => a (.inl k) - c) k.2 j + q * γ.un S k.2 j)
      (fun _ _ => Problem.homology_nonneg) (Finset.mem_Iic.2 l)) _ (mem _)) (mul_self_nonneg _)).trans ?_
    have := v k.2; apply le_of_eq; field_simp
  have A := (γ.approx W).ker (x := fun i => u.map (γ.lift · i)) (g := u) fun _ _ => γ.is_lift _
  have B := (γ.approx W).union ((γ.approx W').comap (x := fun i => u.map (γ.lift · i)) (g := u) fun _ _ => γ.is_lift _)
  refine le_of_tendsto_of_tendsto' (((T A).1.add (T (γ.approx W')).1).sub (T B).1)
    (((tendsto_finsetSum _ fun _ _ => (B.defect _).add (A.defect _)).const_mul C).add (t.mul (((A.dim _).add ((γ.approx W').dim _)).sub (B.dim _)))) fun k => ?_
  simp only [← add_div, ← sub_div, ← Finset.sum_div, round_add γ _ fun _ => _]
  rw [show γ.round (a ∘ .inl) k.2 = _ from congrArg (· ∘ Sum.inl) (eq k.2), eq]
  exact (by intro x y z f l; have := v k.2; grw [l]; apply le_of_eq; field_simp : ∀ {x y z f : ℝ}, x ≤ C * S.volume (γ.n k.2) * y + f * z →
    x / (S.volume (γ.n k.2) * S.volume (γ.n k.2)) ≤ C * (y / S.volume (γ.n k.2)) + f / S.volume (γ.n k.2) * (z / S.volume (γ.n k.2)))
    (H _ (γ.pos _) _ _ _ _ _ (fun q l => le_trans (by rfl) (Finset.single_le_sum (by exact fun _ _ => add_nonneg Problem.homology_nonneg Problem.homology_nonneg) (Finset.mem_Iic.2 l))) _ (mem _))

theorem thick_ker (u : Matrix α β F) : thick (W ∪ .ker u) = thick W ∪ .ker u := by
  rw [thick, thick, Set.union_right_comm, Problem.inl, Set.image_union, Problem.ker, ← Set.range_comp]
  simp only [comp_def, Prod.map, sum_zero]; rfl

variable (γ) in
theorem dim_thick_comap (W' : Problem S F β) (u : Matrix α β F) (a) : γ.dim (thick W ∪ (thick W').comap u) a = γ.dim (thick (W ∪ W'.comap u)) a := by
  rw [show thick W ∪ (thick W').comap u = thick (W ∪ W'.comap u) ∪ (diagonal F β .univ).comap u by
    simp only [thick, Problem.inl, Problem.comap, Set.image_union, Set.image_image, Prod.map, id]; ac_rfl]
  generalize W ∪ W'.comap u = V
  classical
  have D (α : Type) [Fintype α] (s : Finset S.Spot) : γ.Approx (S := S.prod S) (fun _ => diagonal R α s) (diagonal F α s) :=
    by unfold diagonal; exact Germs.Approx.range (x := fun _ k a => @ite _ (a = k.2) (Classical.propDecidable _) 1 0) (fun k : ↥(s : Set S.Spot) × α => k.1.1.mark.sum (k.1.1.dual 1)) fun _ _ => by split_ifs; exacts [.one, .zero]
  have T (V : Problem (S.prod S) F α) := γ.tendsto_dim_of_subset (W := V ∪ (diagonal F β .univ).comap u) (l := atTop)
    (fun s : Finset S.Spot => Set.union_subset_union_right V (Set.image_mono (show diagonal F β s ⊆ _ from Set.range_subset_iff.2 fun k => ⟨(⟨k.1, trivial⟩, k.2), rfl⟩))) (by
      rintro _ (m | ⟨_, ⟨k, rfl⟩, rfl⟩)
      exacts [.of_forall fun _ => .inl m, (eventually_ge_atTop {k.1.1}).mono fun s h => .inr ⟨_, ⟨(⟨_, Finset.singleton_subset_iff.1 h⟩, k.2), rfl⟩, rfl⟩]) a
  refine tendsto_nhds_unique (T _) (tendsto_const_nhds.congr fun s => ?_)
  rw [← Set.union_eq_left.2 (show diagonal F α s ⊆ thick V from Set.range_subset_iff.2 fun k => .inr ⟨(⟨k.1, trivial⟩, k.2), rfl⟩)]
  have : (γ.both (S.prod S)).NeBot := inferInstanceAs (Filter.curry ..).NeBot
  have A := (γ.approx (thick V)).union (D α s)
  refine tendsto_nhds_unique (A.dim a) (((A.union ((D β s).comap (x := fun i => u.map (γ.lift · i)) fun _ _ => γ.is_lift _)).dim a).congr fun k => ?_)
  rw [Omega.sol_comap, inf_of_le_left]
  intro v m
  obtain ⟨x, y⟩ := mem_sol.1 m
  refine mem_sol.2 ⟨fun b => ?_, Set.forall_mem_range.2 fun p => ?_⟩
  · rw [Omega.times_apply]; exact sum_mem fun a _ => Blocks.mul_mem_baseChange _ (x a)
  simp only [TensorProduct.ite_tmul, mul_ite, mul_zero, Fintype.sum_ite_eq', Omega.times_apply]
  exact Blocks.mul_mem_baseChange _ (sum_mem fun a _ => Blocks.mul_mem_baseChange _ (by
    simpa [TensorProduct.ite_tmul, ← Algebra.TensorProduct.one_def] using! y _ (.inr ⟨(p.1, a), rfl⟩)))

variable (S F) in
structure Datum where
  {α β : Type}
  [a : Fintype α] [b : Fintype β]
  W : Problem S F α
  u : Matrix α β F
  W' : Problem S F β

attribute [instance] Datum.a Datum.b

theorem sum_grow {A : Type} {f : A → ℝ} (p : ∀ a, 0 ≤ f a) {s t : Finset A} {C D x : ℝ} (h : x ≤ C * ∑ a ∈ s, f a) (l : s ⊆ t) (k : C ≤ D) (z : 0 ≤ D) : x ≤ D * ∑ a ∈ t, f a :=
  h.trans (mul_le_mul k (Finset.sum_le_sum_of_subset_of_nonneg l fun a _ _ => p a) (Finset.sum_nonneg fun a _ => p a) z)

open Classical in
def onGrid {A D : Type*} (H : Set A) (f : D → A → ℝ) (p : ∀ d a, 0 ≤ f d a) : Order D where
  toFun h := ∃ (s : Finset A) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ s, a ∈ H) ∧ ∀ d, h d ≤ C * ∑ a ∈ s, f d a
  zero := ⟨∅, 0, by simp⟩
  add := fun ⟨s, C, a, b, h⟩ ⟨t, D, c, d, k⟩ => ⟨s ∪ t, C + D, by positivity, by grind, fun x => (add_le_add (h x) (k x)).trans (by rw [add_mul]; gcongr <;> simp [p])⟩
  mul {_ D} D0 := fun ⟨s, C, a, b, h⟩ => ⟨s, D * C, by positivity, b, fun x => (mul_le_mul_of_nonneg_left (h x) D0).trans_eq (mul_assoc ..).symm⟩
  le := fun ⟨s, C, a, b, h⟩ l => ⟨s, C, a, b, fun x => (l x).trans (h x)⟩

theorem test_thick {b c : ℕ} (H : ∀ a : (S.prod S).ι → ℝ, (∀ k, c ≤ a k) → ∃ D, Estimates γ a (fun k => a (.inl k) - c) D) {μ} (t : γ.Test (S := S.prod S) (b + c) μ) :
    γ.Test (S := S) b fun _ _ W => μ (thick W) := by
  classical
  obtain ⟨grid, C, C0, high, t⟩ := t
  push_cast at high
  choose! D H using fun a m => H a fun k => (le_add_of_nonneg_left b.cast_nonneg).trans (high a m k)
  have mul {o : Order (Datum F S)} {f} (h : o f) (p : ∀ d, 0 ≤ f d) (C : ℝ) : o (C * f ·) := o.le (o.mul (abs_nonneg C) h) fun d => mul_le_mul_of_nonneg_right (le_abs_self C) (p d)
  let A : Set (S.ι → ℝ) := {a | ∀ k, b ≤ a k}
  have inA (a) (m : a ∈ grid) : a ∘ Sum.inl ∈ A := fun k => (le_add_of_nonneg_right c.cast_nonneg).trans (high a m _)
  have p (d : Datum F S) (a) := add_nonneg (γ.error_nonneg d.W d.u d.W' a) (γ.gap_nonneg d.W d.u d.W' a)
  let o := onGrid A _ p
  let o' := onGrid A (fun d : Datum F S => γ.dim d.W) fun _ _ => γ.dim_nonneg
  have facts (d : Datum F S) (a) : 0 ≤ γ.dim d.W a - γ.dim (d.W ∪ d.W'.comap d.u) a ∧ 0 ≤ γ.dim (d.W ∪ .ker d.u) a + γ.dim d.W' a - γ.dim (d.W ∪ d.W'.comap d.u) a :=
    ⟨sub_nonneg.2 (γ.dim_anti Set.subset_union_left), by linarith [(abs_le.1 (γ.abs_dim_le_gap d.W d.W' d.u a)).2, Germs.gap.eq_1 γ d.W d.u d.W' a]⟩
  have base {a} (m : a ∈ A) : o (γ.defect ·.W a) ∧ o (fun d => γ.defect (d.W ∪ .ker d.u) a) ∧ o (γ.defect ·.W' a) ∧ o (fun d => γ.dim d.W a - γ.dim (d.W ∪ d.W'.comap d.u) a) ∧
      o fun d => γ.dim (d.W ∪ .ker d.u) a + γ.dim d.W' a - γ.dim (d.W ∪ d.W'.comap d.u) a := by
    and_intros <;> refine ⟨{a}, 1, zero_le_one, by simpa, fun d => ?_⟩ <;> simp only [Finset.sum_singleton, Germs.gap] <;>
      linarith [facts d a, γ.defect_nonneg (W := d.W) (a := a), γ.defect_nonneg (W := d.W') (a := a), γ.defect_nonneg (W := d.W ∪ .ker d.u) (a := a)]
  obtain ⟨s, E, E0, hs, x⟩ : o' fun d => |μ (thick d.W)| := o'.le (o'.mul C0 (o'.sum grid fun a m =>
    o'.le (mul (o := o') (f := (γ.dim ·.W (a ∘ .inl))) ⟨{a ∘ .inl}, 1, zero_le_one, by simpa using inA a m, by simp⟩ (fun _ => γ.dim_nonneg) (D a)) fun d => ((H a m).dim d.W ∅).1)) fun d => (t _).1
  obtain ⟨s', E', E0', hs', y⟩ : o fun d => |μ (thick d.W) - μ (thick d.W ∪ .ker d.u) - μ (thick d.W')| := by
    refine o.le (o.mul C0 (o.sum grid fun a m => ?_)) fun d => (t _).2 _ _
    obtain ⟨n, K, x⟩ := (H a m).defect
    obtain ⟨n', K', y⟩ := (H a m).exact
    have up (q : ℕ) : (fun k => a (.inl k) - c + q) ∈ A := fun k => le_add_of_le_of_nonneg (le_sub_iff_add_le.2 (high a m _)) q.cast_nonneg
    have defect {α : Datum F S → Type} [∀ d, Fintype (α d)] {W : ∀ d, Problem S F (α d)} (h : ∀ a ∈ A, o fun d => γ.defect (W d) a) : o fun d => γ.defect (thick (W d)) a :=
      o.le (mul (o.sum _ fun q _ => h _ (up q)) (fun _ => Finset.sum_nonneg fun _ _ => γ.defect_nonneg) K) fun _ => x _
    have comap (q : ℕ) := o.le (o.add (base (up q)).1 (o.sum .univ fun (T : Finset (Fin (S.width + 1))) _ => (base fun k => le_add_of_le_of_nonneg (up q k) T.card.cast_nonneg).2.2.2.1))
      fun d => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (γ.abs_limit_sub' (Problem.tame_homology _) (Set.subset_union_left (s := d.W) (t := d.W'.comap d.u)))).2
    refine o.le (o.add (o.add (o.add (defect fun _ m => (base m).1) (defect fun _ m => (base m).2.1)) (defect fun _ m => (base m).2.2.1))
      (o.add (o.le (mul (base (inA a m)).2.2.2.1 (facts · _ |>.1) (D a)) fun d => ((H a m).dim _ _).2) (o.le (o.add (mul (o.sum _ fun q _ => o.add (comap q) (base (up q)).2.1)
        (fun _ => Finset.sum_nonneg fun _ _ => add_nonneg γ.defect_nonneg γ.defect_nonneg) K') (mul (base (inA a m)).2.2.2.2 (facts · _ |>.2) (D a))) fun d => y ..))) fun d => ?_
    simp only [Germs.gap, dim_thick_comap, thick_ker]; linarith
  exact ⟨s ∪ s', E + E', by positivity, Finset.forall_mem_union.2 ⟨hs, hs'⟩, fun W => ⟨sum_grow (fun _ => γ.dim_nonneg) (x ⟨W, 0, W⟩) (by simp) (by simpa) (by positivity),
    fun u W' => by beta_reduce; rw [thick_ker]; exact sum_grow (p ⟨W, u, W'⟩) (y ⟨W, u, W'⟩) (by simp) (by simpa) (by positivity)⟩⟩

end GaussianVarieties.Product
