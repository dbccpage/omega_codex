import Gln.GaussianModel.Varieties.Product.RationalClasses
import Gln.GaussianModel.Varieties.Product.Mean
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function Marked Product
open GaussianFoundations (Site)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R]

def Problem.square (N N' W W' : Problem (S.prod S) F Unit) : Problem ((S.prod S).prod (S.prod S)) F Unit :=
  Prod.map (·.sum .zero) id '' N ∪ Prod.map (Blocks.Mark.sum .zero) id '' N' ∪
    Prod.map (fun m => .sum (.sum (m <| .inl ·) .zero) (.sum (m <| .inr ·) .zero)) id '' W ∪
    Prod.map (fun m => .sum (.sum .zero (m <| .inl ·)) (.sum .zero (m <| .inr ·))) id '' W'

namespace Germs
variable (X : Variety Qbar) [Embedded X S]

variable (γ) in
abbrev Smooth (W : Problem S F Unit) : Prop := SmoothOn S γ W

variable [IsHard (lin F)] [γ.HasSections] {W : Problem S F Unit}

theorem Smooth.regular (h : γ.Smooth W) : ∃ a, γ.RegularFrom a W := ⟨_, h.flat.regular.choose_spec⟩

theorem Smooth.eventually_dim (h : γ.Smooth W) (a₀ : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ (g : Sym) (N : Problem S F Unit) (A : Set Site), γ.RegularFrom a₀ N → N.LiesOn A →
    (W.map (g • ·)).LiesOn Aᶜ → γ.dim (N ∪ W.map (g • ·)) (fun _ => b) = Λ.dot (γ.cl X N) (Λ.line X γ (fun _ => b) * γ.cl X W) ∧ γ.defect (N ∪ W.map (g • ·)) (fun _ => b) = 0 :=
  h.flat.eventually_dim X a₀

theorem Smooth.eventually_square {W W' : Problem (S.prod S) F Unit} (h : γ.Smooth W) (h' : γ.Smooth W') (a₀ : ℕ) : ∀ᶠ b : ℕ in atTop,
    ∀ (g g' : Sym) (N N' : Problem (S.prod S) F Unit) (A : Fin 4 → Set Site), γ.RegularFrom a₀ N → γ.RegularFrom a₀ N' → Pairwise (fun i j => Disjoint (A i) (A j)) →
      N.LiesOn (A 0) → N'.LiesOn (A 1) → (W.map (g • ·)).LiesOn (A 2) → (W'.map (g' • ·)).LiesOn (A 3) →
        γ.dim (N.square N' (W.map (g • ·)) (W'.map (g' • ·))) (fun _ => b) = Λ.dot (Λ.comp (Λ.line _ γ (fun _ => b) * γ.cl (X.prod X) W')
          (Λ.comp (γ.cl (X.prod X) N) (Λ.transpose (Λ.line _ γ (fun _ => b) * γ.cl (X.prod X) W)))) (γ.cl (X.prod X) N') := by
  have inv (m) : (middleIso S).mark ((middleIso S).mark m) = m := funext (by rintro ((_ | _) | _ | _) <;> rfl)
  obtain ⟨m, H⟩ := h.inl.reindex _ _ inv
  obtain ⟨m', H'⟩ := h'.inl.inr.reindex _ _ inv
  obtain ⟨n, outer⟩ := γ.exists_defect_outer (S := S.prod S) (T := S.prod S)
  filter_upwards [eventually_ge_atTop (a₀ + ⌈n⌉₊ + 1 + m + 1 + m' + 1)] with b l g g' N N' A r r' d
  rw [← copy_smul, ← copy_smul]
  intro l₀ l₁ l₂ l₃
  let Z := (X.prod X).prod (X.prod X)
  have ro : γ.RegularFrom (a₀ + ⌈n⌉₊ + 1) (N.outer N') := ⟨(r.1.image2 Set.countable_univ _).union (r'.1.image2 Set.countable_univ _), fun a k =>
    outer (a₀ := fun _ => a₀) (b₀ := fun _ => a₀) (d zero_ne_one) l₀ l₁ r.2 r'.2 a fun j => .trans (by cases j <;> simp <;> linarith [Nat.le_ceil n]) (k j)⟩
  obtain ⟨s, c⟩ := cl_iso Z (iso_relabel (Equiv.prodPUnit Unit).symm _) (ro.1.image _) ro
  rw [show Prod.map id _ '' _ = N.inl _ ∪ N'.inr _ by simp only [Problem.outer, Set.univ_unique, Set.image2_singleton_right, Set.image_union, Set.image_image]; rfl] at s c
  have lies (k) (a : 0 ≠ k) (b : 1 ≠ k) : Problem.LiesOn (N.inl _ ∪ N'.inr _) (A k)ᶜ := by
    rintro _ (⟨w, m, rfl⟩ | ⟨w, m, rfl⟩) i; exacts [(l₀ w m i).mono (d a).subset_compl_right, (l₁ w m i).mono (d b).subset_compl_right]
  obtain ⟨s, c'⟩ := H Z (e := g.toEmbedding) s (lies 2 (by decide) (by decide)) (by rw [compl_compl]; rintro _ ⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, rfl⟩; exact l₂ _ ⟨w, m, rfl⟩)
  obtain ⟨s, c''⟩ := H' Z (e := g'.toEmbedding) (A := (A 3)ᶜ) s (by
    rintro w (m | ⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, rfl⟩) i; exacts [lies 3 (by decide) (by decide) w m i, (l₂ _ ⟨w, m, rfl⟩ i).mono (d (by decide)).subset_compl_right])
    (by rw [compl_compl]; rintro _ ⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, rfl⟩; exact l₃ _ ⟨w, m, rfl⟩)
  refine .trans (congrArg (γ.dim · _) ?_) ((dim_eq Z (s.mono l)).trans ?_)
  · simp only [Problem.square, Problem.map, Problem.reindex, Problem.inl, Problem.inr, Set.image_image]
    refine congrArg₂ _ (congrArg _ ?_) ?_ <;> exact Set.image_congr fun _ _ => Prod.ext (funext (by rintro ((_ | _) | _ | _) <;> rfl)) rfl
  have line : ray Z γ b = Λ.pull (middle X) (Λ.box (ray _ γ b) (ray _ γ b)) := by
    rw [box_ray, Sum.elim_lam_const_lam_const]
    exact (lim_ray γ Z b).unique ((lim_ray γ Z b).pull _) fun i => by rw [ClassSpace.pull_twist, map_zsmul, deg_unit isMap_middle, ClassSpace.pull_one]
  obtain ⟨x, y⟩ := cl_inl (X.prod X) (X.prod X) h.regular.choose_spec
  obtain ⟨x', y'⟩ := cl_inr (X.prod X) (X.prod X) h'.regular.choose_spec
  rw [c'', c', c, (isCycle r).cl_outer _ _ (isCycle r') (d zero_ne_one) l₀ l₁, x.cl_reindex isMap_middle, x'.cl_reindex isMap_middle, y, y', line, ← Λ.app_tensor, ← Λ.dot_box, Λ.dot_def,
    ← pull_middle, ray, Int.cast_natCast]
  simp only [Λ.box_def, map_mul]; exact congrArg _ (by ring)

variable (γ) in
theorem span_smooth : Submodule.span ℝ (γ.cl X '' {W : Problem S F Unit | γ.Smooth W}) = γ.rational X := span_smoothOn S γ X

variable {F' : Type} [OpField F'] [Algebra Qbar F'] {γ' : Germs F' R} (φ : γ.Hom γ')

theorem exists_opposite {x : Λ X γ} (h : x ∈ γ.rational X) : ∃ (n : ℕ) (c : Fin n → ℝ) (W : Fin n → Problem S F Unit),
    (∀ k, 0 ≤ c k ∧ Stays S φ (W k)) ∧ x + ∑ k, c k • γ.cl X (W k) ∈ Submodule.span ℝ (.range (ray X γ)) := by
  obtain ⟨Q, q⟩ := (γ.rational X).exists_isCompl
  let E := Submodule.span ℝ (.range (ray X γ))
  let C : Submodule NNReal (Λ X γ) := .span _ (γ.cl X '' {W : Problem S F Unit | Stays S φ W}) ⊔ (E ⊔ Q).restrictScalars _
  have conv : Convex ℝ (C : Set (Λ X γ)) := fun _ a _ b s t x y _ => C.add_mem (C.smul_mem ⟨s, x⟩ a) (C.smul_mem ⟨t, y⟩ b)
  have key (ℓ : Λ X γ →ₗ[ℝ] ℝ) (h : ∀ y ∈ C, 0 ≤ ℓ y) : ℓ = 0 := by
    have z : E ⊔ Q ≤ ℓ.ker := fun y m => le_antisymm (by simpa using h _ (Submodule.mem_sup_right ((E ⊔ Q).neg_mem m))) (h _ (Submodule.mem_sup_right m))
    refine LinearMap.ker_eq_top.1 (top_unique (q.codisjoint (span_stays S X φ ▸ Submodule.span_le.2 (Set.image_subset_iff.2 fun W s => ?_)) (le_sup_right.trans z)))
    exact eq_zero_of_nonneg (fun B s => h _ (Submodule.mem_sup_left (Submodule.subset_span ⟨B, s, rfl⟩))) (fun t => z (Submodule.mem_sup_left (Submodule.subset_span ⟨t, rfl⟩))) (Smooth.regular s.1).choose_spec
  have : -x ∈ C := interior_subset <| by_contra fun n => by
    obtain ⟨f, z, l⟩ := geometric_hahn_banach_of_nonempty_interior_point conv n <| conv.interior_nonempty_iff_affineSpan_eq_top.2 <| top_unique fun y _ => by
      rw [← SetLike.mem_coe, ← Set.insert_eq_of_mem (s := (C : Set (Λ X γ))) C.zero_mem, affineSpan_insert_zero]
      exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ m => LinearMap.congr_fun (key ℓ fun y k => ((Submodule.mem_dualAnnihilator _).1 m y (Submodule.subset_span k)).ge) y
    refine z (ContinuousLinearMap.coe_injective (neg_eq_zero.1 (key _ fun y m => neg_nonneg.2 (not_lt.1 fun p => ?_))))
    obtain ⟨n, k⟩ := exists_lt_nsmul p (f (-x))
    exact k.not_ge (map_nsmul f n y ▸ l _ (nsmul_mem m n))
  obtain ⟨y, a, _, b', e⟩ := Submodule.mem_sup.1 this
  obtain ⟨u, b, v, m, rfl⟩ := Submodule.mem_sup.1 (show _ ∈ E ⊔ Q from b')
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 a
  choose W s k using (y · |>.2)
  replace e : v = -(x + ∑ k, (c k : ℝ) • γ.cl X (W k) + u) := by simp only [k, ← NNReal.smul_def]; linear_combination e
  refine ⟨n, (c ·), W, fun k => ⟨(c k).2, s k⟩, (E.add_mem_iff_left b).1 (E.neg_mem_iff.1 ?_)⟩
  rw [← e, Submodule.disjoint_def.1 q.disjoint v (e ▸ neg_mem (add_mem (add_mem h (sum_mem fun k _ => Submodule.smul_mem _ _ (cl_mem (Smooth.regular (s k).1).choose_spec)))
    (Submodule.span_le.2 (Set.range_subset_iff.2 ray_mem) b))) m]
  exact zero_mem _

theorem Smooth.exists_opposite {W : Problem (S.prod S) F Unit} (h : γ.Smooth W) : ∃ (n : ℕ) (c : Fin n → ℝ) (W' : Fin n → Problem (S.prod S) F Unit),
    (∀ k, 0 ≤ c k ∧ Stays (S.prod S) φ (W' k)) ∧ γ.cl (X.prod X) W + ∑ k, c k • γ.cl (X.prod X) (W' k) ∈
      Submodule.span ℝ (Set.image2 (Λ.box · ·) (γ.rational X : Set (Λ X γ)) (γ.rational X : Set (Λ X γ))) :=
  have ⟨n, c, W', a, b⟩ := Germs.exists_opposite (X.prod X) φ (cl_mem h.regular.choose_spec)
  ⟨n, c, W', a, Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨_, ray_mem t, _, ray_mem t, (box_ray t t).trans (by rw [Sum.elim_lam_const_lam_const])⟩) b⟩

variable {X} in
theorem line_mem (a : ℕ) : Λ.line X γ (fun _ => a) ∈ γ.rational X := by simpa [ray] using ray_mem (X := X) (γ := γ) a

export Product (mul_mem box_mem Δ_mem transpose_mem app_mem comp_mem)

variable (γ) in
theorem exists_omega : ∃ a₁ a₂ : ℕ, ∃ u ∈ γ.rational X, IsUnit u ∧ ∀ (a₀ a : ℕ) (N : Problem S (UltraPower R γ.filter) Unit) (c : ℝ) f, a₀ + a₂ ≤ a → γ.all.RegularFrom a₀ N → 0 < c →
    (∀ (s : Finset S.Spot) (w : Option S.Spot → _) A, N.LiesOn A → Lies Aᶜ w →
      γ.all.dim (N ∪ (fun j => (j.elim .zero (·.mark), fun _ => w j)) '' s.insertNone) (fun _ => a) = c * pair s w f) →
    γ.all.RegularFrom a₁ (.ofTuple 1 f) ∧
      c • Λ.cast γ.all γ (γ.all.cl X (.ofTuple 1 f)) + u * Λ.line X γ (fun _ => a) * Λ.cast γ.all γ (γ.all.cl X N) = γ.all.dim N (fun _ => a) • 1 := by
  obtain ⟨V, v, unit, l, h⟩ := exists_jets γ X
  obtain ⟨b, E⟩ := (eventually_estimates S γ.all).exists
  obtain ⟨M, H⟩ := (eventually_cl_pushed γ X X).exists
  refine ⟨b, b + M, v, (jets_mem l h).2, unit, fun a₀ a N c f le r c0 type => ?_⟩
  have := r.1.to_subtype
  obtain ⟨A, count, lies⟩ := exists_lies fun w : N => w.1.2
  replace lies : N.LiesOn A := fun w m k => (lies.apply ⟨w, m⟩).apply k
  obtain ⟨e, off⟩ := Angles.Exact.exists_onto_compl count
  replace off := Set.range_subset_iff.1 off.le
  have shows := shows_of_type (γ := γ) (N := N) (a := fun _ => a) (c := c) (f := f) fun s w => by
    have copy (e) : (Omega.piece (·.mark) s w).map (copyAlong e) = Omega.piece (·.mark) s (copyAlong e <| w ·) := by simp only [piece_eq]; exact Set.image_image ..
    obtain ⟨p, q, x, y⟩ := exists_apart Angles.Exact.halves (liesOn_copy (Omega.piece (·.mark) s w) off) lies
    have k := type s (copyAlong e <| w ·) A lies (lies_pi.2 fun _ => (lies_copyAlong ..).mono (Set.range_subset_iff.2 off))
    rw [← piece_eq, ← copy, ← Product.dim_copy _ _ p, Problem.map, Set.image_union] at k
    rw [← Product.dim_copy _ _ q, Problem.map, Set.image_union, ← pair_copy e (1 : Sym).toEmbedding]
    simp only [copy_smul, one_smul]
    exact (congrArg (γ.all.dim · _) (congrArg₂ _ y (x.trans (congrArg _ (copy _))))).symm.trans k
  have r' : γ.all.RegularFrom a₀ (N.map evens) := (regular_copy _ r.1).2 r
  have eq : joint (·.mark) (fun k : N => k.1.1) some (fun p : S.Spot => p.dual 1) (·.1.2 ()) (fun _ (_ : Unit) => evens 1) = thick (N.map evens) := by
    ext; simp [joint, thick, diagonal, Problem.inl, Problem.map, comp_def, Set.image_image]
  have eq' : pushed some (fun p : S.Spot => p.dual 1) f (fun _ (_ : Unit) => evens 1) = (Problem.ofTuple 1 f).map evens := by
    rw [Problem.ofTuple, Problem.map_range]; ext; simp [pushed, Option.exists]
  have rP : γ.all.RegularFrom b (pushed some (fun p : S.Spot => p.dual 1) f fun _ (_ : Unit) => evens 1) := ⟨Set.countable_range _, fun d k =>
    (nonpos_of_mul_nonpos_right ((shows.push _ _ _ d).2 fun v h => eq ▸ (regular_thick E r').2 v (le_trans (Sum.rec (fun _ => show (a₀ + b : ℝ) ≤ a from mod_cast (by omega : a₀ + b ≤ a)) k) h)) c0).antisymm γ.all.defect_nonneg⟩
  replace H := H (b := a₀ + b) _ _ (fun _ _ => 1) shows (by omega) (eq ▸ (regular_thick E r').1) rP
  rw [eq'] at H rP
  replace rP := (regular_copy _ (Set.countable_range _)).1 rP
  refine ⟨rP, (Λ.cast γ γ.all).injective ?_⟩
  rw [eq, cl_thick X r', (cl_diagonal X (lim_cast l) h).2] at H
  erw [((isCycle rP).cl_copy X _).2, ((isCycle r).cl_copy X _).2] at H
  rw [map_add, map_smul, map_smul, cast_mul, cast_mul, cast_one, dim_eq X (r.mono (by omega)), ← Int.cast_natCast a, ← ray, cast_ray]
  refine (congrArg (· + _) H).trans (eq_sub_iff_add_eq.1 ?_)
  rw [mul_assoc (Λ.cast _ _ v), ← Λ.app_mult (a := Λ.cast _ _ v), ← one_mul (ray X γ.all a * γ.all.cl X N), ← Λ.dot_def, ← Λ.app_box]
  simp only [Λ.app_def, ← map_sub, Λ.box_def, map_one, map_mul, show Λ.cast γ γ.all (Λ.cast γ.all γ (γ.all.cl X N)) = γ.all.cl X N from rfl]
  exact congrArg _ (by ring)

end Germs
end GaussianVarieties
