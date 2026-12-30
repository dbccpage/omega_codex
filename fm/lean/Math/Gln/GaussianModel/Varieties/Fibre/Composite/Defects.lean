import Gln.GaussianModel.Varieties.Fibre.Generic.IntersectionNumber
import Gln.GaussianModel.Varieties.WeilCohomology.ActionOnClasses

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound Finset GaussianVarieties.Class Transfer

variable {F R α β ι J D E : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] [Fintype β] {γ : Germs F R} {l : Filter J}

variable (l) in
structure Exhausts (V : J → Set D) (W : Set D) : Prop where
  finite (j) : (V j).Finite
  sub (j) : V j ⊆ W
  all : ∀ w ∈ W, ∀ᶠ j in l, w ∈ V j

theorem exhausts (W : Set D) {f : J → Finset W} (t : Tendsto f l atTop) : Exhausts l (fun j => Subtype.val '' SetLike.coe (f j)) W :=
  ⟨fun _ => (finite_toSet _).image _, by simp, fun w m => (t.eventually_ge_atTop {⟨w, m⟩}).mono fun _ h => ⟨_, singleton_subset_iff.1 h, rfl⟩⟩

namespace Exhausts
variable {V V' : J → Set D} {W W' : Set D} (h : Exhausts l V W)

theorem const (f : W.Finite) : Exhausts l (fun _ => W) W := ⟨fun _ => f, fun _ => le_rfl, fun _ m => .of_forall fun _ => m⟩

include h

theorem image (f : D → E) : Exhausts l (f '' V ·) (f '' W) :=
  ⟨fun j => (h.1 j).image f, fun j => Set.image_mono (h.2 j), fun _ ⟨w, m, e⟩ => (h.3 w m).mono fun _ m => ⟨w, m, e⟩⟩

theorem union (k : Exhausts l V' W') : Exhausts l (fun j => V j ∪ V' j) (W ∪ W') :=
  ⟨fun j => (h.1 j).union (k.1 j), fun j => sup_le_sup (h.2 j) (k.2 j), fun w => Or.rec (fun m => (h.3 w m).mono fun _ => .inl) fun m => (k.3 w m).mono fun _ => .inr⟩

theorem bind {f : D → Set E} (k : ∀ w, (f w).Finite) : Exhausts l (⋃ w ∈ V ·, f w) (⋃ w ∈ W, f w) := ⟨fun j => (h.1 j).biUnion fun w _ => k w,
  fun j => Set.biUnion_subset_biUnion_left (h.2 j), fun _ m => have ⟨w, m, o⟩ := Set.mem_iUnion₂.1 m; (h.3 w m).mono fun _ m => Set.mem_biUnion m o⟩

theorem image2 (f : D → α → E) : Exhausts l (fun j => .image2 f (V j) .univ) (.image2 f W .univ) := by
  simpa only [Set.iUnion_image_left] using h.bind fun w => Set.finite_univ.image (f w)

omit h

theorem outer {V V'} {W : Problem S F α} {W' : Problem T F β} (h : Exhausts l V W) (k : Exhausts l V' W') : Exhausts l (fun j => Problem.outer (V j) (V' j)) (W.outer W') :=
  (h.image2 _).union (k.image2 _)

theorem tendsto [Fintype ι] {V} {W : Problem S F α} (h : Exhausts l V W) {f} {a : ι → _} (t : Problem.Tame f a) : Tendsto (fun j => γ.limit f (V j)) l (𝓝 (γ.limit f W)) :=
  γ.tendsto_limit_of_subset t h.sub h.all

end Exhausts

variable {s : S.ι → ℕ} {W : Problem S F α} {a : S.ι → ℝ}

omit [Fintype α] in
@[simp] theorem stretch_one {F : Type} (W : Problem S F α) : stretch (fun _ => 1) W = W := by simp [stretch, Prod.map]

theorem limit_flaw_one_eq_defect : γ.limit (scaledDefect 1 a) W = γ.defect W a := congrArg (γ.limit · W) (funext₂ (by simp [scaledDefect, Pi.inv_def]))

theorem limit_scaledDefect_nonneg (pos : ∀ k, 0 < s k) : 0 ≤ γ.limit (scaledDefect s a) W := ge_of_tendsto' (γ.tendsto_limit_part (tame_flaw_of_pos pos a) W) fun p =>
  ge_of_tendsto' (γ.tendsto_lift (tame_flaw_of_pos pos a) (W.part_finite p)) fun i => div_nonneg Problem.homology_nonneg (γ.vol_pos S i).le

theorem limit_scaledDefect_range [DecidableEq α] [Fintype J] (pos : ∀ k, 0 < s k) {b : ℕ} (d : S.Divides b) (l : ∀ k, b ≤ a k) (m : J → S.Mark) (f : J → α → F) :
    γ.limit (scaledDefect s a) (stretch (s ·) (.range fun j => (m j, f j))) =
      2 * γ.dim (stretch (s ·) (.range fun j => (cycleMarks α m j, cycleCoefs f j))) (fun k => (a k + (S.width + 1 : ℕ)) * s k) -
        ∑ T : Face S, γ.dim (stretch (s ·) (.range fun j => (m j, f j))) fun k => (a k + #T) * s k := by
  have T {α ι J : Type} [Fintype α] [Fintype ι] [Finite J] {μ} {a : ι → _} (t : Problem.Tame μ a) (m : J → S.Mark) (f : J → α → F) (x : ℕ → J → α → R)
      (h : ∀ j p, ultraMk Qbar R γ.filter (x · j p) = γ.emb (f j p)) :
      Tendsto (fun i => γ.scaled μ (stretch (s ·) (.range fun j => (m j, x i j))) i) γ.filter (𝓝 (γ.limit μ (stretch (s ·) (.range fun j => (m j, f j))))) := by
    simp only [stretch, ← Set.range_comp]; exact γ.tendsto_limit t _ f _ h
  have k (j p) := γ.mk_lift (f j p)
  refine tendsto_nhds_unique (T (tame_flaw_of_pos pos a) m f _ k) ((((T (Problem.tame_size _) _ _ (fun i => cycleCoefs fun j p => γ.lift (f j p) i) fun j p => ?_).const_mul 2).sub
    (tendsto_finsetSum _ fun _ _ => T (Problem.tame_size _) m f _ k)).congr fun i => ?_)
  · refine .trans (congrArg _ (funext fun i => (map_cycleCoefs (Pi.evalRingHom _ i) (fun j p => γ.lift (f j p)) j p).symm)) ?_
    exact (map_cycleCoefs (ultraMk Qbar R γ.filter).toRingHom ..).trans (.trans (congrArg (cycleCoefs · j p) (funext₂ k)) (map_cycleCoefs γ.emb.toRingHom ..).symm)
  have one {α} (P : Problem S R α) : stretch (s ·)⁻¹ (stretch (s ·) P) = P := by simp [stretch_stretch, Pi.mul_def, (pos _).ne']
  have add {α} [Fintype α] (P : Problem S R α) (n : ℕ) (u) : P.size (a · + n) u = rdim R (P.sol u fun k => ceil a u k + n * u k) :=
    congrArg (fun g => rdim R (P.sol u g)) (funext fun _ => .trans (by simp [add_mul]) (Int.ceil_add_intCast ..))
  simp only [Germs.scaled, ← size_shrink pos, scaledDefect, one, ← sum_div]
  rw [homology_eq (u := s * S.units (γ.n i)) d (fun k => mul_pos (pos k) (S.units_pos (γ.pos i) k)) fun k => (Int.cast_le (R := ℝ)).1 (by grw [ceil, ← Int.le_ceil, ← l]; simp [-Blocks.cast_units])]
  simp only [add]; ring

theorem limit_flaw_move_eq_vol_mul_defect [Fintype J] {σ φ} {q b : ℕ} (h : γ.IsSymmetry σ q φ) (d : S.Divides b) (l : ∀ k, b < a k) (m : J → S.Mark) (f : J → α → F) :
    γ.limit (scaledDefect (S.units q) a) (Problem.move σ q φ (.range fun j => (m j, f j))) = S.vol (S.units (q : ℝ)) * γ.defect (.range fun j => (m j, f j)) a := by
  classical
  have pos := S.units_pos (Nat.cast_pos.1 h.pos : 0 < q)
  have eq {α J : Type} (m : J → S.Mark) (f : J → α → F) : Problem.move σ q φ (.range fun j => (m j, f j)) = stretch (fun k => (S.units q k : ℕ)) (.range fun j => ((m j).move σ 1, (φ <| f j ·))) := by
    simp only [Problem.move, stretch, ← Set.range_comp]
    exact congrArg _ (funext fun j => Prod.ext (funext fun k => by by_cases o : S.moving k <;> simp [Blocks.Mark.move, Blocks.units, o]) rfl)
  have dim {α J : Type} [Fintype α] (m : J → S.Mark) (f : J → α → F) (n : ℕ) :
      γ.dim (stretch (fun k => (S.units q k : ℕ)) (.range fun j => ((m j).move σ 1, (φ <| f j ·)))) (fun k => (a k + n) * (S.units q k : ℕ)) =
        S.vol (S.units (q : ℝ)) * γ.dim (.range fun j => (m j, f j)) (a · + n) := by
    rw [← eq, ← h.dim_move _ _ fun k => add_pos_of_pos_of_nonneg (b.cast_nonneg.trans_lt (l k)) n.cast_nonneg]; simp [Pi.mul_def, mul_comm]
  have marks {J : Type} (m : J → S.Mark) (j) : cycleMarks α (fun j => (m j).move σ 1) j = (cycleMarks α m j).move σ 1 := funext fun k => by
    obtain ⟨_, j | ⟨_ | k', _⟩⟩ := j <;> by_cases o : S.moving k <;> simp [cycleMarks, Blocks.Mark.move, Blocks.Mark.shift, Blocks.Mark.zero, o]
    obtain rfl | n := eq_or_ne k k' <;> simp [Blocks.Mark.divisor, Blocks.Mark.zero, *]
  have coefs {J : Type} [Fintype J] (f : J → α → F) (j) : cycleCoefs (S := S) (fun j p => φ (f j p)) j = (φ <| cycleCoefs f j ·) := funext fun _ => (map_cycleCoefs φ.toRingHom ..).symm
  have := limit_scaledDefect_range (γ := γ) (s := 1) (fun _ => one_pos) d (l · |>.le) m f
  simp only [Pi.one_apply, Nat.cast_one, stretch_one, mul_one] at this
  rw [← limit_flaw_one_eq_defect, this, eq, limit_scaledDefect_range pos d (l · |>.le)]; simp only [marks, coefs, dim, ← mul_sum]; rw [mul_sub, mul_left_comm]

theorem limit_scaledDefect_move_eq_zero {σ φ} {q b : ℕ} (h : γ.IsSymmetry σ q φ) (d : S.Divides b) (l : ∀ k, b < a k) (z : γ.defect W a = 0) : γ.limit (scaledDefect (S.units q) a) (W.move σ q φ) = 0 := by
  have E : Exhausts atTop (fun p => (W.part p).move σ q φ) (W.move σ q φ) := (exhausts W tendsto_id).image _
  have := (γ.tendsto_defect_part W a).const_mul (S.vol (S.units (q : ℝ)))
  rw [z, mul_zero] at this
  refine tendsto_nhds_unique (E.tendsto (tame_flaw_of_pos (S.units_pos (Nat.cast_pos.1 h.pos)) a)) (this.congr fun p => ?_)
  rw [show W.part p = .range fun j : p => (j.1.1.1, j.1.1.2) from Set.image_eq_range .., limit_flaw_move_eq_vol_mul_defect h d l]

theorem defect_eq_zero_of_limit_flaw (pos : ∀ k, 0 < s k) {b : ℝ} (h : ∀ a, (∀ k, b ≤ a k) → γ.limit (scaledDefect s a) W = 0) (l : ∀ k, s k * b ≤ a k) : γ.defect W a = 0 := by
  classical
  let f (p : Face S × Fin (S.width + 2)) (k) : ℝ := (a k + #p.1) / s k + p.2
  let C := Jets.loss (Fin (S.width + 1)) 1 * 2 ^ (S.width + 1)
  have := (tendsto_finsetSum univ fun p _ => γ.tendsto_limit_part (tame_flaw_of_pos pos (f p)) W).const_mul C
  rw [sum_eq_zero fun p _ => h _ fun k => le_add_of_le_of_nonneg ((le_div_iff₀' (Nat.cast_pos.2 (pos k))).2 (le_add_of_le_of_nonneg (l k) (by simp))) (by simp), mul_zero] at this
  refine (le_of_tendsto_of_tendsto' (γ.tendsto_defect_part W a) this fun t => le_of_tendsto_of_tendsto' (γ.tendsto_lift (Problem.tame_homology a) (W.part_finite t))
    ((tendsto_finsetSum _ fun p _ => γ.tendsto_lift (tame_flaw_of_pos pos _) (W.part_finite t)).const_mul C) fun i => ?_).antisymm γ.defect_nonneg
  simp only [Germs.scaled, ← sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (γ.vol_pos S i).le
  generalize Problem.map _ (W.part t) = P, S.units (γ.n i) = u
  obtain ⟨v, o⟩ := exists_add_of_le (show u ≤ s * u from fun k => Nat.le_mul_of_pos_left _ (pos k))
  have r (v j) : (solutionGradedModule P u).Raises (intCastVector₂ v) (S.reduce (S.axes Qbar v j)) := Jets.GradedSubspaceAction.raises _ (((S.embedded Qbar).axes v).mem j)
  refine (defect_eq_homology rfl _).ge.trans (((solutionGradedModule P u).defect_le (c := 1) (ε := ∑ p, scaledDefect s (f p) P u) (r (s * u)) (r u) (fun j => ⟨j, _, (show 1 • intCastVector₂ (s * u) - intCastVector₂ u = intCastVector₂ v by ext; simp [o, intCastVector₂]).symm ▸ r v j,
    (pow_one _).trans (o ▸ axes_add (e := S.embedded Qbar) u v j)⟩) fun T q m => le_of_eq_of_le (.trans (congrArg _ (funext fun k => ?_)) (defect_eq_homology (sol_shrink pos ..) _))
      (single_le_sum (f := fun p => scaledDefect s (f p) P u) (fun _ _ => Problem.homology_nonneg) (mem_univ (T, ⟨q, by simp at m; omega⟩)))).trans_eq (by simp [C, mul_assoc]))
  refine .trans (by simp [add_assoc, intCastVector₂]) ((Int.ceil_add_intCast (a k * u k) (#T * u k + q * (s k * u k))).symm.trans (congrArg _ ?_))
  have := pos k; simp [f]; field_simp; ring

theorem dimAt_eq_chi [IsHard (lin R)] [AlgClosed R] (Y) [Embedded Y S] (pos : ∀ k, 0 < s k) {b : ℕ} (h : ∀ a, (∀ k, (b : ℝ) ≤ a k) → γ.limit (scaledDefect s a) (stretch (s ·) W) = 0) :
    γ.dimAt s W b = Λ.chi (unitLineBundle Y s γ b * γ.cl Y (stretch (s ·) W)) / S.vol (s ·) := by
  have := γ.dim_eq_chi Y (a := spot s b) fun a l => defect_eq_zero_of_limit_flaw pos h fun k => (mul_comm ..).trans_le (l k)
  replace this := (limit_stretch (Problem.tame_size (spot s b)) _).trans this
  refine congrArg (· / _) (.trans (congrArg (γ.limit · W) (funext₂ fun P u => ?_)) (this.trans ?_))
  · exact congrArg (fun U : Submodule R (Row R α S) => rdim R U) ((congrFun (sol_stretch (r := (s ·)) (u := u) (v := s * u) (by simp) P) _).symm.trans (congrArg _ (ceil_spot b u).symm))
  · exact congrArg (fun a => Λ.chi (Λ.line Y γ a * _)) (funext fun _ => by rw [spot, ← Nat.cast_mul, Int.ceil_natCast]; simp)

variable (γ) in
theorem exists_regular (a : ℕ) (z : ∀ b : S.ι → ℝ, (∀ k, a ≤ b k) → γ.defect W b = 0) :
    ∃ b : ℝ, ∀ {σ φ} {q : ℕ}, γ.IsSymmetry σ q φ → ∀ a, (∀ k, S.units (q : ℝ) k * b ≤ a k) → γ.defect (W.move σ q φ) a = 0 :=
  have ⟨b, d, l⟩ := (S.eventually_divides.and (eventually_ge_atTop a)).exists
  ⟨b + 1, fun h _ k => defect_eq_zero_of_limit_flaw (b := b + 1) (S.units_pos (Nat.cast_pos.1 h.pos))
    (fun a k => limit_scaledDefect_move_eq_zero h d (fun j => (lt_add_one _).trans_le (k j)) (z a fun j => by grw [l, ← k]; simp)) (by simpa using k)⟩

theorem scaledDefect_eq_defect (Y) [e : Embedded Y S] (pos : ∀ k, 0 < s k) {P : Problem S R α} (f : P.Finite) (u) :
    scaledDefect s a P u = defect (rep Y u P) (e.axes (s * u)).form (e.degree (ceil a (s * u))) := by
  have f' : (stretch (s ·)⁻¹ P).Finite := f.image _
  obtain ⟨_, r⟩ := sols_stretch (r := (s ·)⁻¹) (u := s * u) (v := u) (by simp [(pos _).ne']) P ▸ realises_rep Y (s * u) f'
  rw [scaledDefect, ← defect_rep (X := Y) _ f', (realises_rep Y u f).choose_spec.defect, r.defect]

abbrev evenSites : GaussianFoundations.Site ↪ GaussianFoundations.Site := .trans .inr Angles.Exact.halves.toEmbedding
abbrev oddSites : GaussianFoundations.Site ↪ GaussianFoundations.Site := .trans .inl Angles.Exact.halves.toEmbedding

theorem apart : Disjoint (Set.range evenSites) (.range oddSites) := by simp [Set.disjoint_left]

variable (R) in
def halves : Pairing Qbar R R R := ⟨copyAlg Qbar R evenSites, copyAlg Qbar R oddSites, fun a b => (Lies.apart (lies_copyAlong _ a) (lies_copyAlong _ b) apart).commute⟩

theorem tendsto_outer [Fintype ι] {μ} {a : ι → _} (t : Problem.Tame μ a) {V : Problem T F β} (f : W.Finite) (f' : V.Finite) :
    Tendsto (fun i => γ.scaled μ (((W.map (γ.lift · i)).map Marked.evens).outer ((V.map (γ.lift · i)).map Marked.odds)) i) γ.filter
      (𝓝 (γ.limit μ ((W.map Marked.evens).outer (V.map Marked.odds)))) := by
  classical
  have := f.to_subtype; have := f'.to_subtype
  have {K : Type} [Zero K] (x y : F → K) : (W.map x).outer (V.map y) = .range fun j : W × β ⊕ V × α => (j.elim (·.1.1.1.inl T) (·.1.1.1.inr S),
      j.elim (fun j p => if p.2 = j.2 then x (j.1.1.2 p.1) else 0) fun j p => if p.1 = j.2 then y (j.1.1.2 p.2) else 0) := by
    ext; simp [Problem.outer, Problem.map, Set.image2_image_left]
  have k {S α} (W : Problem S F α) (x : F → R) (y : R → R) : (W.map x).map y = W.map (y ∘ x) := Set.image_image ..
  simp only [k, this, Function.comp]
  refine γ.tendsto_limit t _ _ (fun (j : W × β ⊕ V × α) p i => j.elim (fun j p => if p.2 = j.2 then Marked.evens (γ.lift (j.1.1.2 p.1) i) else 0)
    (fun j (p : α × β) => if p.1 = j.2 then Marked.odds (γ.lift (j.1.1.2 p.2) i) else 0) p) ?_
  rintro (j | j) p <;> exact γ.mk_ite _ (γ.mk_copy _ (γ.mk_lift _))

theorem rep_eq (Y) [e : Embedded Y S] (pos : ∀ k, 0 < s k) {P : Problem S R α} (f : P.Finite) (a) (p : ℤ) (u) : letI g := e.degree (ceil a (s * u)) + p • e.unit (s * u)
    defect (rep Y u P) (e.axes (s * u)).form g = scaledDefect s (a · + p) P u ∧ dim (rep Y u P) g = Problem.size (fun k => (a k + p) * s k) P u := by
  rw [show e.degree (ceil a (s * u)) + p • e.unit (s * u) = e.degree (ceil (a · + p) (s * u)) by rw [ceil_add a fun _ => p, map_add]; exact congrArg _ (map_zsmul ..).symm,
    ← scaledDefect_eq_defect Y pos f, ← size_shrink pos, Problem.size, sol_shrink pos, (realises_rep Y u f).choose_spec.dim]
  have (g : S.ι → ℤ) : Omega.rows S R α g ⊓ sols u P = P.sol u g := by ext; simp [Problem.mem_sol, mem_sols, Omega.rows]
  exact ⟨rfl, realModuleDim_congr (.ofEq _ _ (this _))⟩

set_option maxHeartbeats 800000 in
variable (R S T) in
theorem exists_flaw_outer_bound : ∃ (n : ℕ) (C : ℝ), ∀ {α β : Type} [Fintype α] [Fintype β] {P : Problem S R α} {Q : Problem T R β} {s u : (S.prod T).ι → ℕ}, (∀ k, 0 < s k) → (∀ k, 0 < u k) →
    P.Finite → Q.Finite → ∀ a, scaledDefect s a ((P.map Marked.evens).outer (Q.map Marked.odds)) u ≤ C * ∑ p ∈ Icc (-n : ℤ) n ×ˢ Icc (-n : ℤ) n,
      (scaledDefect (s ∘ .inl) (fun k => a (.inl k) + p.1) P (u ∘ .inl) * Q.size (fun k => (a (.inr k) + p.2) * (s ∘ .inr) k) (u ∘ .inr) +
        scaledDefect (s ∘ .inr) (fun k => a (.inr k) + p.2) Q (u ∘ .inr) * P.size (fun k => (a (.inl k) + p.1) * (s ∘ .inl) k) (u ∘ .inl)) := by
  obtain ⟨n, C, _, H⟩ := Class.exists_defect_box (S.var Qbar) (T.var Qbar) R
  refine ⟨n, C, fun {α β _ _ P Q s u} pos o f f' a => ?_⟩
  refine (scaledDefect_eq_defect ((S.var Qbar).prod (T.var Qbar)) pos (finite_outer (f.image _) (f'.image _)) _).trans_le <|
    H (exists_outer (X := S.var Qbar) (Y := T.var Qbar) (halves R) o f f').choose_spec (s * u) _ _ _ fun p q o o' => ?_
  have x := rep_eq (S.var Qbar) (s := s ∘ .inl) (fun _ => pos _) f (a <| .inl ·) p (u ∘ .inl)
  have y := rep_eq (T.var Qbar) (s := s ∘ .inr) (fun _ => pos _) f' (a <| .inr ·) q (u ∘ .inr)
  have z {S T α β} [Fintype α] [Fintype β] {P : Problem S R α} {Q : Problem T R β} {s a u b v} : 0 ≤ scaledDefect s a P u * Q.size b v := mul_nonneg Problem.homology_nonneg (realModuleDim_nonneg ..)
  refine max_le_iff.1 (le_trans ?_ (single_le_sum (fun _ _ => add_nonneg z z) (mk_mem_product (mem_Icc.2 (abs_le.1 o)) (mem_Icc.2 (abs_le.1 o')))))
  exact (congrArg₂ max (congrArg₂ (· * ·) x.1 y.2) (congrArg₂ (· * ·) y.1 x.2)).trans_le (max_le_add_of_nonneg z z)

set_option maxHeartbeats 800000 in
variable (γ S T) in
theorem exists_tendsto_flaw_outer_zero : ∃ n : ℝ, ∀ {α β J : Type} [Fintype α] [Fintype β] {l : Filter J} {V V'} {W : Problem S F α} {W' : Problem T F β} {s a₀}, (∀ k, 0 < s k) →
    Exhausts l V W → Exhausts l V' W' → (∀ a, (∀ k, a₀ ≤ a k) → γ.limit (scaledDefect (s ∘ .inl) a) W = 0) → (∀ a, (∀ k, a₀ ≤ a k) → γ.limit (scaledDefect (s ∘ .inr) a) W' = 0) →
    ∀ a, (∀ k, a₀ + n ≤ a k) → Tendsto (fun j => γ.limit (scaledDefect s a) ((Problem.map Marked.evens (V j)).outer (Problem.map Marked.odds (V' j)))) l (𝓝 0) := by
  obtain ⟨n, C, H⟩ := exists_flaw_outer_bound R S T
  refine ⟨n, fun {α β J _ _ l V V' W W' s a₀} pos E E' z z' a le => ?_⟩
  let I := Icc (-n : ℤ) n ×ˢ Icc (-n : ℤ) n
  have t (p : ℤ) := tame_flaw_of_pos (R := R) (α := α) (s := s ∘ .inl) (fun _ => pos _) fun k => a (.inl k) + p
  have t' (p : ℤ) := tame_flaw_of_pos (R := R) (α := β) (s := s ∘ .inr) (fun _ => pos _) fun k => a (.inr k) + p
  have d (p : ℤ) := Problem.tame_size (R := R) (α := α) fun k => (a (.inl k) + p) * (s ∘ .inl) k
  have d' (p : ℤ) := Problem.tame_size (R := R) (α := β) fun k => (a (.inr k) + p) * (s ∘ .inr) k
  have lim := (tendsto_finsetSum I fun p _ => ((E.tendsto (γ := γ) (t p.1)).mul (E'.tendsto (γ := γ) (d' p.2))).add
    ((E'.tendsto (γ := γ) (t' p.2)).mul (E.tendsto (γ := γ) (d p.1)))).const_mul C
  have high (k) {p : ℤ} (m : p ∈ Icc (-n : ℤ) n) : a₀ ≤ a k + p := by linarith [le k, show (-n : ℝ) ≤ p from mod_cast (mem_Icc.1 m).1]
  rw [sum_eq_zero fun p m => by rw [z _ fun _ => high _ (mem_product.1 m).1, z' _ fun _ => high _ (mem_product.1 m).2]; simp, mul_zero] at lim
  refine squeeze_zero (fun _ => limit_scaledDefect_nonneg pos) (fun j => le_of_tendsto_of_tendsto' (tendsto_outer (tame_flaw_of_pos pos a) (E.1 j) (E'.1 j)) ((tendsto_finsetSum I fun p _ =>
    ((γ.tendsto_lift (t _) (E.1 j)).mul (γ.tendsto_lift (d' _) (E'.1 j))).add ((γ.tendsto_lift (t' _) (E'.1 j)).mul (γ.tendsto_lift (d _) (E.1 j)))).const_mul C) fun i => ?_) lim
  have f : (Problem.map (γ.lift · i) (V j)).Finite := (E.1 j).image _; have f' : (Problem.map (γ.lift · i) (V' j)).Finite := (E'.1 j).image _
  generalize Problem.map (γ.lift · i) (V j) = P, Problem.map (γ.lift · i) (V' j) = P' at f f'
  simp only [Germs.scaled, div_mul_div_comm, mul_comm (T.vol _), ← add_div, ← sum_div]; rw [← mul_div_assoc]
  refine (congrArg (_ / ·) (Fintype.prod_sum_type _)).trans_le (div_le_div_of_nonneg_right ?_ (mul_pos (γ.vol_pos S i) (γ.vol_pos T i)).le)
  exact H pos ((S.prod T).units_pos (γ.pos i)) f f' a

end GaussianVarieties.Fibre.Generic
