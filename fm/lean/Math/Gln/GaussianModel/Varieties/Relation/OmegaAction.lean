import Gln.GaussianModel.Varieties.Relation.LargeDegree

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct
open RamanujanBound (IsHard copyAlong)
variable {S : Blocks} {F R J α κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype κ]

namespace Omega
variable {n : ℕ} {g : S.ι → ℤ} {P : Problem S R α}

theorem mul_mem_solutions {θ θ' : R → R} {c} (h : ∀ w ∈ P, ∀ a, c * θ' (w.2 a) = θ (w.2 a) * c) (f : S.Ring) {v} (m : v ∈ solutions n θ P) :
    (v · * c ⊗ₜ f) ∈ solutions n θ' P := mem_solutions.2 fun w k => by
  rw [show ∑ a, v a * c ⊗ₜ f * θ' (w.2 a) ⊗ₜ 1 = (∑ a, v a * θ (w.2 a) ⊗ₜ 1) * 1 ⊗ₜ f * c ⊗ₜ 1 by simp [Finset.sum_mul, mul_assoc, h w k]]
  exact mul_mem _ (mem_baseChange.2 fun l => (slice_mul l _ f).symm ▸ Ideal.mul_mem_right _ _ (mem_baseChange.1 (mem_solutions.1 m w k) l))

theorem closed_solutions {θ} (f : S.Ring) (v) : v ∈ solutions n θ P → mul R α f v ∈ solutions n θ P := mul_mem_solutions (by simp) f

theorem hom_copy (fin : P.Finite) (e) : hom (mul R α <| axis S n ·) (terms n (solutions n (copyAlong e) P) g) = P.homology (S.units n) g := by
  have := fin.to_subtype
  obtain ⟨u, h⟩ := exists_conj_copy e fun p : P × α => p.1.1.2 p.2
  let L (u : Rˣ) := (LinearMap.mulRight R (u.1 ⊗ₜ[Qbar] (1 : S.Ring))).compLeft α
  have inv (u v) : L u⁻¹ (L u v) = v := funext fun _ => by simp [L, mul_assoc, ← Algebra.TensorProduct.one_def]
  conv_rhs => rw [← show P.map id = P from Set.image_id _, homology_eq]
  refine (hom_map (j := L u) (Function.LeftInverse.injective (inv u)) (fun _ _ => funext fun _ => by simp [L, mul_assoc]) _).symm.trans (congrArg (hom _) (funext fun T => le_antisymm ?_ ?_))
  · rintro _ ⟨v, m, rfl⟩; exact ⟨fun a t => mul_mem _ (m.1 a t), mul_mem_solutions (fun w k a => h (⟨w, k⟩, a)) 1 m.2⟩
  · exact fun v m => ⟨L u⁻¹ v, ⟨fun a t => mul_mem _ (m.1 a t), mul_mem_solutions (θ := id) (fun w k a => SemiconjBy.units_inv_symm_left (h (⟨w, k⟩, a))) 1 m.2⟩, inv u⁻¹ v⟩

theorem hom_unit (Z : Submodule R (α → R ⊗[Qbar] S.Ring)) :
    hom (fun j => (mul R Unit (axis S n j)).compLeft α) (fun T => cross (terms n ⊤ g T) Z) = hom (mul R α <| axis S n ·) (terms n Z g) :=
  let σ : (α → Unit → R ⊗[Qbar] S.Ring) ≃ₗ[R] α → R ⊗[Qbar] S.Ring := .piCongrRight fun _ => .funUnique ..
  (hom_map (j := σ.toLinearMap) σ.injective (fun _ _ => rfl) _).symm.trans <| congrArg (hom (mul R α <| axis S n ·)) <| funext fun _ => Submodule.ext fun _ =>
    (Submodule.mem_map_equiv _).trans (mem_cross.trans ⟨fun h => ⟨fun a _ => (h.1 a).1 () trivial, h.2 ()⟩, fun h => ⟨fun a => ⟨fun _ _ => h.1 a trivial, trivial⟩, fun _ => h.2⟩⟩)

end Omega

namespace Germs
open Omega
variable {γ : Germs F R} {W W' : Problem S F α} {P : ℕ → Problem S R α} {a₀ N : ℕ} {δ : ℝ} {a b : S.ι → ℝ} {θ : R →ₐ[Qbar] R}

theorem Lifts.tame (h : γ.Lifts W P) {f} {b : κ → S.ι → ℝ} (t : Problem.Tame f b) : Tendsto (fun i => γ.scaled f (P i) i) γ.filter (𝓝 (γ.limit f W)) :=
  Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨s, lt⟩ := (((tendsto_finsetSum .univ fun k _ => (γ.tendsto_dim_part W (b k)).sub_const (γ.dim W (b k))).add
    ((γ.tendsto_limit_part t W).sub_const (γ.limit f W)).abs).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [((tendsto_finsetSum .univ fun k _ => (γ.tendsto_dim_lift (W.part_finite s) (b k)).sub (h.tendsto (b k))).add
    ((γ.tendsto_lift t (W.part_finite s)).sub_const _).abs).eventually_lt_const lt, (eventually_all_finite (W.part_finite s)).2 fun w m => h.mem w (W.part_subset s m)] with i lt sub
  exact lt.trans_le' ((abs_sub_le ..).trans (add_le_add_left ((abs_sub_comm ..).trans_le (γ.abs_scaled_sub t (Set.image_subset_iff.2 sub) i)) _))

variable (γ) in
def NullAt (X : ℕ → Submodule R (α → R ⊗[Qbar] S.Ring)) (a : S.ι → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in γ.filter, hom (mul R α <| axis S (γ.n i) ·) (terms (γ.n i) (X i) (γ.round a i)) ≤ ε * S.volume (γ.n i)

theorem RegularFrom.nullAt (h : γ.RegularFrom a₀ W) (e) (l : ∀ k, a₀ ≤ a k) : γ.NullAt (fun i => solutions (γ.n i) (copyAlong e) (γ.chosenLift W i)) a := fun ε p =>
  (((lifts_honest_of_countable h.1).tame (Problem.tame_homology a)).eventually_le_const ((h.2 a l).trans_lt p)).mono fun i k => by
    rwa [hom_copy ((lifts_honest_of_countable h.1).1 i), ← div_le_iff₀ (γ.volume_pos S i), S.cast_volume]

theorem keeps {X : ℕ → Submodule R (α → R ⊗[Qbar] S.Ring)} (closed : ∀ i f, ∀ v ∈ X i, mul R α f v ∈ X i) (null : ∀ a : S.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.NullAt X a)
    (d : δ ∈ Set.Ioc 0 1) (ha : ∀ k, (a₀ + S.room : ℝ) ≤ a k) (hb : ∀ k, S.room ≤ b k) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in γ.filter, letI n := γ.n i
      hom (fun j => (mul R α (axis S n j)).compLeft _) (fun T => cross (terms n (X i) (γ.round a i) T) (omega (κ := Unit) (γ.round b i) (S.thick n δ) ⊤)) ≤ ε * S.volume n ^ 2 ∧
        hom (mul R _ <| axis S n ·) (terms n (omega (γ.round a i) (S.thick n δ) (X i)) (γ.round b i)) ≤ ε * S.volume n ^ 2 := by
  obtain ⟨B, icc⟩ := (γ.exists_Icc hb).exists
  obtain ⟨m, C, key⟩ := (room_spec S).2.2.2.1 δ d B
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [(eventually_all_finset (.Iic m)).2 fun q _ => null (a · + (q - S.room : ℤ)) (fun k => by push_cast; linarith [ha k, q.cast_nonneg (α := ℝ)]) η p] with i h
  have le : C * S.volume (γ.n i) * (η * S.volume (γ.n i)) ≤ ε * S.volume (γ.n i) ^ 2 := by grw [← lt.le]; linarith
  refine (key _ (γ.pos i) _ (closed i) _ _ (fun q l => ?_) _ (icc i)).imp le.trans' le.trans'
  convert h q (by simpa) using 3
  exact funext fun k => (Int.ceil_add_intCast ..).symm.trans (by simp [round, add_mul, -Blocks.cast_units])

theorem Like.null {X Z : ℕ → Sub S R} (h : γ.Like θ S.room 2 (fun i => (X i).pow (N * S.volume (γ.n i))) Z) (np : 0 < N) (hb : ∀ k, S.room ≤ b k)
    {Y : ℕ → Submodule R (κ → R ⊗[Qbar] S.Ring)} (stable : ∀ i c, ∀ v ∈ Y i, (v · * θ c ⊗ₜ 1) ∈ Y i) :
    letI H (i) (X : Sub S R) := hom (fun j => (mul R κ (axis S (γ.n i) j)).compLeft _) fun T => Omega.cross (terms (γ.n i) (Y i) (γ.round b i) T) X.val
    (∀ ε > 0, ∀ᶠ i in γ.filter, H i (Z i) ≤ ε * S.volume (γ.n i) ^ 2) → ∀ ε > 0, ∀ᶠ i in γ.filter, H i (X i) ≤ ε * S.volume (γ.n i) := fun k ε pos => by
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt (mul_pos (Nat.cast_pos.2 np) pos) (3 * Fintype.card (Finset (Fin (S.width + 1)) × κ) + 1)
  filter_upwards [k η p, h.cross (b := fun (T : Finset (Fin (S.width + 1))) k => b k + T.card) (fun _ k => le_add_of_le_of_nonneg (hb k) (by simp)) p] with i k near
  replace near (t) := abs_le.1 <| near (strand (γ.n i) (terms (γ.n i) (Y i) (γ.round b i)) t) Prod.fst (by rintro _ ⟨v, m, rfl⟩ k; rw [round_add]; exact (m.1 k.1 trivial).1 k.2 trivial) <| by
    rintro c _ ⟨v, m, rfl⟩
    refine ⟨(v · · * θ c ⊗ₜ 1), ⟨fun T t => ⟨fun a _ => mul_mem _ ((m.1 T t).1 a t), stable i c _ (m.1 T t).2⟩, ?_⟩, rfl⟩
    cases t; exacts [rfl, funext₂ fun T k => by
      simpa [Jets.kos_apply, Finset.sum_mul, mul_assoc] using mul_eq_zero_of_left (M₀ := R ⊗[Qbar] S.Ring) (congrFun₂ m.2 T k) (θ c ⊗ₜ 1)]
  have x := (near true).2; have y := (near false).1
  rw [rdim_cross_pow_eq_mul, Nat.cast_mul] at x y
  rw [hom_cross] at k ⊢
  refine le_of_mul_le_mul_left ?_ (mul_pos (Nat.cast_pos.2 np) (γ.volume_pos S i))
  linear_combination k + 2 * x + y + (S.volume (γ.n i) : ℝ) ^ 2 * lt.le

variable [DecidableEq α] [IsHard (lin R)]

section
variable {m m' : S.Spot → S.Mark} (d : δ ∈ Set.Ioc 0 1) (det : Detects S S.room δ m m') {G : Option (S.Spot × α ⊕ W) → F}
include d det

theorem regular_problem (h : γ.RegularFrom a₀ W) (high : ∀ k, (a₀ + S.room : ℝ) ≤ a k) (model : γ.Models (Sum.elim (m' ·.1) (·.1.1)) a N G)
    (big : ∀ i, Module.finrank Qbar (S.sections (γ.round a i)) ≤ N * S.volume (γ.n i)) {e : GaussianFoundations.Site ↪ GaussianFoundations.Site} (apart : ∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (γ.lift (w.2 a))) :
    γ.RegularFrom S.room (problem m W (copyAlong e <| G ·)) := by
  have count := countable_problem (m := m) h.1 (copyAlong e <| G ·)
  refine ⟨count, fun b hb => γ.defect_nonneg.antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε pos => le_of_tendsto ((lifts_honest_of_countable count).tame (Problem.tame_homology b)) ?_)⟩
  refine ((like_omega det (fun k => (le_add_of_nonneg_left a₀.cast_nonneg).trans (high k)) h.1 model big apart ⟨copyAlong e, RamanujanBound.copyAlong_algebraMap⟩).null
    (by simpa using model.1) hb (κ := Unit) (Y := fun _ => ⊤) (by simp) (fun ε p => (keeps (fun _ => closed_solutions) (fun _ => h.nullAt e) d high hb p).mono fun i k =>
      (hom_unit _).trans_le k.2) ε pos).mono fun i k => ?_
  rw [scaled, ← S.cast_volume, div_le_iff₀ (γ.volume_pos S i)]
  exact ((hom_unit _).trans (hom_copy ((lifts_honest_of_countable count).1 i) e)).ge.trans k

end

omit [IsHard (lin R)] in
theorem IsModel.reindex {K : Type} {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {w c} {x : ∀ i, Marked R R J (V i)} {f} (h : γ.IsModel w x c f) (m : K → J) :
    γ.IsModel w (x · |>.reindex m) c (f <| ·.map m) := ⟨h.1, fun s ε p => by
  classical
  refine Eventually.mono (h.2 (s.image m) ε p) fun i k α _ W u => ?_
  convert k α (Prod.map (Option.map m) id '' W) (Conds.uses_iff.2 ⟨u.1.image _, Set.forall_mem_image.2 fun | (none, _), _ => by simp | (some _, _), k => by simpa using ⟨_, u.2 k, rfl⟩⟩) using 4 <;>
    refine congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun r => ?_) <;> rw [mem_sol, mem_sol, Set.forall_mem_image] <;>
    exact and_congr_right' (forall₂_congr fun | (none, _), _ | (some _, _), _ => .rfl)⟩

variable {s : ℕ × ℝ} {steps : List (ℕ × ℝ)}

omit [IsHard (lin R)] [DecidableEq α] [Fintype α] in
theorem models_needed {G : Option (needed W s) → F} {c} (h : γ.Models (·.1) a c G) : γ.Models (Sum.elim (·.1.mark) (·.1.1)) a c (G <| ·.map (needed.of W s)) :=
  IsModel.reindex h (needed.of W s)

theorem IsOmega.like (h : γ.IsOmega W s N W') (count : W.Countable) (l : S.room ≤ s.1) (d : s.2 ∈ Set.Ioc 0 1) (θ) : γ.Like θ S.room 2
    (fun i => (Sub.of (γ.n i) θ (γ.chosenLift W' i)).pow (N * S.volume (γ.n i))) fun i => (Sub.of (γ.n i) θ (γ.chosenLift W i)).Ω (γ.n i) s.1 s.2 := by
  obtain ⟨G, e, model, apart, big, rfl⟩ := h
  convert like_omega ((room_spec S).2.2.1 _ d).symm (fun _ => Nat.cast_le.2 l) count (models_needed model) (fun i => (Nat.le_mul_of_pos_left _ (by simp)).trans (big i))
    (fun w m a => (lies_prod.1 (apart w m a)).2) θ using 2 with i
  rw [show γ.round (fun _ => s.1) i = _ from γ.round_int s.1 i]

theorem Built.like (h : γ.Built S.room W steps N W') (θ) :
    γ.Like θ S.room (steps.length + 1) (fun i => (Sub.of (γ.n i) θ (γ.chosenLift W' i)).pow (N * S.volume (γ.n i) ^ steps.length)) (γ.smoothed W θ steps) := by
  induction steps generalizing N W' with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact .of_equiv (fun _ => (Equiv.prodUnique α (Fin 1)).symm) fun i v => mem_pow.trans (Unique.forall_iff (α := Fin 1))
  | cons s steps ih =>
    obtain ⟨N₁, N₂, W₁, rfl, b, count, l, d, h⟩ := h
    have k := h.like count l d θ
    have k : γ.Like .. := ⟨k.1.pow N₁ steps.length, k.2.pow N₁ steps.length⟩
    rw [add_comm] at k
    refine .trans (.trans (.trans ?_ k) ?_) ⟨(ih b).1.Ω l s.2, (ih b).2.Ω l s.2⟩
    · let σ (i) : Fin (N₂ * S.volume (γ.n i)) × Fin (N₁ * S.volume (γ.n i) ^ steps.length) ≃ Fin (N₁ * N₂ * S.volume (γ.n i) ^ (steps.length + 1)) :=
        finProdFinEquiv.trans (finCongr (by ring))
      exact .of_equiv (fun i => (Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (σ i))) fun i v =>
        mem_pow.trans ((σ i).surjective.forall.trans ⟨fun h => mem_pow.2 fun q => mem_pow.2 fun p => h (p, q), fun h p => mem_pow.1 (mem_pow.1 h p.2) p.1⟩)
    · refine .of_equiv (fun i => ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩) fun i v => mem_pow.trans (.trans ?_ mem_omega.symm)
      simp only [mem_omega, forall_and, expand_apply]
      refine and_congr (forall_comm.trans (forall_congr' fun φ => .trans ?_ mem_pow.symm)) ⟨fun h p => h p.2 p.1, fun h j a => h (a, j)⟩
      exact forall_congr' fun j => iff_of_eq (congrArg _ (funext fun a => by simp only [contract_apply]; rfl))

variable [IsHard (lin F)] [γ.HasSections]

theorem RegularFrom.exists_omega (h : γ.RegularFrom a₀ W) (l : a₀ + S.room ≤ s.1) (d : s.2 ∈ Set.Ioc 0 1) : ∃ N > 0, ∃ W', γ.IsOmega W s N W' ∧ γ.RegularFrom S.room W' := by
  have := h.1.to_subtype
  have : Countable (needed W s) := (Set.countable_range _).to_subtype
  obtain ⟨C, bound⟩ := (γ.eventually_finrank_le (S := S) fun _ => s.1).exists
  obtain ⟨N, ⟨G, model⟩, le⟩ := ((tendsto_natCast_atTop_atTop.eventually (γ.eventually_models (a := fun _ => s.1) (Subtype.val : needed W s → _) fun _ =>
    Nat.cast_pos.2 (by have := NeZero.pos S.room; omega))).and (eventually_ge_atTop ((Fintype.card α + 1) * C))).exists
  obtain ⟨T, c, o⟩ := exists_lies fun (w : W) a => (w.1.2 a, γ.lift (w.1.2 a))
  obtain ⟨e, he⟩ := Angles.Exact.exists_onto_compl c
  obtain rfl := compl_eq_comm.1 he.symm
  have big (i) := (Nat.mul_le_mul_left (Fintype.card α + 1) (bound i)).trans ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ le))
  exact ⟨N, by simpa using model.1, _, ⟨G, e, model, fun w m => (o.apply ⟨w, m⟩).apply, big, rfl⟩, regular_problem d ((room_spec S).2.2.1 _ d).symm h (fun _ => mod_cast l)
    (models_needed model) (fun i => (Nat.le_mul_of_pos_left _ (by simp)).trans (big i)) fun w m a => (lies_prod.1 ((o.apply ⟨w, m⟩).apply a)).2⟩

theorem RegularFrom.exists_smoothed (h : γ.RegularFrom a₀ W) {steps : List (ℕ × ℝ)} (ne : steps ≠ []) (first : a₀ + S.room ≤ (steps.getLast ne).1)
    (all : ∀ s ∈ steps, 2 * S.room ≤ s.1 ∧ 0 < s.2 ∧ s.2 ≤ 1) : ∃ N > 0, ∃ W', γ.IsSmoothed S.room W steps N W' := by
  induction steps with
  | nil => cases ne rfl
  | cons s steps ih =>
    obtain ⟨⟨l, d⟩, all⟩ := List.forall_mem_cons.1 all
    obtain ⟨N, p, W₁, b, a, r, le⟩ : ∃ N > 0, ∃ W₁, γ.Built S.room W steps N W₁ ∧ ∃ a, γ.RegularFrom a W₁ ∧ a + S.room ≤ s.1 := by
      cases steps with
      | nil => exact ⟨1, one_pos, W, ⟨rfl, rfl⟩, _, h, first⟩
      | cons => obtain ⟨N, p, W₁, k⟩ := ih (by simp) first all; exact ⟨N, p, W₁, k.built, _, k.1, by omega⟩
    obtain ⟨N', p', W', o, r'⟩ := r.exists_omega le d
    have b : γ.Built S.room W (s :: steps) (N * N') W' := ⟨_, _, _, rfl, b, r.1, by omega, d, o⟩
    exact ⟨_, mul_pos p p', W', r', fun θ => (b.like θ).alike, b⟩

omit [IsHard (lin F)] [γ.HasSections]

theorem IsSmoothed.trans {N' W''} (h : γ.IsSmoothed S.room W steps N W') (k : γ.IsSmoothed S.room W' [s] N' W'') : γ.IsSmoothed S.room W (s :: steps) (N * N') W'' := by
  obtain ⟨_, N₂, _, rfl, ⟨rfl, rfl⟩, o⟩ := k.built
  have b : γ.Built S.room W (s :: steps) (N * (1 * N₂)) W'' := ⟨_, _, _, by simp, h.built, o⟩
  exact ⟨k.1, fun θ => (b.like θ).alike, b⟩

omit [IsHard (lin R)] in
theorem IsSmoothed.points (h : γ.IsSmoothed S.room W steps N W') (ne : steps ≠ []) : ∀ w ∈ W', w.1 = .zero ∨ ∃ p c, w.1 = S.pointMark p c := by
  obtain ⟨s, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨_, _, _, -, -, -, -, -, _, _, -, -, -, rfl⟩ := h.built
  rintro _ ⟨_ | _ | _, rfl⟩; exacts [.inl rfl, .inr ⟨_, _, rfl⟩, .inl rfl]

end Germs
end GaussianVarieties
