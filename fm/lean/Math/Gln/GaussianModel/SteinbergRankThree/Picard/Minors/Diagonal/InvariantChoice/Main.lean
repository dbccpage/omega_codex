import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Norms.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.InvariantChoice.PiecewiseLinearTensors
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.ChamberProduct
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CocycleNumber

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum]

namespace Choice

variable {ι : Type} {v : Corner ι} {F : (ι → Hs) → ℝ}

theorem sees_smul (γ : Γ) {z} : (γ • v).Sees (γ • z) ↔ v.Sees z := by simp [Corner.Sees]

theorem exists_affine {a f} (m : a ∈ affines ι) (p : IsPiecewiseLinear f) (v : Corner ι) :
    ∃ A, IsTensor A ∧ ∀ x y, Together ![v] ![x] → A x y = a x * f y := by
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, .zero, by simp⟩
  | add _ _ _ _ a b => obtain ⟨_, a, d⟩ := a; obtain ⟨_, b, e⟩ := b; exact ⟨_, a.add b, by simp +contextual [d, e, add_mul]⟩
  | smul c _ _ a => obtain ⟨_, a, e⟩ := a; exact ⟨_, a.smul c, by simp +contextual [e, mul_assoc]⟩
  | mem _ m =>
    obtain ⟨i, a, -, rfl⟩ := m
    obtain ⟨S, s⟩ := (finite_star (v i)).exists_finset
    refine ⟨∑ u ∈ S, Real.logb ℓ ‖u.pt.form a‖ • fun x y => x i u * f y,
      Finset.sum_induction _ _ (fun _ _ => .add) .zero fun u _ => .smul _ (.mul (.coord i u) p), fun x y t => ?_⟩
    have k := (x i).finsum_eq (S := S) fun u n => (s u).2 ((t i).mono (Set.pair_subset (.inl ⟨0, rfl⟩) (.inr ⟨0, n⟩)))
    simp [Pos.log, k, Finset.sum_mul, mul_assoc]

theorem exists_of_null (m : F ∈ v.nulls) : ∃ A, IsTensor A ∧ (∀ y, AffineOn (Together ![v] ![·]) (A · y)) ∧
    ∀ z ∈ v.star, F z = A (pos ∘ z) (pos ∘ z) := by
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, .zero, fun _ => (affineOn _).zero_mem, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a, p, d⟩ := a; obtain ⟨_, b, q, e⟩ := b
    exact ⟨_, a.add b, fun y => (p y).add (q y), fun z m => congrArg₂ _ (d z m) (e z m)⟩
  | smul c _ _ a => obtain ⟨_, a, p, e⟩ := a; exact ⟨_, a.smul c, fun y => (p y).mul c, fun z m => congrArg (c * ·) (e z m)⟩
  | mem _ m =>
    obtain ⟨a, m, f, p, e⟩ := m
    obtain ⟨A, t, k⟩ := exists_affine m p v
    refine ⟨A, t, fun y => ⟨_, Submodule.smul_mem _ (f y) m, fun x h => (k x y h).trans (mul_comm ..)⟩, fun z s => (e z s).trans (k _ _ fun i => ?_).symm⟩
    exact (pos (z i)).isSimplex.mono (by rintro _ (⟨j, rfl⟩ | ⟨j, n⟩); exacts [by simpa using (s i).ne', by simpa using n])

theorem smul_mem_nulls [Fintype ι] {γ : Γ} (h : F ∈ (γ • v).nulls) : (fun z => F (unitMat γ • z)) ∈ v.nulls :=
  comp_mem_nulls (γ := fun _ => unitMat γ) (e := id) h

theorem exists_euler (v : Corner (Fin 2)) : ∃ F, IsTensor F ∧ (∀ x y, F x y = F y x) ∧ ∀ z ∈ v.star, F (pos ∘ z) (pos ∘ z) = euler z := by
  obtain ⟨R, r⟩ := v.exists_region
  have t := trop_len (ι := Fin 2) ![1, 0, 0] (by simp) 1
  obtain ⟨f, a, d⟩ := (show Trop firstRoot from (trop_len_vec 0 1).sub t) R
  obtain ⟨g, b, e⟩ := (show Trop secondRoot from ((trop_len_vec 0 1).add t).sub (trop_canon 1)) R
  have k := IsTensor.mul a b
  exact ⟨_, (k.add k.swap).smul 2⁻¹, by simp [add_comm], fun z m => by simp [euler, d z (r m), e z (r m)]; ring⟩

def quadrics (v : Corner (Fin 2)) : Set (Pt (Fin 2) → Pt (Fin 2) → ℝ) :=
  {F | (∀ x y, F x y = F y x) ∧ (fun z => F (pos ∘ z) (pos ∘ z)) - euler ∈ v.nulls ∧ (euler ∈ v.nulls → F = 0)}

theorem exists_quadrics : ∃ Θ : _ → _, (∀ v, IsTensor (Θ v) ∧ Θ v ∈ quadrics v) ∧ ∀ (γ : Γ) v, pull γ (Θ (γ • v)) = Θ v := by
  refine exists_selection (· 0) (fun _ _ => rfl) ?_ ?_ fun v => ?_
  · rintro v F ⟨s, m, o⟩ H ⟨t, n, p⟩ a b - - e
    refine ⟨fun x y => by simp [s x, t x], ?_, fun h => by simp [o h, p h]⟩
    convert add_mem (v.nulls.smul_mem a m) (v.nulls.smul_mem b n) using 1
    ext z; simp; linear_combination euler z * e
  · rintro γ v F ⟨s, m, o⟩
    refine ⟨fun _ _ => s _ _, ?_, fun h => ?_⟩
    · convert add_mem (smul_mem_nulls m) (euler_smul (unitMat γ) v) using 1
      ext z; simp [show γ • (pos ∘ z) = pos ∘ (unitMat γ • z) from funext fun _ => smul_pos_eq ..]
    · rw [← inv_smul_smul γ v] at h
      rw [o (by simpa using sub_mem (smul_mem_nulls h) (euler_smul (unitMat (γ⁻¹ : Γ)) _)), map_zero]
  · by_cases h : euler ∈ v.nulls
    · exact ⟨0, .zero, fun _ _ => rfl, sub_mem v.nulls.zero_mem h, fun _ => rfl⟩
    obtain ⟨F, t, s, e⟩ := exists_euler v
    exact ⟨F, t, s, Submodule.subset_span ⟨0, zero_mem _, _, .one, by simp +contextual [e]⟩, (absurd · h)⟩

variable (Θ : Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ)

def bridges (v w : Corner (Fin 2)) : Set (Pt (Fin 2) → Pt (Fin 2) → ℝ) :=
  {A | (∀ y, AffineOn (fun x => Together ![v, w] ![x, y]) (A · y)) ∧ (∀ z, v.Sees z → w.Sees z → Θ v z z - Θ w z z = 2 * A z z) ∧
    ((∀ z, v.Sees z → w.Sees z → Θ v = 0 ∧ Θ w = 0) → A = 0)}

variable {Θ}

theorem exists_bridges (q : ∀ v, Θ v ∈ quadrics v) (i : ∀ (γ : Γ) v, pull γ (Θ (γ • v)) = Θ v) :
    ∃ A : _ × _ → _, (∀ s, IsTensor (A s) ∧ A s ∈ bridges Θ s.1 s.2) ∧ ∀ (γ : Γ) s, pull γ (A (γ • s)) = A s := by
  refine exists_selection (·.1 0) (fun _ _ => rfl) ?_ ?_ fun ⟨v, w⟩ => ?_
  · rintro v F ⟨s, m, o⟩ H ⟨t, n, p⟩ a b - - e
    exact ⟨fun y => ((s y).mul a).add ((t y).mul b), fun z h k => by
      simp; linear_combination a * m z h k + b * n z h k - (Θ v.1 z z - Θ v.2 z z) * e, fun h => by simp [o h, p h]⟩
  · rintro γ ⟨v, w⟩ F ⟨s, m, o⟩
    refine ⟨fun y => ?_, fun z h k => ?_, fun h => ?_⟩
    · obtain ⟨a, m, e⟩ := s (γ • y)
      exact ⟨_, smul_mem_affines m fun _ => γ, fun x t => e _ (by have := (together_smul fun _ => γ).2 t; simpa only [Matrix.smul_cons, Matrix.smul_empty] using! this)⟩
    · rw [← i γ v, ← i γ w]; exact m _ ((sees_smul γ).2 h) ((sees_smul γ).2 k)
    · rw [o fun z a b => ?_, map_zero]
      have := h (γ⁻¹ • z) ((sees_smul γ).1 (by simpa)) ((sees_smul γ).1 (by simpa))
      simp_all [← i γ⁻¹ (γ • v), ← i γ⁻¹ (γ • w)]
  · by_cases h : ∀ z, v.Sees z → w.Sees z → Θ v = 0 ∧ Θ w = 0
    · exact ⟨0, .zero, fun _ => (affineOn _).zero_mem, fun z a b => by simp [h z a b], fun _ => rfl⟩
    obtain ⟨A, s, a, d⟩ := exists_of_null (q v).2.1
    obtain ⟨B, t, b, e⟩ := exists_of_null (q w).2.1
    refine ⟨_, (s.sub t).smul 2⁻¹, fun y => .mul (.sub ((a y).mono fun _ t => ?_) ((b y).mono fun _ t => ?_)) _, fun z m n => ?_, (absurd · h)⟩
    iterate 2 exact t.mono (by simp) (by simp)
    obtain ⟨z, rfl⟩ := pos_surjective.comp_left z
    have := d z m; have := e z n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *; linarith

theorem exists_bilinear_all (ι : Type) [Finite ι] {X : Type} [MulAction Γ X] (p : X → Vertex) (e : ∀ (γ : Γ) s, p (γ • s) = γ • p s)
    {F : X → Pt (Fin 2) → Pt (Fin 2) → ℝ} (t : ∀ s, IsTensor (F s)) (i : ∀ (γ : Γ) s, pull γ (F (γ • s)) = F s)
    (f : {s | p s ∈ Set.range (corner 1) ∧ F s ≠ 0}.Finite) : ∃ M : Mesh ι, ∀ e s, F s ∈ factorwiseBilinear M e := by
  refine (exists_bilinear ι (f.image F)).imp fun M h d s => ?_
  obtain ⟨γ, m⟩ := Count.exists_smul_mem (isSimplex_singleton (p s))
  rw [← i γ]
  by_cases n : F (γ • s) = 0
  · simp [n]
  · exact h d _ ⟨_, ⟨e γ s ▸ m _ rfl, n⟩, rfl⟩ (t _) γ

theorem finite_quadrics (q : ∀ v, Θ v ∈ quadrics v) {U : Set Vertex} (f : U.Finite) : {v | v 1 ∈ U ∧ Θ v ≠ 0}.Finite := by
  refine (f.biUnion fun u _ => (finite_euler u).image (![·, u])).subset fun v ⟨m, n⟩ => ?_
  have e : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  exact Set.mem_biUnion m ⟨v 0, fun h => n ((q v).2.2 (e ▸ h)), e⟩

theorem finite_meeting {S : Set (Corner (Fin 2))} (f : S.Finite) : {w : Corner (Fin 2) | ∃ v ∈ S, ∃ z, v.Sees z ∧ w.Sees z}.Finite :=
  (Set.Finite.pi' fun i => finite_near (f.image (· i))).subset fun _ ⟨v, m, z, a, b⟩ i => ⟨_, ⟨v, m, rfl⟩, (z i).near (a i).ne' (b i).ne'⟩

theorem finite_bridges (q : ∀ v, Θ v ∈ quadrics v) {A : _ × _ → _} (b : ∀ s, A s ∈ bridges Θ s.1 s.2) {U : Set Vertex} (f : U.Finite) :
    {s | s.1 1 ∈ U ∧ A s ≠ 0}.Finite := by
  have k := finite_meeting (finite_quadrics q (finite_near f))
  refine (k.prod k).subset fun s ⟨m, n⟩ => by_contra fun h => n ((b s).2.2 fun z a b => ?_)
  have (v : Corner (Fin 2)) (c : v.Sees z) : Θ v = 0 := by_contra fun n =>
    have := And.intro (show ∃ u ∈ U, IsSimplex {u, v 1} from ⟨_, m, (z 1).near (a 1).ne' (c 1).ne'⟩) n
    h ⟨⟨v, this, z, c, a⟩, v, this, z, c, b⟩
  exact ⟨this _ a, this _ b⟩

end Choice

open Choice in
theorem exists_choice : ∃ D : Diagonal, (∀ v, (fun z => D.Θ v (pos ∘ z) (pos ∘ z)) - euler ∈ v.nulls) ∧
    ∀ (ι : Type) [Fintype ι], ∃ M : Mesh ι, ∀ e, D.Fits M e ∧
      ∀ v y, M.Linear (fun x => D.Θ v (x ∘ e) y) ∧ M.Linear fun x => D.Θ v y (x ∘ e) := by
  obtain ⟨Θ, q, i⟩ := exists_quadrics
  obtain ⟨s, q⟩ := forall_and.1 q
  obtain ⟨A, b, j⟩ := exists_bridges q i
  obtain ⟨t, b⟩ := forall_and.1 b
  have mesh (ι : Type) [Finite ι] : ∃ M : Mesh ι, ∀ e, (∀ v, Θ v ∈ factorwiseBilinear M e) ∧ ∀ s, A s ∈ factorwiseBilinear M e := by
    simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr] using exists_bilinear_all ι (F := Sum.elim Θ A) (fun s => s.elim id Prod.fst 1) (by rintro _ (_ | _) <;> rfl)
      (Sum.rec s t) (fun γ => Sum.rec (i γ) (j γ))
      (Set.finite_preimage_inl_and_inr.1 ⟨by exact finite_quadrics q (Set.finite_range _), by exact finite_bridges q b (Set.finite_range _)⟩)
  refine ⟨⟨Θ, curry A, fun γ v => congrFun₂ (i γ v), fun γ v w => congrFun₂ (j γ (v, w)), fun u => ?_, fun v w => (b (v, w)).1, fun {u v w x y} h => ?_⟩,
    fun v => (q v).2.1, fun ι _ => (mesh ι).imp fun M m e => ⟨fun v w x y z c d h k => ?_, (m e).1⟩⟩
  · have f := Set.finite_singleton u
    exact (((finite_quadrics q f).image (· 0)).union ((finite_bridges q b f).image (·.1 0))).subset fun t =>
      Or.imp (fun n => ⟨![t, u], ⟨rfl, n⟩, rfl⟩) fun n => let ⟨w, n⟩ := ne_iff.1 n; ⟨(![t, u], w), ⟨rfl, n⟩, rfl⟩
  · obtain ⟨M, m⟩ := mesh (Fin 2)
    have l := add_mem (sub_mem ((m id).2 (v, w)) ((m id).2 (u, w))) ((m id).2 (u, v))
    refine eq_neg_of_add_eq_zero_left (Mesh.antisymm (F := A (v, w) - A (u, w) + A (u, v)) (fun y => ?_) (fun x => (l x).2) (fun z k => ?_) h)
    · refine .add (.sub ?_ ?_) ?_ <;> exact ((b _).1 y).mono fun _ t => t.mono (by simp [Fin.exists_fin_succ]) (by simp)
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith [(b (v, w)).2.1 z (k 1) (k 2), (b (u, w)).2.1 z (k 0) (k 2), (b (u, v)).2.1 z (k 0) (k 1)]
  · have l := sub_mem (sub_mem ((m e).1 (v ∘ e)) ((m e).1 (w ∘ e))) (Submodule.smul_mem _ (2 : ℝ) ((m e).2 (v ∘ e, w ∘ e)))
    have := Mesh.polarise (v := ![v, w]) (F := fun x y => Θ (v ∘ e) (x ∘ e) (y ∘ e) - Θ (w ∘ e) (x ∘ e) (y ∘ e) - 2 * A (v ∘ e, w ∘ e) (x ∘ e) (y ∘ e))
      (fun _ => (l _).1) (fun _ => (l _).2) (fun z k => sub_eq_zero.2 ((b (v ∘ e, w ∘ e)).2.1 _ (fun _ => k 0 _) fun _ => k 1 _)) (Fin.forall_fin_two.2 ⟨c, d⟩) h k
    simp only [curry_apply, (q _).1 (y ∘ e) (x ∘ e)] at this ⊢
    linarith

end SteinbergRankThree.Picard.Minors
