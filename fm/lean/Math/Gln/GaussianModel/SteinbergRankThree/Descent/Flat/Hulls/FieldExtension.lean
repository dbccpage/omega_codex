import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.Lemmas

noncomputable section

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter
open RankTwoForms (Fun)

namespace Pads

variable {G : HaarGroup} {A : Base G} (F : A.Over) {K L : RankTwoForms.Ground} (e : K.Hom L)

theorem consts_iff (R : F.Ω.Sub Unit) : F.consts R ↔ ∃ X, A.v.const X ∧ F.incl.fn.emb X = R := by
  rw [A.const_eq]
  refine ⟨fun ⟨X, t, h⟩ => ⟨_, ⟨X, t, rfl⟩, (F.incl.fn_const X).trans h⟩, ?_⟩
  rintro ⟨_, ⟨X, t, rfl⟩, rfl⟩
  exact ⟨X, t, (F.incl.fn_const X).symm⟩

theorem over_up {X : Sys A.Ω} (x : X.Over A.v.const A.v.field) : (F.incl.sys X).Over F.v.const F.v.field :=
  x.map _ A.V.le (fun _ => F.incl.fn.const) fun _ => F.incl.fn.field

theorem up_pad {T} (m : T ∈ A.v.frames) (α) : F.incl.sys (A.v.pad T α) = F.v.pad (F.ground.frame T) α := by
  obtain ⟨X, -, (h : A.const X = _)⟩ := A.const_eq.le (A.v.const_space m)
  refine (Sys.map_sys _ (A.V.le (A.v.const_space m)) (A.v.tower.field_K m (by simp))).trans (congrArg₂ sys ?_ (F.incl.fn_K m α))
  rw [← F.ground.map_space m, ← h, F.ground_const]
  exact F.incl.fn_const X

theorem map_pads (η : ℝ) : (A.V.pads η).map (Prod.map F.incl.sys id) = F.V.pads η := by
  ext s
  refine Surface.Var.eventually_pads.trans (.trans ?_ Surface.Var.eventually_pads.symm)
  rw [F.frames_eq, Set.forall_mem_image]
  refine forall₂_congr fun T m => ?_
  simp only [F.ground.width_eq m, ← up_pad F m, show (1 : Scaling G).scale = 1 from rfl, one_mul]
  rfl

theorem tendsto_up {u : ℕ → ℕ} (t : Tendsto u (hyperfilter ℕ) atTop) (w) :
    Tendsto (fun p n => Prod.map F.incl.sys id (p n)) ((family A.V t).pads w) ((family F.V t).pads w) :=
  fun _ ⟨S, s, h⟩ => ⟨fun n => Prod.map F.incl.sys id ⁻¹' S n, fun n => (map_pads F _).le (s n), fun _ => h _⟩

structure Square where
  low : Same A.V K
  high : Same F.V L
  comm {X : A.Ω.Sub Unit} : A.v.field X → high.emb (F.incl.fn.emb X) = Fun.map e.emb (low.emb X)

namespace Square
variable {F e} (q : Square F e) {N : F.Ω.Sub Unit} {s ε Λ : ℝ}

theorem image_up {X : Sys A.Ω} (x : X.Over A.v.const A.v.field) : image q.high (F.incl.sys X) = Fun.sys e.emb.toPoint (image q.low X) := by
  obtain ⟨N, B, rfl⟩ := X.exists_rep
  obtain ⟨n, b, -⟩ := Sys.over_sys.1 x
  replace n : A.v.field N := A.V.le n
  rw [show F.incl.sys (sys N B) = sys (F.incl.fn.emb N) (F.incl.fn.emb B) from Sys.map_sys _ n b,
    show image q.low (sys N B) = sys (q.low.emb N) (q.low.emb B) from Sys.map_sys _ n b]
  refine ((Sys.map_sys _ (F.incl.fn.field n) (F.incl.fn.field b)).trans (congrArg₂ sys (q.comm n) (q.comm b))).trans
    ((Sys.map_sys _ trivial trivial).trans (by simp)).symm

theorem sparse_iff {B : A.Ω.Sub Unit} (n : F.v.const N) (b : A.v.field B) :
    Sparse (K.S.V.field.image (Fun.map e.emb)) (q.high.emb N) (Fun.map e.emb (q.low.emb B)) s ε ↔ Sparse F.fns N (F.incl.fn.emb B) s ε := by
  have f {X : A.Ω.Sub Unit} (x : A.v.field X) : F.V.field (F.incl.fn.emb X) := F.incl.fn.field x
  have k (Y : (Fun L.k).Sub Unit) : K.S.V.field.image (Fun.map e.emb) Y ↔ ∃ X, F.fns X ∧ q.high.emb X = Y := by
    constructor
    · rintro ⟨Y, y, rfl⟩
      obtain ⟨X, x, rfl⟩ := q.low.field.1 y
      exact ⟨_, ⟨X, x, rfl⟩, q.comm x⟩
    · rintro ⟨_, ⟨X, x, rfl⟩, rfl⟩
      exact ⟨_, q.low.field.2 ⟨X, x, rfl⟩, (q.comm x).symm⟩
  simp only [Sparse, k, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← q.comm b]
  refine forall₂_congr fun Y ⟨X, x, h⟩ => ?_
  have y : F.V.field Y := h ▸ f x
  have n := F.V.le n
  rw [q.high.emb.le_iff (f b) y, q.high.emb.exc_apply_apply n y, q.high.emb.exc_apply_apply n (f b), q.high.emb.exc_apply_apply y (f b)]

include q in
theorem rawHull_le {R B : F.Ω.Sub Unit} (h : Sparse F.fns N B s ε) (s0 : 0 ≤ s) (n : F.v.const N) (r : F.consts R) (b : F.fns B)
    (le : N ≤ R) (l : 0 ≤ Λ) : rawHull F.v.const Λ N B ≤ s * rawHull F.consts Λ R B + ε * Λ := by
  rw [consts_iff] at r
  obtain ⟨R, r, rfl⟩ := r
  obtain ⟨B, b, rfl⟩ : ∃ X, A.v.field X ∧ F.incl.fn.emb X = B := b
  have r' := A.V.le r
  have k := ((q.sparse_iff n b).2 h).rawHull_cover_le e s0 ((const_iff q.high _).2 ⟨_, n, rfl⟩) ((const_iff q.low _).2 ⟨_, r, rfl⟩)
    (q.low.field.2 ⟨_, b, rfl⟩) (q.comm r' ▸ (q.high.emb.le_iff (F.V.le n) (F.incl.fn.field r')).2 le) .one l
  simp only [Fun.sys, Sys.map_one, mul_one, Sys.rank_one, Sys.raw_sys_eq_unnormalisedHull] at k
  rw [← q.comm b, unnormalisedHull_emb _ F.V.le (const_iff q.high) (F.V.le n) (F.incl.fn.field b), unnormalisedHull_emb _ A.V.le (const_iff q.low) r' b] at k
  rwa [unnormalisedHull_emb F.incl.fn.emb A.V.le (consts_iff F) r' b]

theorem exists_preimage (N' : (Fun L.k).Sub Unit) (R' B' : (Fun K.k).Sub Unit) :
    ∃ (N : F.Ω.Sub Unit) (R B : A.Ω.Sub Unit), (F.v.const N ∧ A.v.const R ∧ A.v.field B ∧ N ≤ F.incl.fn.emb R) ∧
      (L.S.V.const N' ∧ K.S.V.const R' ∧ K.S.V.field B' ∧ N' ≤ Fun.map e.emb R' → q.high.emb N = N' ∧ q.low.emb R = R' ∧ q.low.emb B = B') := by
  by_cases h : L.S.V.const N' ∧ K.S.V.const R' ∧ K.S.V.field B' ∧ N' ≤ Fun.map e.emb R'
  swap; · exact ⟨⊥, ⊥, ⊥, by simp, fun k => (h k).elim⟩
  rw [const_iff q.high, const_iff q.low, q.low.field] at h
  obtain ⟨⟨N, n, rfl⟩, ⟨R, r, rfl⟩, ⟨B, b, rfl⟩, le⟩ := h
  have r' := A.V.le r
  rw [← q.comm r', q.high.emb.le_iff (F.V.le n) (F.incl.fn.field r')] at le
  exact ⟨N, R, B, ⟨n, r, b, le⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩

end Square
end Pads
end SteinbergRankThree.Descent
