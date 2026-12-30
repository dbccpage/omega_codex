import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.Embedding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open QuaternionForms (Mx.img Mx.lin)
open Grand.Limit (Divisors)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P P' L ρ o : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over} {H : (convex P).Convex}
  {H' : (convex P').Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H} [OpField L] [Fintype ρ] [DecidableEq ρ] [Fintype o] [DecidableEq o] {deg : ρ → Deg H'}

structure Hom (R S : Inner Y H A) where
  app (a : Deg H) : Matrix (Fin (S.n a)) (Fin (R.n a)) (Op A.L)
  isLocal {a : Deg H} (i j) : Grand.Limit.IsConvex a.1 → B.IsLocal (A.ι (app a i j)) ∧ Lies B.rows (app a i j)
  comm {a b : Deg H} {s : ℕ × ℕ × ℕ → Y.Ring} : Joins a b s → app b * R.act a b s = S.act a b s * app a

variable {R S : Inner Y H A} {R' : Inner Y' H' A} (q : Arrow R R') (u : Hom R S)

abbrev Arrow.comp (split : B.SplitsAt tripleUltrafilter) : Arrow S R' :=
  { q with
    app a := u.app (q.row a) * q.app a
    isLocal _ _ p := entry_mem (O := rowRing A split) (fun _ _ => u.isLocal _ _ (q.isConvex p)) fun _ _ => q.isLocal _ _ p
    comm p := by rw [Matrix.mul_assoc, q.comm p, ← Matrix.mul_assoc, u.comm (q.joins p), Matrix.mul_assoc] }

variable {split : B.SplitsAt tripleUltrafilter} {k : Fits X z W h} {c : B.Cell tripleUltrafilter} {m : ℕ} {f : Op (c.Λ m).L →+* L} (F : R'.Folding deg) (x : Deg H → o → Subring.center Y.Ring)

set_option maxHeartbeats 400000 in
theorem Arrow.nested (mem : ∀ (g : Deg H) l, (x g l).1 ∈ Y.all.sec g) {Z : ∀ a, Matrix (k.TwoRowIndex R.n a) (k.TwoRowIndex R.n a) L} {Z' : ∀ a, Matrix (k.TwoRowIndex S.n a) (k.TwoRowIndex S.n a) L} {p p' : Matrix o o L}
    (natural : ∀ ⦃a b : Deg H⦄ ⦃x⦄, Grand.Limit.IsConvex a.1 → Grand.Limit.IsConvex b.1 → IsShift R S a b x → Mx.img ((k.win fun g => c.mat m (x g)).map f * Z a) ≤ Mx.img (Z' b))
    (a : Mx.img p = (Mx.img (blockDiagonal' fun i => Z (q.row (deg i)))).comap (Mx.lin ((c.mat m (q.cover F k x)).map f)))
    (b : Mx.img p' = (Mx.img (blockDiagonal' fun i => Z' (q.row (deg i)))).comap (Mx.lin ((c.mat m ((q.comp u split).cover F k x)).map f))) : p' ∣ p := by
  let U (i) := (k.win fun g => c.mat m (u.app (g + q.row (deg i)))).map f
  choose C e using fun i => QuaternionForms.Mx.img_le_img.1 (natural (q.isConvex (F.isConvex i)) (q.isConvex (F.isConvex i))
    (isShift_map (x := fun g => u.app (g + q.row (deg i))) split (fun _ _ p _ => u.isLocal _ _ p) fun p _ => u.comm p))
  have key {g : Deg H} (p : Grand.Limit.IsConvex g.1) (i l) : (c.mat m ((q.comp u split).column x g (deg i) l ⬝ F.col i)).map f =
      (c.mat m (u.app (g + q.row (deg i)))).map f ⬝ (c.mat m (q.column x g (deg i) l ⬝ F.col i)).map f := by
    have j := joins_central (q.isConvex (F.isConvex i)) p (mem g l) (add_comm ..)
    rw [← Matrix.map_mul, mat_mul split c m (x := u.app (g + q.row (deg i))) (y := q.column x g (deg i) l ⬝ F.col i) (fun _ _ => (u.isLocal _ _ j.2).1) fun _ _ =>
      entry_mem (O := split.ring.comap A.ι.toRingHom)
      (fun a b => (q.column_mem (split := split) x mem (F.isConvex i) p l a b).1) fun _ _ => R'.isLocal_κ split (F.const _).2]
    simp only [column, ← Matrix.mul_assoc, u.comm j]
  have eq : (c.mat m ((q.comp u split).cover F k x)).map f = blockDiagonal' U ⬝ (c.mat m (q.cover F k x)).map f := Matrix.ext fun ⟨i, r⟩ l => by
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => by simp only [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul, Finset.sum_const_zero], Fintype.sum_sum_type]
    obtain r | r := r
    · exact (congrFun₂ (key k.rows.1 i l) r ()).trans (by simp [U, Fits.win]; rfl)
    exact (congrFun₂ (key k.rows.2.1 i l) r ()).trans (by simp [U, Fits.win]; rfl)
  refine QuaternionForms.Mx.img_le_img.1 (a ▸ b ▸ fun v ⟨w, (n : _ *ᵥ w = _ *ᵥ v)⟩ => ⟨blockDiagonal' C *ᵥ w, show _ *ᵥ _ = _ *ᵥ v from ?_⟩)
  rw [eq, ← mulVec_mulVec, ← n, mulVec_mulVec, mulVec_mulVec, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  exact congrArg (blockDiagonal' · *ᵥ w) (funext e).symm

set_option maxHeartbeats 400000 in
theorem Term.injective {K : Type} [OpField K] {size} (t : Term R split k c m f size) (Ψ : Matrix o o L →+* K) (l : o) {p : R.Poles split} {a b v : Deg H} {y} (pole : p.Mem v y)
    (cv : Grand.Limit.IsConvex a.1) (e : a + v = b) (mem : y.1 ∈ Y.all.sec ↑(b - a)) : Function.Injective ((cornerCone Ψ l t.cone).step mem) := by
  subst e
  have up := (Inner.Poles.joins pole cv).2
  obtain ⟨N, shift, div⟩ := exists_shift (a := a + v) (b := a) (s := 1) pole fun _ => Y.all.one_mem_sub _
  have inv {g : Deg H} (u : Grand.Limit.IsConvex g.1) : c.mat m (N g) ⬝ R.on c m (g + a) (g + (a + v)) (fun _ => y) = R.on c m (g + a) (g + a) fun _ => 1 := by
    have j : Joins (g + a) (g + (a + v)) fun _ => y.1 := joins_central (u.add cv) (p.isConvex pole) (p.sec pole) (add_assoc ..)
    refine (mat_mul split c m (fun _ _ => shift.isLocal _ _ j.2 j.1) (R.isLocal j)).trans (congrArg _ ((div (w := 1) j.1 (add_assoc ..) ?_).symm.trans (Matrix.mul_one _)))
    rw [R.mul (t := 1) j ⟨j.2, j.2, fun _ => Y.all.one_mem_sub _⟩, one_mul, Matrix.mul_one]
  obtain ⟨C, keep⟩ := QuaternionForms.Mx.img_le_img.1 (t.natural up cv shift)
  have zero : t.proj a ⬝ t.Z a = 0 := by rw [Term.proj, sub_mul, (QuaternionForms.Mx.regular _).choose_spec.1, one_mul, sub_self]
  have key : (t.proj a ⬝ (k.win fun g => c.mat m (N g)).map f).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ⬝ t.cone.act a (a + v) y = t.cone.act a a 1 := by
    refine (submatrix_mul_equiv ..).trans (congrArg (submatrix · _ _) ?_)
    rw [Term.act, ← Matrix.mul_assoc, Term.proj.eq_1 t (a + v), Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (t.Z _), keep, ← Matrix.mul_assoc, zero]
    simp only [Matrix.zero_mul, sub_zero, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.map_mul, Fits.win, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, inv k.rows.1, inv k.rows.2.1, Term.act]
  refine fun u w e => Weak.Cone.val_injective _ cv ?_
  have one (u) := ((cornerCone Ψ l t.cone).val_step cv cv (Y.all.one_mem_sub a) u).symm.trans (Weak.Cone.val_eq ..)
  replace e := congrArg (Weak.Cone.val _ up) e
  rw [Weak.Cone.val_step _ cv, Weak.Cone.val_step _ cv] at e
  refine (one u).symm.trans (.trans ?_ (one w))
  change (t.cone.act a a 1).map _ *ᵥ _ = (t.cone.act a a 1).map _ *ᵥ _
  rw [← key, ← map_mul₂ (f := cornerAddHom Ψ l l) (g := cornerAddHom Ψ l l) _ (by simp [corner_mul_corner]), ← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg _ e

theorem mem_whole_iff [NeZero d'] {p : R'.Poles split} {e} (kept : F.IsKept p c m e) {Z : ∀ a : Deg H', Grand.Limit.IsConvex a.1 → Submodule _ ((R'.cone split c m).Row a)}
    (rows : ∀ v, Grand.Variety.od e ∣ F.equiv split c m v ↔ ∀ i, v i ∈ (Z _ (F.isConvex i) : Submodule (Op (c.Λ m).L)ᵐᵒᵖ _))
    (poles : ∀ {u y} (k : p.Mem u y) {a} l v, (R'.cone split c m).step (Model.Over.mem_step (p.sec k) a) v ∈ Z _ (Inner.Poles.joins k l).2 ↔ v ∈ Z a l)
    {a} (reaches : Inner.Folding.Reaches deg p a) (l v) : v ∈ (F.whole p e).row a ↔ v ∈ Z a l := by
  obtain ⟨i, u, y, k, rfl⟩ := reaches
  obtain ⟨v, rfl⟩ := (Inner.Poles.bijective c m k (deg i)).2 v
  have one (Z : ∀ i, Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((R'.cone split c m).Row (deg i))) : (∀ j, Pi.single (M := fun i => (R'.cone split c m).Row (deg i)) i v j ∈ Z j) ↔ v ∈ Z i :=
    (Function.forall_update_iff _ fun j x => x ∈ Z j).trans (and_iff_left fun _ _ => zero_mem _)
  exact (F.step_iff k (F.isConvex i)).trans ((one _).symm.trans (kept.mem_iff.symm.trans ((rows _).trans ((one _).trans (poles k _ v).symm))))

end FormsAsCovers.Summit.Prime.Lift
