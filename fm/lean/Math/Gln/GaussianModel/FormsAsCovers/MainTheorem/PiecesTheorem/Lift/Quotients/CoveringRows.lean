import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open Grand.Limit (Divisors)

variable {B : Ground} {P ρ o : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H}
  [Fintype ρ] [DecidableEq ρ] [Fintype o] [DecidableEq o]

variable {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {a b u : Deg H}

theorem joins_central {y : Subring.center Y.Ring} (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex u.1) (m : y.1 ∈ Y.all.sec u) (e : a + u = b) : Joins a b fun _ => y.1 :=
  e ▸ ⟨p, p.add q, fun _ => by rwa [add_sub_cancel_left]⟩

theorem act_central {a' b' : Deg H} {s} {y : Subring.center Y.Ring} (p : Joins a b s) (q : Joins a' b' s) (u : Joins a a' fun _ => y.1) (v : Joins b b' fun _ => y.1) :
    R.act b b' (fun _ => y) * R.act a b s = R.act a' b' s * R.act a a' fun _ => y :=
  (R.mul p v).trans ((congrArg _ (funext fun _ => (Subring.mem_center_iff.1 y.2 _).symm)).trans (R.mul u q).symm)

include split in
theorem isShift_zero : IsShift R R a b 0 :=
  have e (c : B.Cell tripleUltrafilter) (m) {α β : Type} : c.mat m (0 : Matrix α β (Op A.L)) = 0 := Matrix.ext fun _ _ => (congrArg (c.loc m) (map_zero A.ι)).trans (split.loc c m).map_zero
  ⟨fun _ _ _ _ => (split.ring.comap A.ι.toRingHom).zero_mem, fun _ _ _ _ _ _ _ => by simp only [Pi.zero_apply, e, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]⟩

set_option maxHeartbeats 800000 in
theorem exists_shift {p : R.Poles split} {y} (k : p.Mem u y) {s : _ → Y.Ring} (mem : ∀ q, s q ∈ Y.all.sec ↑(b + u - a)) : ∃ x, IsShift R R a b x ∧
    ∀ {γ : Type} {g e : Deg H} {v : Matrix _ γ _} {w : Matrix _ γ _}, Grand.Limit.IsConvex (g + b).1 → g + b + u = e →
      R.act (g + b) e (fun _ => y) * w = R.act (g + a) e s * v → R.act (g + b) (g + b) 1 * w = x g * v := by
  choose! N ring left right using fun (e : Deg H) (l : Grand.Limit.IsConvex e.1) => p.inv k l
  have j {g : Deg H} (l) (r : Grand.Limit.IsConvex (g + b).1) : Joins (g + a) (g + b + u) s := ⟨l, r.add (p.isConvex k), by rwa [add_assoc, add_sub_add_left_eq_sub]⟩
  have loc {g : Deg H} (l r) := Inner.mul_mem (ring (g + b) r) (Inner.act_mem (h := split) (j l r))
  refine ⟨fun g => N (g + b) * R.act (g + a) (g + b + u) s, ⟨fun _ _ l r => (R.mem_ring.1 (loc l r ..)).1, fun c m g g' t x z => ?_⟩,
    fun r k e => by subst k; rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, left _ r]⟩
  let f {α β : Type} (M : Matrix α β (Op A.L)) := (c.mat m M).map (oddSiteHom ∅)
  have mul {α β γ : Type} [Fintype β] {M : Matrix α β (Op A.L)} {N : Matrix β γ (Op A.L)} (k : ∀ i j, M i j ∈ R.ring split) (l : ∀ i j, N i j ∈ R.ring split) : f M * f N = f (M * N) :=
    Matrix.map_mul.symm.trans (congrArg (Matrix.map · _) (Matrix.map_injective (QuaternionForms.move_injective _) (Matrix.map_mul (f := R.hide) |>.trans (Inner.see_matrix_mul c m k l).symm)))
  have up : Joins (g + b + u) (g' + b + u) t := ⟨(j x.1 z.1).2, (j x.2 z.2).2, by rw [add_sub_add_right_eq_sub]; exact z.3⟩
  have one {e : Deg H} (l : Grand.Limit.IsConvex e.1) : Joins (Y := Y) e e 1 := ⟨l, l, fun _ => Y.all.one_mem_sub _⟩
  have S : f _ * _ = _ * f _ := on_comm R c m split x up (j x.1 z.1) (j x.2 z.2)
  have U : f _ * _ = _ * f _ := on_comm R c m split z up (Inner.Poles.joins k z.1) (Inner.Poles.joins k z.2)
  have E : f _ * _ = _ * f _ := on_comm R c m split z z (one z.1) (one z.2)
  have e₁ : R.act (g + a) (g + b + u) s = R.act (g + b) (g + b + u) (fun _ => y) * (N (g + b) * R.act (g + a) (g + b + u) s) := by
    rw [← Matrix.mul_assoc, right _ z.1, R.mul (j x.1 z.1) (one up.1), one_mul]
  have e₂ : R.act (g + b) (g + b) 1 * (N (g + b) * R.act (g + a) (g + b + u) s) = N (g + b) * R.act (g + a) (g + b + u) s := by rw [← left _ z.1, Matrix.mul_assoc, ← e₁]
  change f _ * _ = _ * f _
  rw [← mul (ring _ z.2) (Inner.act_mem (j x.2 z.2)), Matrix.mul_assoc, S]
  nth_rw 1 [e₁]
  rw [← mul (Inner.act_mem (Inner.Poles.joins k z.1)) (loc x.1 z.1), ← Matrix.mul_assoc ((R.on c m (g + b + u) (g' + b + u) t).map (oddSiteHom B.rowsᶜ)), ← U, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul (ring _ z.2) (Inner.act_mem (Inner.Poles.joins k z.2)), left _ z.2, E, Matrix.mul_assoc, mul (Inner.act_mem (one z.1)) (loc x.1 z.1), e₂]

variable {P' : Type} [Divisors P'] {d' : ℕ} {X' : Summit.Model P' d'} {Y' : X'.Over} {H' : (convex P').Convex} {R' : Inner Y' H' A} {deg : ρ → Deg H'}

variable (R' R) in
structure Arrow where
  ring : Y'.Ring →+* Y.Ring
  (deg row : Deg H' → Deg H)
  row_add (a u : Deg H') : row a + deg u = row (a + u)
  isConvex {a : Deg H'} : Grand.Limit.IsConvex a.1 → Grand.Limit.IsConvex (row a).1
  mem {g : Deg H'} {s : Y'.Ring} : s ∈ Y'.all.sec g → ring s ∈ Y.all.sec (deg g)
  app (a : Deg H') : Matrix (Fin (R.n (row a))) (Fin (R'.n a)) (Op A.L)
  isLocal {a : Deg H'} (i j) : Grand.Limit.IsConvex a.1 → B.IsLocal (A.ι (app a i j)) ∧ Lies B.rows (app a i j)
  comm {a b : Deg H'} {s : ℕ × ℕ × ℕ → Y'.Ring} : Joins a b s → app b * R'.act a b s = R.act (row a) (row b) (ring <| s ·) * app a

namespace Arrow

variable (q : Arrow R R') (F : R'.Folding deg) (k : Fits X z W h) (x : Deg H → o → Subring.center Y.Ring) (mem : ∀ (g : Deg H) l, (x g l).1 ∈ Y.all.sec g) {g : Deg H}

theorem joins {a b : Deg H'} {s} (p : Joins a b s) : Joins (q.row a) (q.row b) (q.ring <| s ·) :=
  ⟨q.isConvex p.1, q.isConvex p.2, fun i => by rw [← add_sub_cancel a b, ← q.row_add, add_sub_cancel_left]; exact q.mem (p.3 i)⟩

def column (g : Deg H) (a : Deg H') (l : o) : Matrix (Fin (R.n (g + q.row a))) (Fin (R'.n a)) (Op A.L) := R.act (q.row a) (g + q.row a) (fun _ => x g l) * q.app a

def cover : Matrix (Σ i, k.TwoRowIndex R.n (q.row (deg i))) o (Op A.L) :=
  .of fun p l => fromRows (q.column x (low k.support) (deg p.1) l * F.col p.1) (q.column x (high k.support) (deg p.1) l * F.col p.1) p.2 ()

include mem

theorem column_comm {a b : Deg H'} {s} (p : Joins a b s) (c : Grand.Limit.IsConvex g.1) (l) :
    q.column x g b l * R'.act a b s = R.act (g + q.row a) (g + q.row b) (q.ring <| s ·) * q.column x g a l := by
  have j := q.joins p
  rw [column, Matrix.mul_assoc, q.comm p, ← Matrix.mul_assoc, act_central (a' := g + q.row a) j ⟨c.add j.1, c.add j.2, by rw [add_sub_add_left_eq_sub]; exact j.3⟩
    (joins_central j.1 c (mem g l) (add_comm ..)) (joins_central j.2 c (mem g l) (add_comm ..)), Matrix.mul_assoc]; rfl

variable (split A) in
def _root_.FormsAsCovers.Summit.Prime.Lift.rowRing := split.ring.comap A.ι.toRingHom ⊓ QuaternionForms.onSites (Op A.L) B.rows

omit mem in
theorem _root_.FormsAsCovers.Summit.Prime.Lift.entry_mem {α β γ S : Type} [Ring S] {O : Subring S} [Fintype β] {x : Matrix α β S} {y : Matrix β γ S} (a : ∀ i j, x i j ∈ O) (b : ∀ i j, y i j ∈ O)
    {i j} : (x * y) i j ∈ O := O.sum_mem fun _ _ => O.mul_mem (a _ _) (b _ _)

theorem column_mem {a : Deg H'} (p : Grand.Limit.IsConvex a.1) (c : Grand.Limit.IsConvex g.1) (l i j) : q.column x g a l i j ∈ rowRing A split :=
  have k := joins_central (q.isConvex p) c (mem g l) (add_comm ..)
  entry_mem (O := rowRing A split) (fun _ _ => ⟨R.isLocal k _ _, (lies_act R (S := ∅) k ⟨∅, le_rfl, Set.countable_empty, fun f _ => funext fun _ => Inner.central_fixed f _⟩ ..).mono (by simp)⟩) fun _ _ => q.isLocal _ _ p

set_option maxHeartbeats 1600000 in
theorem covers {p : R'.Poles split} {p' : R.Poles split} (same : ∀ {u y}, p.Mem u y → ∃ t, p'.Mem (q.deg u) t ∧ t.1 = q.ring y) (D sq scalar) :
    Covers R k (F.tupleAt p D sq scalar) (q.cover F k x) := by
  refine ⟨fun i => q.isConvex (F.isConvex i), ?_, fun a n => ?_⟩
  · have key {g : Deg H} (p : Grand.Limit.IsConvex g.1) (i l r) : (q.column x g (deg i) l * F.col i) r () ∈ rowRing A split :=
      entry_mem (q.column_mem x mem (F.isConvex i) p l) fun r _ => ⟨R'.isLocal_κ split (F.const _).2, F.lies.of fun _ e => congr($e.2 ⟨i, r⟩ ())⟩
    rintro ⟨i, r | r⟩ l; exacts [key k.rows.1 i l r, key k.rows.2.1 i l r]
  suffices key : ∃ y : Matrix Unit Unit _, y () () = a ∧ ∀ j, ∃ s : ∀ i g, Matrix (Fin (R.n (g + q.row (deg j)))) (Fin (R.n (g + q.row (deg i)))) (Op A.L), (∀ i, IsShift R R _ _ (s i)) ∧
      ∀ {g : Deg H} l, Grand.Limit.IsConvex g.1 → q.column x g (deg j) l * F.col j * y = ∑ i, s i g * (q.column x g (deg i) l * F.col i) by
    obtain ⟨y, rfl, key⟩ := key
    choose s shift key using key
    refine ⟨fun i j => s j i, fun i j => shift j i, Matrix.ext fun ⟨j, r⟩ l => ?_⟩
    rw [mul_diagonal, mul_apply, Fintype.sum_sigma]
    obtain r | r := r
    · simpa [cover, Fits.win, mul_apply, Matrix.sum_apply] using congrFun₂ (key j l k.rows.1) r ()
    simpa [cover, Fits.win, mul_apply, Matrix.sum_apply] using congrFun₂ (key j l k.rows.2.1) r ()
  obtain ⟨s, rfl⟩ | ⟨i, t, M, ⟨-, one, u, y, s, pole, main, eq⟩, rfl⟩ := n
  · have main (i j) : Joins (deg i) (deg j) (s.1 j i) := ⟨F.isConvex i, F.isConvex j, s.2 j i⟩
    refine ⟨F.U * R'.block deg s * F.V, rfl, fun j => ⟨_, fun i => isShift_act R split (q.joins (main i j)).3, fun {g} l p => ?_⟩⟩
    have fold : F.V * (F.U * R'.block deg s * F.V) = R'.block deg s * F.V := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, F.VU]; exact congrArg (· * _) ((R'.block_mul F.isConvex 1 s).trans (by rw [one_mul]))
    replace fold : F.col j * (F.U * R'.block deg s * F.V) = ∑ i, R'.act (deg i) (deg j) (s.1 j i) * F.col i :=
      Matrix.ext fun r _ => (congrFun₂ fold ⟨j, r⟩ ()).trans ((Fintype.sum_sigma _).trans (Matrix.sum_apply r () .univ fun i => R'.act (deg i) (deg j) (s.1 j i) * F.col i).symm)
    rw [Matrix.mul_assoc, fold, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, q.column_comm x mem (main i j) p, Matrix.mul_assoc]
  refine ⟨F.row i * M * F.col t, rfl, fun j => ?_⟩
  obtain rfl | ne := eq_or_ne j i; swap
  · have zero : F.col j * F.row i = 0 := Matrix.ext fun r t => (congrFun₂ F.VU ⟨j, r⟩ ⟨i, t⟩).trans <| by
      have z : Joins (Y := Y') (deg i) (deg j) 0 := ⟨F.isConvex i, F.isConvex j, fun _ => zero_mem _⟩
      simpa [Inner.block, ne] using congrFun₂ (R'.add z z) r t
    exact ⟨0, fun _ => isShift_zero (split := split), fun _ _ => by simp [Matrix.mul_assoc, ← Matrix.mul_assoc (F.col j), zero]⟩
  obtain ⟨y', pole', val⟩ := same pole
  obtain ⟨w, shift, div⟩ := exists_shift (a := q.row (deg t)) (b := q.row (deg j)) pole' (q.row_add .. ▸ (q.joins main).3)
  refine ⟨Pi.single t w, fun i => ?_, fun {g} l c => ?_⟩
  · obtain rfl | ne := eq_or_ne i t; exacts [by rwa [Pi.single_eq_same], by rw [Pi.single_eq_of_ne ne]; exact isShift_zero (split := split)]
  have up := joins_central (q.isConvex (F.isConvex j)) c (mem g l) (add_comm ..)
  rw [Fintype.sum_eq_single t fun i ne => by simp [ne], Pi.single_eq_same, ← div (e := g + q.row (deg j + u)) (w := q.column x g (deg j) l * (M * F.col t)) up.2 (by rw [add_assoc, q.row_add])]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.col j), ← Matrix.mul_assoc (F.col j), F.col_row, one, ← Matrix.mul_assoc (R.act _ _ 1), column, ← Matrix.mul_assoc (R.act _ _ 1),
      R.mul (t := 1) up ⟨up.2, up.2, fun _ => Y.all.one_mem_sub _⟩, one_mul]
  rw [← Matrix.mul_assoc, val, ← q.column_comm x mem (Inner.Poles.joins pole (F.isConvex j)) c, Matrix.mul_assoc, ← Matrix.mul_assoc _ M, eq, ← Matrix.mul_assoc,
    q.column_comm x mem main c, Matrix.mul_assoc]

end Arrow

end FormsAsCovers.Summit.Prime.Lift
