import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.WeakModule

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)

local notation "I" => ℕ × ℕ × ℕ

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P ρ α β γ : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] [Fintype β]
  {deg : ρ → Deg H} {a b u : Deg H} {s : Y.Ring} {y : Subring.center Y.Ring} (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter)

theorem central_fixed (f : 𝔖) (z : Subring.center Y.Ring) : f • z.1 = z := funext fun n =>
    let ⟨θ, u, _, e⟩ := OpField.swaps f ∅ z.1 Set.countable_empty nofun
    u.mul_left_injective ((e n).symm.trans (congrFun (Subring.mem_center_iff.1 z.2 fun _ => θ) n))

structure Poles where
  Mem : Deg H → Subring.center Y.Ring → Prop
  one : Mem 0 1
  mul {u v : Deg H} {y z : Subring.center Y.Ring} : Mem u y → Mem v z → Mem (u + v) (z * y)
  isConvex {u : Deg H} {y : Subring.center Y.Ring} : Mem u y → Limit.IsConvex u.1
  sec {u : Deg H} {y : Subring.center Y.Ring} : Mem u y → y.1 ∈ Y.all.sec u
  inv {a u : Deg H} {y : Subring.center Y.Ring} : Mem u y → Limit.IsConvex a.1 → ∃ W : Matrix (Fin (R.n a)) (Fin (R.n (a + u))) (Op A.L), (∀ i j, W i j ∈ R.ring h) ∧
    W * (R.act a (a + u) fun _ => y) = R.act a a 1 ∧ (R.act a (a + u) fun _ => y) * W = R.act (a + u) (a + u) 1

def see (c : B.Cell tripleUltrafilter) (m : ℕ) (M : Matrix α β (Op A.L)) := (c.mat m M).map R.hide

variable {R h} (p : R.Poles h) (c : B.Cell tripleUltrafilter) (m : ℕ)

local notation "𝐊" => Op (Values.L (Ground.Cell.Λ c m))

theorem act_mem {s} (k : Joins a b s) (i j) : R.act a b s i j ∈ R.ring h := R.mem_ring.2 ⟨R.isLocal k _ _, R.fixed k ..⟩

theorem mul_mem {M : Matrix α β (Op A.L)} {N : Matrix β γ (Op A.L)} (k : ∀ i j, M i j ∈ R.ring h) (l : ∀ i j, N i j ∈ R.ring h) (i j) : (M * N) i j ∈ R.ring h :=
  sum_mem fun _ _ => Subring.mul_mem _ (k ..) (l ..)

theorem see_matrix_mul {M : Matrix α β (Op A.L)} {N : Matrix β γ (Op A.L)} (k : ∀ i j, M i j ∈ R.ring h) (l : ∀ i j, N i j ∈ R.ring h) : R.see c m (M * N) = R.see c m M * R.see c m N := by
  rw [see, h.mat_mul c m (fun i j => (R.mem_ring.1 (k i j)).1) fun i j => (R.mem_ring.1 (l i j)).1, Matrix.map_mul]; rfl

namespace Poles

structure Fraction (a b : Deg H) (M : Matrix (Fin (R.n b)) (Fin (R.n a)) (Op A.L)) : Prop where
  mem (i j) : M i j ∈ R.ring h
  one : R.act b b 1 * M = M
  eq : ∃ u y s, p.Mem u y ∧ Joins a (b + u) s ∧ (R.act b (b + u) fun _ => y) * M = R.act a (b + u) s

variable {p}

theorem joins (k : p.Mem u y) (cv : Limit.IsConvex a.1) : Joins a (a + u) fun _ => y.1 := ⟨cv, Limit.Divisors.add_mem cv (p.isConvex k), fun _ => mem_step (p.sec k) a⟩

theorem exists_fraction {s} (k : p.Mem u y) (cv : Limit.IsConvex b.1) (l : Joins a (b + u) s) : ∃ M, p.Fraction a b M ∧ (R.act b (b + u) fun _ => y) * M = R.act a (b + u) s := by
  obtain ⟨W, w, -, e⟩ := p.inv k cv
  have : (R.act b (b + u) fun _ => y) * (R.act b b 1 * (W * R.act a (b + u) s)) = R.act a (b + u) s := by
    rw [← Matrix.mul_assoc, R.mul (.one cv) (joins k cv), mul_one, ← Matrix.mul_assoc, e, R.mul l (.one l.2), one_mul]
  exact ⟨_, ⟨mul_mem (act_mem (.one cv)) (mul_mem w (act_mem l)), by rw [← Matrix.mul_assoc, R.mul (.one cv) (.one cv), mul_one], _, _, _, k, l, this⟩, this⟩

theorem bijective (k : p.Mem u y) : ∀ a, Function.Bijective ((R.cone h c m).step (mem_step (p.sec k) a)) := (R.cone h c m).bijective (p.sec k) (p.isConvex k) fun b cv => by
  obtain ⟨W, w, x, z⟩ := p.inv k cv
  have J := joins k cv
  replace x := (see_matrix_mul c m w (act_mem J)).symm.trans (congrArg _ x); replace z := (see_matrix_mul c m (act_mem J) w).symm.trans (congrArg _ z)
  have fix {a : Deg H} (cv : Limit.IsConvex a.1) f : R.see c m (R.act a a 1) *ᵥ (R.cone h c m).val cv f = (R.cone h c m).val cv f :=
    ((R.cone h c m).val_step cv cv (Y.all.one_mem_sub a) f).symm.trans (Weak.Cone.val_eq ..)
  have val f : _ = R.see c m (R.act b (b + u) fun _ => y) *ᵥ _ := (R.cone h c m).val_step cv J.2 (mem_step (p.sec k) b) f
  refine ⟨fun f g e => (R.cone h c m).val_injective cv (by rw [← fix cv f, ← fix cv g, ← x, ← mulVec_mulVec, ← mulVec_mulVec, ← val, ← val, e]), fun f => ?_⟩
  obtain ⟨g, (e : _ = R.see c m (R.act b b 1) *ᵥ _)⟩ := ((R.cone h c m).range_val cv).ge ⟨R.see c m W *ᵥ (R.cone h c m).val J.2 f, rfl⟩
  exact ⟨g, (R.cone h c m).val_injective J.2 (by
    rw [val, e, mulVec_mulVec, ← see_matrix_mul (h := h) c m (act_mem J) (act_mem (.one cv)), R.mul (.one cv) J, mul_one, mulVec_mulVec, z, fix])⟩

end Poles

namespace Folding
variable (F : R.Folding deg) {i l : ρ}

def row (i : ρ) : Matrix Unit (Fin (R.n (deg i))) (Op A.L) := F.U.submatrix id (⟨i, ·⟩)

def col (i : ρ) : Matrix (Fin (R.n (deg i))) Unit (Op A.L) := F.V.submatrix (⟨i, ·⟩) id

theorem κ_ring {x} (m : x ∈ Set.range R.κ) : x ∈ R.ring h :=
  R.mem_ring.2 ⟨R.isLocal_κ h m, let ⟨c, k⟩ := m; k ▸ (R.κ_mem c).imp fun _ => .imp_right fun m q g _ => B.act_const g (m q)⟩

theorem row_mem (i x k) : F.row i x k ∈ R.ring h := κ_ring (F.const _).1

theorem col_mem (i k x) : F.col i k x ∈ R.ring h := κ_ring (F.const _).2

theorem col_row (i) : F.col i * F.row i = R.act _ _ 1 := Matrix.ext fun x z => (congrFun₂ F.VU ⟨i, x⟩ ⟨i, z⟩).trans (congrArg (R.act (deg i) (deg i) · x z) (one_apply_eq i))

def ops : Set (Op A.L) := .range F.fold ∪ {x | ∃ i l M, p.Fraction (deg l) (deg i) M ∧ (F.row i * M * F.col l) () () = x}

def tupleAt (D : blocks Y deg) (sq : D * D = 0) (scalar : Lies ∅ D.1) : Tuple A :=
  have mem {x} : x ∈ F.ops p → x ∈ R.ring h := by
    rintro (⟨s, rfl⟩ | ⟨i, l, M, k, rfl⟩); exacts [F.fold_mem h s, mul_mem (mul_mem (F.row_mem i) k.1) (F.col_mem l) _ _]
  { F.tuple h D sq scalar with
    ops := F.ops p
    isLocal := fun m => (R.mem_ring.1 (mem m)).1
    fixed := fun m => (R.mem_ring.1 (mem m)).2
    d_mem := .inl ⟨D, rfl⟩
    copy := fun {g _} f => Or.imp ((F.tuple h D sq scalar).copy f) (by
      rintro ⟨i, l, M, ⟨ring, one, u, y, s, k, J, e⟩, rfl⟩
      obtain ⟨g', turn⟩ := R.exists_perm f
      have mul {α β γ : Type} [Fintype β] (M : Matrix α β (Op A.L)) (N : Matrix β γ (Op A.L)) : g • (M * N) = g • M * g • N :=
        Matrix.ext fun _ _ => by simp only [Matrix.smul_apply, mul_apply, smul_sum, smul_mul']
      have fix {a b : Deg H} (y : Subring.center Y.Ring) (J : Joins a b fun _ => y.1) : (g • R.act a b fun _ => y) = R.act a b fun _ => y :=
        (R.smul J f turn).symm.trans (congrArg _ (funext fun _ => central_fixed g' y))
      refine ⟨i, l, g • M, ⟨fun x z => ?_, ?_, u, y, g' • s, k, ⟨J.1, J.2, fun q => Y.hasSwaps.copy g' (J.3 q)⟩, by rw [R.smul J f turn, ← e, mul, fix y (Poles.joins k (F.isConvex i))]⟩, ?_⟩
      · obtain ⟨loc, v, e, k⟩ := R.mem_ring.1 (ring x z)
        rw [Matrix.smul_apply, R.mem_ring, _root_.map_smul]
        exact ⟨loc.smul g, g • v, by rw [e, UltraPower.smul_mk]; rfl, fun q t n => (_root_.map_smul ..).trans (congrArg _ (k q t n))⟩
      · exact (congrArg (· * g • M) (fix 1 (.one (F.isConvex i)))).symm.trans ((mul ..).symm.trans (congrArg _ one))
      have := mul (F.row i * M) (F.col l)
      rw [mul (F.row i), show g • F.row i = F.row i from Matrix.ext fun _ _ => congrFun₂ (show g • F.U = F.U from congrArg (·.1) (F.lies.fixed f)) _ _,
        show g • F.col l = F.col l from Matrix.ext fun _ _ => congrFun₂ (show g • F.V = F.V from congrArg (·.2) (F.lies.fixed f)) _ _] at this
      exact (congrFun₂ this () ()).symm) }

def slice (e : 𝐊) (i : ρ) : Matrix (Fin (R.n (deg i))) Unit 𝐊 := R.see c m (F.col i) ⬝ Matrix.diagonal fun _ : Unit => od e

def IsKept (e : 𝐊) : Prop := ∀ x ∈ F.ops p, od e ∣ R.hide (c.loc m (A.ι x)) * od e

def hull (e : 𝐊) (b : Deg H) : Submodule 𝐊ᵐᵒᵖ (Fin (R.n b) → 𝐊) := ⨅ (i) (u) (y) (_ : p.Mem u y) (s ∈ Y.all.sec ↑(deg i + u - b)),
  (Mx.img ((R.cone h c m).act _ (deg i + u) y ⬝ F.slice c m e i)).comap (Mx.lin ((R.cone h c m).act b _ s))

variable {F p c m} {e : Op (c.Λ m).L}

theorem val_eq (v i) : (R.cone h c m).val (F.isConvex i) (v i) = R.see c m (F.col i) *ᵥ fun _ => F.equiv h c m v :=
  funext fun k => by rw [mulVec, dotProduct, Fintype.sum_unique]; exact (F.exists_equiv h c m).choose_spec.1 v i k

theorem IsKept.dvd_iff (k : F.IsKept p c m e) {v} : od e ∣ F.equiv h c m v ↔ ∀ i, (R.cone h c m).val (F.isConvex i) (v i) ∈ Mx.img (F.slice c m e i) := by
  have val i x : F.slice c m e i *ᵥ x = R.see c m (F.col i) *ᵥ fun _ => od e * x () := (mulVec_mulVec ..).symm.trans (congrArg _ (funext fun _ => mulVec_diagonal ..))
  have pi := F.pi_span h c m (e := e) fun s => k _ (.inl ⟨s, rfl⟩)
  refine ⟨fun ⟨x, q⟩ i => ⟨fun _ => x, by rw [val_eq, q]; exact val i fun _ => x⟩, fun l => QuaternionForms.mem_img.1 (pi.le fun i _ => ?_)⟩
  obtain ⟨x, q⟩ := l i
  obtain ⟨w, t⟩ := (F.equiv h c m).surjective (od e * x ())
  exact (R.cone h c m).val_injective (F.isConvex i) ((val_eq w i).trans (t ▸ (val i x).symm.trans q)) ▸ pi.ge (QuaternionForms.mem_img.2 ⟨_, t⟩) i trivial

theorem mem_hull {v} : v ∈ F.hull p c m e b ↔ ∀ ⦃i u y a s⦄, p.Mem u y → a = deg i + u → s ∈ Y.all.sec ↑(a - b) →
    (R.cone h c m).act b a s *ᵥ v ∈ Mx.img ((R.cone h c m).act _ a y ⬝ F.slice c m e i) := by
  simp only [hull, Submodule.mem_iInf]; exact ⟨by rintro k i u y _ s n rfl; exact k i u y n s, fun k _ _ _ n _ => k n rfl⟩

theorem hull_mem {v} (ca : Limit.IsConvex a.1) (cb : Limit.IsConvex b.1) (k : s ∈ Y.all.sec ↑(b - a)) (l : v ∈ F.hull p c m e a) : (R.cone h c m).act a b s *ᵥ v ∈ F.hull p c m e b :=
  mem_hull.2 fun i _ _ _ _ n q t => by rw [mulVec_mulVec, (R.cone h c m).mul ca cb (q ▸ (Poles.joins n (F.isConvex i)).2) k t]; exact mem_hull.1 l n q (Y.all.mul_mem_sub k t)

theorem one_slice (i) : (R.cone h c m).act (deg i) (deg i) 1 ⬝ F.slice c m e i = F.slice c m e i := by
  refine (Matrix.mul_assoc ..).symm.trans (congrArg (fun M : Matrix _ Unit (Op (c.Λ m).L) => M ⬝ Matrix.diagonal fun _ : Unit => od e)
    ((see_matrix_mul (h := h) c m (act_mem (.one (F.isConvex i))) (F.col_mem i)).symm.trans (congrArg _ (Matrix.ext fun x _ => ?_))))
  have := congrFun₂ (show R.block deg 1 * F.V = F.V by rw [← F.VU, Matrix.mul_assoc, F.UV, Matrix.mul_one]) ⟨i, x⟩ ()
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun l n => by simp [block, n.symm, R.act_zero (F.isConvex _) (F.isConvex _)]] at this
  simpa [block, mul_apply, col] using this

theorem IsKept.hull_eq (k : F.IsKept p c m e) (i) : Mx.img ((R.cone h c m).act (deg i) (deg i) 1) ⊓ F.hull p c m e (deg i) = Mx.img (F.slice c m e i) := by
  have cv := F.isConvex i
  refine le_antisymm ?_ (le_inf (Mx.img_le_img.2 ⟨_, (one_slice i).symm⟩) ?_)
  · rintro _ ⟨⟨v, rfl⟩, l⟩
    have := mem_hull.1 l (i := i) p.one (add_zero _).symm (Y.all.one_mem_sub _)
    rwa [Mx.lin_apply, mulVec_mulVec, (R.cone h c m).mul cv cv cv (Y.all.one_mem_sub _) (Y.all.one_mem_sub _), mul_one, OneMemClass.coe_one, one_slice] at this
  rintro _ ⟨v, rfl⟩
  refine mem_hull.2 ?_; rintro l u y _ s n rfl t
  have J := Poles.joins n (F.isConvex l); have J' : Joins (deg i) (deg l + u) fun _ => s := ⟨cv, J.2, fun _ => t⟩
  obtain ⟨M, f, q⟩ := Poles.exists_fraction n J.1 J'
  obtain ⟨z, w⟩ := k _ (.inr ⟨l, i, M, f, rfl⟩)
  have o := mul_mem (mul_mem (F.row_mem l) f.1) (F.col_mem i)
  have : R.see c m (R.act (deg i) (deg l + u) fun _ => s) * R.see c m (F.col i) = R.see c m (R.act (deg l) _ fun _ => y) * (R.see c m (F.col l) * R.see c m (F.row l * M * F.col i)) := by
    rw [← see_matrix_mul c m (F.col_mem l) o, ← see_matrix_mul c m (act_mem J) (mul_mem (F.col_mem l) o), ← see_matrix_mul (h := h) c m (act_mem J') (F.col_mem i), ← Matrix.mul_assoc (F.col l),
      ← Matrix.mul_assoc (F.col l), col_row, f.2, ← Matrix.mul_assoc, q]
  refine ⟨z • v, ?_⟩
  change (R.see c m (R.act (deg l) (deg l + u) fun _ => y) ⬝ F.slice c m e l) *ᵥ (z • v) = R.see c m (R.act (deg i) (deg l + u) fun _ => s) *ᵥ F.slice c m e i *ᵥ v
  rw [mulVec_mulVec, slice, slice, ← Matrix.mul_assoc _ (R.see c m (F.col i)), this]; simp only [← mulVec_mulVec]; congr 2
  exact funext fun _ => by rw [mulVec_diagonal, mulVec, dotProduct, Fintype.sum_unique, mulVec_diagonal, ← mul_assoc]; exact (mul_assoc ..).symm.trans (congrArg (· * v ()) w.symm)

theorem hull_of_mul {v} (k : p.Mem u y) (cv : Limit.IsConvex a.1) (l : (R.cone h c m).act a (a + u) y *ᵥ v ∈ F.hull p c m e (a + u)) : v ∈ F.hull p c m e a :=
  mem_hull.2 fun i u' z b s n q t => by
    have cb : Limit.IsConvex b.1 := q ▸ (Poles.joins n (F.isConvex i)).2
    have J := Poles.joins k cb; have o : z.1 ∈ Y.all.sec ↑(b - deg i) := q ▸ mem_step (p.sec n) _
    obtain ⟨W, w, x, -⟩ := p.inv k cb
    replace x : R.see c m W * (R.cone h c m).act b (b + u) y = (R.cone h c m).act b b 1 := (see_matrix_mul c m w (act_mem J)).symm.trans (congrArg _ x)
    have cancel {a : Deg H} {s} (ca : Limit.IsConvex a.1) (t : s ∈ Y.all.sec ↑(b - a)) : R.see c m W * (R.cone h c m).act a (b + u) (y * s) = (R.cone h c m).act a b s := by
      rw [← (R.cone h c m).mul ca cb J.2 t (J.3 0), ← Matrix.mul_assoc, x, (R.cone h c m).mul ca cb cb t (Y.all.one_mem_sub _), one_mul]
    obtain ⟨w, e⟩ := mem_hull.1 l (i := i) (p.mul n k) (by rw [q, add_assoc]) (mem_shift t u)
    replace e := congrArg (R.see c m W *ᵥ ·) e
    simp only [Mx.lin_apply, mulVec_mulVec] at e
    rw [(R.cone h c m).mul cv (Poles.joins k cv).2 J.2 (mem_step (p.sec k) a) (mem_shift t u), Subring.mem_center_iff.1 y.2, cancel cv t, ← Matrix.mul_assoc, Subring.coe_mul,
      cancel (F.isConvex i) o] at e
    exact ⟨w, e⟩

end Folding

end FormsAsCovers.Summit.Prime.Inner
