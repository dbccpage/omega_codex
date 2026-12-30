import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.CoveringRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.Corners

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open QuaternionForms (Rk Mx.img Mx.rk Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (even odd spare even_or_odd)
open Grand.Variety (od)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P K L α β γ o : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H}
  [OpField K] [OpField L] [Fintype α] [Fintype β] [Fintype γ] [Fintype o] [DecidableEq o] {n : Deg H → ℕ}

theorem hide_dvd (R : Inner Y H A) {e : K} (h : ∀ g : Laurent.Sym, (∀ t ∈ B.rows, g t = t) → e ∣ spare g • e) (w) : od e ∣ w ↔ R.hide e ∣ w := by
  obtain ⟨T, -, few, l⟩ := (Nominal.lies e).exists_countable
  obtain ⟨p, q⟩ := (exists_back (R.site.trans even)).choose_spec
  obtain ⟨a, ea⟩ := Site.exists_extend few (exists_back (R.site.trans even)).choose.injective.injOn
  obtain ⟨b, eb⟩ := Site.exists_extend few odd.injective.injOn
  have c := few.preimage (R.site.trans even).injective
  obtain ⟨k, far⟩ := exists_far c c
  obtain ⟨g, fix, eg⟩ := exists_over R k
  have back (t) : (b * (spare g)⁻¹) (spare g t) = b t := by simp
  obtain ⟨f, x, y⟩ := exists_patch (g := a) (k := b * (spare g)⁻¹) few (c.image fun t => spare g (even (R.site t)))
    (Set.disjoint_right.2 <| by rintro _ ⟨t, m, rfl⟩; simpa [eg] using Set.disjoint_right.1 far ⟨t, m, rfl⟩) <| Set.disjoint_left.2 <| by
    rintro _ ⟨t, m, rfl⟩ ⟨_, ⟨s, n, rfl⟩, eq⟩
    rw [back, eb (even (R.site s)) n, ea t m] at eq
    by_cases o : ∃ s, R.site.trans even s = t
    · obtain ⟨u, rfl⟩ := o; rw [p] at eq; simp at eq
    exact o ⟨s, odd.injective (eq.trans (q t o))⟩
  have one : R.hide e = f • e := QuaternionForms.move_eq _ l fun t m => (x t m).trans (ea t m)
  have two : od e = f • spare g • e := .trans (QuaternionForms.move_eq (g := f * spare g) _ l fun t m => by
    by_cases o : ∃ s, R.site.trans even s = t
    · obtain ⟨u, rfl⟩ := o; exact (y _ ⟨u, m, rfl⟩).trans ((back _).trans (eb _ m))
    refine (congrArg f ?_).trans ((x t m).trans ((ea t m).trans (q t o)))
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := even_or_odd t; swap; simp
    simpa using fix t (by_contra fun n => o ((R.range_site.ge n).imp fun _ => congrArg even))) (mul_smul ..)
  rw [one, two]
  exact ⟨(map_dvd (MulSemiringAction.toRingHom _ K f) (h g fix)).trans, (map_dvd (MulSemiringAction.toRingHom _ K f)
    (by simpa using map_dvd (MulSemiringAction.toRingHom _ K (spare g)) (h g⁻¹ fun t m => Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm))).trans⟩

theorem mat_mul (split : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m) {x : Matrix α β (Op A.L)} {y : Matrix β γ (Op A.L)} (a : ∀ i j, B.IsLocal (A.ι (x i j))) (b : ∀ i j, B.IsLocal (A.ι (y i j))) :
    c.mat m x * c.mat m y = c.mat m (x * y) :=
  let O := split.ring.comap A.ι.toRingHom
  let x' : Matrix α β O := .of (⟨_, a · ·⟩)
  let y' : Matrix β γ O := .of (⟨_, b · ·⟩)
  (Matrix.map_mul (f := (split.loc c m).comp (A.ι.toRingHom.restrict O _ fun _ => id)) (L := x') (M := y')).symm.trans (congrArg (c.mat m) (Matrix.map_mul (f := O.subtype) (L := x') (M := y')))

theorem isShift_map {R R' : Inner Y H A} (split : B.SplitsAt tripleUltrafilter) {a b : Deg H} {x : ∀ g, Matrix (Fin (R'.n (g + b))) (Fin (R.n (g + a))) (Op A.L)}
    (loc : ∀ {g : Deg H} i j, Grand.Limit.IsConvex (g + a).1 → Grand.Limit.IsConvex (g + b).1 → x g i j ∈ rowRing A split)
    (comm : ∀ {g g' : Deg H} {t}, Joins (g + a) (g' + a) t → Joins (g + b) (g' + b) t → x g' ⬝ R.act _ _ t = R'.act _ _ t ⬝ x g) : IsShift R R' a b x := by
  refine ⟨fun i j p q => (loc i j p q).1, fun c m g g' t p q => ?_⟩
  have same {g : Deg H} (p q) : (c.mat m (x g)).map (oddSiteHom B.rowsᶜ) = (c.mat m (x g)).map (oddSiteHom ∅) :=
    Matrix.ext fun i j => oddRelocation_eq_of_disjoint (lies_loc (loc i j p q).1 (loc i j p q).2 m) disjoint_compl_right
  rw [← same p.1 q.1, ← same p.2 q.2, ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · _) ((mat_mul split c m (fun i j => (loc i j p.2 q.2).1) (R.isLocal p)).trans
    ((congrArg _ (comm p q)).trans (mat_mul split c m (R'.isLocal q) fun i j => (loc i j p.1 q.1).1).symm))

theorem opens_of_poles {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {p : R.Poles split} (pos : 0 ≤ z.1) (k : p.Mem z 1) (c m) : Opens z (groundCone R split c m) := ⟨pos, fun a b => by
  by_cases l : Grand.Limit.IsConvex a.1 ∧ b = a + z; swap; exact ⟨0, fun u e => (l ⟨u, by rw [← e, add_sub_cancel]⟩).elim⟩
  obtain ⟨u, rfl⟩ := l
  obtain ⟨N, ring, x, y⟩ := p.inv k u
  replace ring (i j) := (R.mem_ring.1 (ring i j)).1
  have loc := R.isLocal (Inner.Poles.joins k u)
  simp only [map_one]
  exact ⟨c.mat m N, fun _ _ => ⟨(mat_mul split c m ring loc).trans (congrArg _ x), (mat_mul split c m loc ring).trans (congrArg _ y)⟩⟩⟩

namespace Term

variable {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {k : Fits X z W h} {c : B.Cell tripleUltrafilter} {m : ℕ} {f : Op (c.Λ m).L →+* L} {size}
  (t : Term R split k c m f size) {a b : Deg H} {s : Y.Ring}

def proj (a : Deg H) := 1 - t.Z a * (QuaternionForms.Mx.regular (t.Z a)).choose

def act (a b : Deg H) (s : Y.Ring) := t.proj b ⬝ (k.win fun g => R.on c m (g + a) (g + b) fun _ => s).map f

theorem proj_mul (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) (mem : s ∈ Y.all.sec ↑(b - a)) : t.act a b s ⬝ t.proj a = t.act a b s := by
  obtain ⟨x, e⟩ := Mx.img_le_img.1 (t.natural p q (isShift_act R split fun _ => mem))
  have : t.act a b s ⬝ t.Z a = 0 := (Matrix.mul_assoc ..).trans ((congrArg (t.proj b ⬝ ·) e).trans
    (by rw [← Matrix.mul_assoc, proj, sub_mul, (QuaternionForms.Mx.regular _).choose_spec.1, one_mul, sub_self, Matrix.zero_mul]))
  rw [proj, Matrix.mul_sub, ← Matrix.mul_assoc, this]; simp

abbrev cone : Weak.Cone L Y fun a => R.n (low k.support + a) + R.n (high k.support + a) :=
  have j {a b g : Deg H} {s} (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) (m : s ∈ Y.all.sec ↑(b - a)) (l : Grand.Limit.IsConvex g.1) : Joins (g + a) (g + b) fun _ => s :=
    ⟨l.add p, l.add q, fun _ => by rwa [add_sub_add_left_eq_sub]⟩
  { act a b s := (t.act a b s).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    add p q u v := congrArg (submatrix · finSumFinEquiv.symm finSumFinEquiv.symm) (show t.act _ _ (_ + _) = t.act _ _ _ + t.act _ _ _ by
      simp only [act, ← Matrix.mul_add, ← Matrix.map_add f f.map_add, Fits.win, fromBlocks_add, add_zero, ← R.on_add split c m (j p q u k.rows.1) (j p q v k.rows.1),
        ← R.on_add split c m (j p q u k.rows.2.1) (j p q v k.rows.2.1)]; rfl)
    mul p q r u v := (submatrix_mul_equiv ..).trans <| congrArg (submatrix · finSumFinEquiv.symm finSumFinEquiv.symm) <| (Matrix.mul_assoc ..).symm.trans <| by
      rw [t.proj_mul q r v]
      simp only [act, Matrix.mul_assoc, ← Matrix.map_mul, Fits.win, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        R.on_mul split c m (j p q u k.rows.1) (j q r v k.rows.1), R.on_mul split c m (j p q u k.rows.2.1) (j q r v k.rows.2.1)]; rfl }

open CategoryTheory Limits in
attribute [local instance] Abelian.hasFiniteBiproducts in
set_option maxHeartbeats 800000 in
theorem rank_module (Ψ : Matrix o o L →+* K) (l : o) (opens : Opens z (groundCone R split c m)) {S : Type} [Ring S] [RamanujanBound.BigLength S] {Λ : _ ⥤ GenericFibreTheory.Rational.Spaces S}
    (lifts : Far.Lift.Lifts Λ size) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Grand.Limit.IsConvex (a i).1) (q : ∀ j, Grand.Limit.IsConvex (b j).1) {s : α → β → X.self.Ring}
    (mem : ∀ i j, s i j ∈ X.self.all.sec ↑(b j - a i)) (among : Among t.rows t.secs a b s) :
    Fintype.card o * Rk (Generic.matrix (cornerCone Ψ l t.cone).module a b fun i j => Y.all.of (b j - a i) (ground Y (s i j))).range ⊥ =
      .ofReal (RamanujanBound.rank (biproduct.matrix fun i j => (onOps _ (blur _) ⋙ Λ).map (k.even opens R.hide (p i) (q j) (mem i j)))) := by
  classical
  have key := t.rank opens lifts p q mem among
  rw [rk_rest (G := blockDiagonal' fun j => (QuaternionForms.Mx.regular (t.Z (b j))).choose)
    (by rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]; exact congrArg _ (funext fun _ => (QuaternionForms.Mx.regular _).choose_spec.1)), add_right_inj] at key
  rw [rank_cone _ p q fun i j => ground_mem Y (mem i j), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine congrArg _ ((rank_corner₂ Ψ l (tiles fun i j => t.cone.act (a i) (b j) (ground Y (s i j)))).trans ((QuaternionForms.Mx.rk_submatrix (tiles fun i j => t.act (a i) (b j) (ground Y (s i j)))
    (.sigmaCongrRight fun _ => finSumFinEquiv.symm) (.sigmaCongrRight fun _ => finSumFinEquiv.symm)).trans (.trans (congrArg Mx.rk ?_) key)))
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one, ← blockDiagonal'_sub]
    ext ⟨j, r⟩ ⟨i, u⟩
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single j fun _ n => by simp only [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul, Finset.sum_const_zero]]
    simp only [blockDiagonal'_apply_eq]; rfl

variable {P' ρ : Type} [Divisors P'] {d' : ℕ} [NeZero d'] {X' : Summit.Model P' d'} {Y' : X'.Over} {H' : (convex P').Convex} {R' : Inner Y' H' A} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H'}
  (q : Arrow R R') (F : R'.Folding deg) (x : Deg H → o → Subring.center Y.Ring) (mem : ∀ (g : Deg H) l, (x g l).1 ∈ Y.all.sec g)

variable (k c m) in
def stack (a : Deg H') (l : o) : Matrix (k.TwoRowIndex R.n (q.row a)) (Fin (R'.n a)) (Op (c.Λ m).L) := fromRows (c.mat m (q.column x _ a l)) (c.mat m (q.column x _ a l))

include mem split in
theorem stack_comm {a b : Deg H'} {s} (p : Joins a b s) (l) :
    stack k c m q x b l ⬝ R'.on c m a b s = k.win (fun g => R.on c m (g + q.row a) (g + q.row b) (q.ring <| s ·)) ⬝ stack k c m q x a l := by
  have key {g : Deg H} (u : Grand.Limit.IsConvex g.1) : c.mat m (q.column x g b l) ⬝ R'.on c m a b s = R.on c m (g + q.row a) (g + q.row b) (q.ring <| s ·) ⬝ c.mat m (q.column x g a l) :=
    (mat_mul split c m (fun _ _ => (q.column_mem (split := split) x mem p.2 u ..).1) (R'.isLocal p)).trans ((congrArg _ (q.column_comm x mem p u l)).trans (mat_mul split c m
      (R.isLocal ⟨u.add (q.joins p).1, u.add (q.joins p).2, by rw [add_sub_add_left_eq_sub]; exact (q.joins p).3⟩) fun _ _ => (q.column_mem (split := split) x mem p.1 u ..).1).symm)
  simp only [stack, Fits.win, fromRows_mul, fromBlocks_mul_fromRows, key k.rows.1, key k.rows.2.1, Matrix.zero_mul, add_zero, zero_add]

def entry (a : Deg H') (i : o) := (t.proj (q.row a) ⬝ (stack k c m q x a i).map f).submatrix finSumFinEquiv.symm id

include mem in
theorem entry_comm {a b : Deg H'} {s} (j : Joins a b fun _ => s) (i) : t.entry q x b i ⬝ (R'.on c m a b fun _ => s).map f = t.cone.act _ _ (q.ring s) ⬝ t.entry q x a i := by
  refine .trans ?_ (submatrix_mul_equiv (t.act (q.row a) (q.row b) (q.ring s)) _ _ finSumFinEquiv.symm _).symm
  rw [← Matrix.mul_assoc, t.proj_mul (q.joins j).1 (q.joins j).2 ((q.joins j).3 0), act, Matrix.mul_assoc, ← Matrix.map_mul (f := f), ← stack_comm (split := split) q x mem j,
    Matrix.map_mul (f := f), ← Matrix.mul_assoc]; rfl

include mem in
theorem entry_col (i j r) : (t.entry q x (deg i) j ⬝ (c.mat m (F.col i)).map f) r () =
    (blockDiagonal' (fun i => t.proj (q.row (deg i))) ⬝ (c.mat m (q.cover F k x)).map f) ⟨i, finSumFinEquiv.symm r⟩ j := by
  have key {g : Deg H} (u : Grand.Limit.IsConvex g.1) := mat_mul split c m (y := F.col i) (fun a b => (q.column_mem (split := split) x mem (F.isConvex i) u j a b).1)
    fun _ _ => R'.isLocal_κ split (F.const _).2
  change (t.proj (q.row (deg i)) ⬝ (stack k c m q x (deg i) j).map f ⬝ (c.mat m (F.col i)).map f) (finSumFinEquiv.symm r) () = _
  rw [Matrix.mul_assoc, ← Matrix.map_mul, stack, fromRows_mul, key k.rows.1, key k.rows.2.1, mul_apply (M := blockDiagonal' _), Fintype.sum_sigma,
    Fintype.sum_eq_single i fun _ n => by simp only [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul, Finset.sum_const_zero]]
  simp only [blockDiagonal'_apply_eq]
  rw [mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

theorem ker_proj (a : ρ → Deg H) : (Mx.lin (blockDiagonal' (t.proj <| a ·))).ker = Mx.img (blockDiagonal' (t.Z <| a ·)) := by
  refine ge_antisymm ?_ fun v (e : _ *ᵥ v = 0) => ⟨blockDiagonal' (fun i => (QuaternionForms.Mx.regular (t.Z (a i))).choose) *ᵥ v, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact (mulVec_mulVec ..).trans (by simp [← blockDiagonal'_mul, proj, sub_mul, (QuaternionForms.Mx.regular _).choose_spec.1, ← Pi.zero_def])
  change blockDiagonal' (1 - fun i => t.Z (a i) * (QuaternionForms.Mx.regular (t.Z (a i))).choose) *ᵥ v = 0 at e
  rw [blockDiagonal'_sub, blockDiagonal'_one, sub_mulVec, one_mulVec, sub_eq_zero, blockDiagonal'_mul, ← mulVec_mulVec] at e; exact e.symm

theorem entry_rank (a : Deg H') (cv : Grand.Limit.IsConvex a.1) :
    Mx.rk (t.cone.act (q.row a) (q.row a) 1) - Mx.rk (t.cone.act _ (q.row a) 1 ⬝ .of fun r (b : o × _) => t.entry q x a b.1 r b.2) ≤
    letI E := k.win fun g => R.on c m (g + q.row a) (g + q.row a) fun _ => 1; Mx.rk E - Mx.rk (E ⬝ .of fun r (b : o × _) => stack k c m q x a b.1 r b.2) := by
  have key {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : γ ≃ α) (p : Matrix α α L) (E : Matrix α α _) (S : Matrix α β _) (k : p ⬝ E.map f ⬝ p = p ⬝ E.map f) :
      Mx.rk ((p ⬝ E.map f).submatrix e e) - Mx.rk ((p ⬝ E.map f).submatrix e e ⬝ (p ⬝ S.map f).submatrix e (Equiv.refl _)) ≤ Mx.rk E - Mx.rk (E ⬝ S) := by
    have := Model.rk_frobenius p (E.map f) (S.map f)
    rw [← Matrix.map_mul, Weak.Action.rk_map, Weak.Action.rk_map] at this
    rw [submatrix_mul_equiv, QuaternionForms.Mx.rk_submatrix, QuaternionForms.Mx.rk_submatrix, ← Matrix.mul_assoc, k]; linarith
  have u := key finSumFinEquiv.symm (t.proj (q.row a)) (k.win fun g => R.on c m (g + q.row a) (g + q.row a) fun _ => 1) (.of fun r (b : o × _) => stack k c m q x a b.1 r b.2)
    (t.proj_mul (q.isConvex cv) (q.isConvex cv) (Y.all.one_mem_sub _))
  exact u

include mem in
set_option maxHeartbeats 400000 in
theorem exists_link {c' : B.Cell tripleUltrafilter} (Φ : Matrix o o L →+* Op (c'.Λ m).L) (l : o) {p} (fixed : ∀ g : Laurent.Sym, (∀ t ∈ B.rows, g t = t) → Φ p ∣ spare g • Φ p)
    (img : Mx.img p = (Mx.img (blockDiagonal' fun i => t.Z (q.row (deg i)))).comap (Mx.lin ((c.mat m (q.cover F k x)).map f)))
    (loc : ∀ x, B.IsLocal x → c'.loc m x = Φ (.diagonal fun _ => f (c.loc m x))) : letI Γ := cornerCone (R'.hide.comp Φ) l t.cone
    ∃ φ : ∀ a : Deg H', Grand.Limit.IsConvex a.1 → (R'.cone split c' m).Row a →ₗ[(Op (c'.Λ m).L)ᵐᵒᵖ] Γ.Row (q.row a),
      (∀ {a b : Deg H'} {s} u w (n : s ∈ Y'.all.sec ↑(b - a)) (k : q.ring s ∈ _) v, φ b w ((R'.cone split c' m).step n v) = Γ.step k (φ a u v)) ∧
      (∀ v, od (Φ p) ∣ F.equiv split c' m v ↔ ∀ i, φ _ (F.isConvex i) (v i) = 0) ∧
      (∀ a u v, Γ.val (q.isConvex u) (φ a u v) = (∑ i, (t.entry q x a i).map (cornerAddHom (R'.hide.comp Φ) l i)) *ᵥ (R'.cone split c' m).val u v) ∧
      ∀ a u, Fintype.card o * (Mx.rk (Γ.act (q.row a) (q.row a) 1) - QuaternionForms.Rk.real (φ a u).range ⊥) ≤ letI E := k.win fun g => R.on c m (g + q.row a) (g + q.row a) fun _ => 1
        Mx.rk E - Mx.rk (E ⬝ .of fun r (b : o × _) => stack k c m q x a b.1 r b.2) := by
  obtain ⟨φ, comm, zero, val, rank⟩ := exists_maps (R'.hide.comp Φ) l (R'.cone split c' m) t.cone (ring := q.ring) q.isConvex (t.entry q x) fun {a b s} j =>
    ⟨(R'.on c m a b fun _ => s).map f, Matrix.ext fun _ _ => congrArg R'.hide (loc _ (R'.isLocal j _ _)), t.entry_comm q x mem j⟩
  refine ⟨φ, comm, fun v => ?_, val, fun a u => by rw [mul_sub, rank, rank_corner₂]; exact t.entry_rank q x a u⟩
  refine (hide_dvd R' fixed _).trans ((dvd_iff_rows (R'.hide.comp Φ) l (Q := blockDiagonal' (fun i => t.proj (q.row (deg i))) ⬝ (c.mat m (q.cover F k x)).map f)
    (by rw [img, QuaternionForms.Mx.lin_mul, LinearMap.ker_comp, t.ker_proj]) _).trans (Sigma.forall.trans (forall_congr' fun i => ?_)))
  rw [zero ((c.mat m (F.col i)).map f) ((F.val_eq v i).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => congrArg R'.hide (loc _ (R'.isLocal_κ split (F.const _).2))))),
    ← finSumFinEquiv.symm.forall_congr_right]
  simp only [t.entry_col q F x mem]

end Term

end FormsAsCovers.Summit.Prime.Lift
