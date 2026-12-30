import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.ConvexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix Filter
open QuaternionForms (Rk Mx.rk Mx.img Mx.lin Mx.img_le_img)
open Grand.Limit (Divisors)
open Grand.Variety (od)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P K L o α β γ δ : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}
  {z W h a b a' b' u v : Deg H} [Fintype o] [DecidableEq o] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {R R' S : Inner Y H A} (split : B.SplitsAt tripleUltrafilter) {c c' : B.Cell tripleUltrafilter} {m : ℕ} {η ε : ℝ}

theorem rk_blocks (x : Matrix α β K) (y : Matrix γ δ K) : Mx.rk (fromBlocks x 0 0 y) ≤ Mx.rk x + Mx.rk y := by
  classical
  rw [show fromBlocks x 0 0 y = fromRows 1 0 ⬝ (x ⬝ fromCols 1 0) + fromRows 0 1 ⬝ (y ⬝ fromCols 0 1) by ext (_ | _) (_ | _) <;> simp]
  refine (QuaternionForms.Mx.rk_add_le ..).trans (add_le_add ?_ ?_) <;> exact (QuaternionForms.Mx.rk_mul_le_right ..).trans (QuaternionForms.Mx.rk_mul_le_left ..)

theorem rk_missed [DecidableEq α] {S : Matrix α β K} {G : Matrix β α K} (reg : S * G * S = S) {E : Matrix α α K} (e : E ⬝ S = S) : Mx.rk ((1 - S * G) ⬝ E) + Mx.rk S ≤ Mx.rk E :=
  (Yoneda.rk_cols (G := 1 - S * G) E (z := S) (by rw [Matrix.sub_mul, reg]; simp)).2.trans (by simpa [mul_fromCols, e] using QuaternionForms.Mx.rk_mul_le_left E (fromCols (1 : Matrix α α K) S))

theorem joins_self (p : Cvx a.1) : Joins (Y := Y) a a fun _ => 1 := ⟨p, p, fun _ => Y.all.one_mem_sub a⟩

abbrev _root_.FormsAsCovers.Summit.Prime.Inner.Map.toHom (π : R.Map S) : Hom R S := ⟨π.app, π.isLocal, π.comm⟩

def IsFull (π : R.Map S) : Prop := ∀ (c : B.Cell tripleUltrafilter) (m) {a : Deg H}, Cvx a.1 → Mx.rk (S.on c m a a 1) ≤ Mx.rk (c.mat m (π.app a))

def Spanned (R : Inner Y H A) (a b : Deg H) (x : o → Subring.center Y.Ring) (δ : ℝ) : Prop := Interior.rank R b b - Mx.rk (.of fun r (l : o × _) => R.act a b (fun _ => x l.1) r l.2) ≤ δ

variable (a b) in
def NearlyAnnihilatesKer (s : Y.Ring) (π : R.Map S) (δ : ℝ) : Prop := Mx.rk (fromRows (π.app a) (R.act a b fun _ => s)) - Mx.rk (π.app a) ≤ δ

include split

theorem on_mul {e : Deg H} {s t : Y.Ring} (p : Joins a b fun _ => s) (q : Joins b e fun _ => t) : R.on c m b e (fun _ => t) ⬝ R.on c m a b (fun _ => s) = R.on c m a e fun _ => t * s :=
  R.on_mul split c m p q

theorem map_on (π : R.Map S) {s} (j : Joins a b s) : c.mat m (π.app b) ⬝ R.on c m a b s = S.on c m a b s ⬝ c.mat m (π.app a) :=
  (mat_mul split c m (fun x y => (π.isLocal x y j.2).1) (R.isLocal j)).trans ((congrArg _ (π.comm j)).trans (mat_mul split c m (S.isLocal j) fun x y => (π.isLocal x y j.1).1).symm)

theorem IsFull.img {π : R.Map S} (full : IsFull π) (p : Cvx a.1) : Mx.img (c.mat m (π.app a)) = Mx.img (S.on c m a a fun _ => 1) :=
  Grand.Lift.eq_of_rank (QuaternionForms.Mx.fg_img _) (QuaternionForms.Mx.fg_img _) (Mx.img_le_img.2 ⟨_, ((mat_mul split c m (fun x y => (π.isLocal x y p).1) (R.isLocal (joins_self p))).trans
    (congrArg _ (π.one p))).symm.trans (map_on split π (joins_self p))⟩) (full c m p)

theorem exists_inverse {p : R.Poles split} {y} (k : p.Mem u y) (l : Cvx a.1) : ∃ N : Matrix _ _ _, N ⬝ R.on c m a (a + u) (fun _ => y) = R.on c m a a (fun _ => 1) ∧
    R.on c m a (a + u) (fun _ => y) ⬝ N = R.on c m (a + u) (a + u) fun _ => 1 := by
  obtain ⟨N, ring, x, y⟩ := p.inv k l
  replace ring (i j) := (R.mem_ring.1 (ring i j)).1
  have loc := R.isLocal (Inner.Poles.joins k l)
  exact ⟨c.mat m N, (mat_mul split c m ring loc).trans (congrArg _ x), (mat_mul split c m loc ring).trans (congrArg _ y)⟩

set_option maxHeartbeats 400000 in
theorem Spanned.eventually {x : o → _} (k : Spanned R a b x ε) (j : ∀ l, Joins a b fun _ => (x l).1) (ca : Cvx a.1) (cb : Cvx b.1) (lt : ε < η) (p : R.Poles split) (c) :
    ∀ᶠ m in hyperfilter ℕ, ∀ {u v a' b' y w} {x' : o → Y.Ring}, p.Mem u y → p.Mem v w → a + u = a' → b + v = b' → (∀ l, x' l * y = w * (x l).1) → (∀ l, Joins a' b' fun _ => x' l) →
      ∃ C : o → Matrix _ _ _, Mx.rk (R.on c m b' b' (fun _ => 1) - ∑ l, R.on c m a' b' (fun _ => x' l) ⬝ C l) ≤ η := by
  refine (((split.tendsto_mat c (R.isLocal (joins_self cb))).sub (split.tendsto_mat c (M := .of fun r (l : o × _) => R.act a b (fun _ => x l.1) r l.2)
    fun _ _ => R.isLocal (j _) _ _)).eventually_le_const (lt_of_le_of_lt k lt)).mono fun m k => ?_
  rintro u v _ _ y w x' pu pv rfl rfl comm j'
  let S := c.mat m (.of fun r (l : o × _) => R.act a b (fun _ => x l.1) r l.2)
  obtain ⟨G, reg, -⟩ := QuaternionForms.Mx.regular S
  have small := rk_missed reg (E := R.on c m b b fun _ => 1) <| Matrix.ext fun r l => by
    have := on_mul (R := R) (c := c) (m := m) split (j l.1) (joins_self cb)
    rw [one_mul] at this; exact congrFun₂ this r l.2
  change Mx.rk (R.on c m b b fun _ => 1) - Mx.rk S ≤ η at k
  obtain ⟨N, -, inv⟩ := exists_inverse (c := c) (m := m) split pv cb
  have ju := Inner.Poles.joins pu ca
  have jv := Inner.Poles.joins pv cb
  replace small := (QuaternionForms.Mx.rk_mul_le_left _ N).trans ((QuaternionForms.Mx.rk_mul_le_right (R.on c m b (b + v) fun _ => w) _).trans ((le_sub_iff_add_le.2 small).trans k))
  rw [show S * G = ∑ l, R.on c m a b (fun _ => x l) ⬝ G.submatrix (l, ·) id from Matrix.ext fun _ _ => by rw [Matrix.sum_apply]; exact Fintype.sum_prod_type _,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, on_mul split (joins_self cb) jv, mul_one, inv, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul] at small
  refine ⟨fun l => R.on c m a (a + u) (fun _ => y) ⬝ G.submatrix (l, ·) id ⬝ R.on c m b b (fun _ => 1) ⬝ N, .trans (le_of_eq (congrArg (Mx.rk <| _ - ·) (Finset.sum_congr rfl fun l _ => ?_))) small⟩
  simp only [← Matrix.mul_assoc]
  rw [on_mul split ju (j' l), on_mul split (j l) jv, comm]

set_option maxHeartbeats 400000 in
theorem NearlyAnnihilatesKer.eventually {π : R.Map S} {s} (k : NearlyAnnihilatesKer a b s π ε) (j : Joins (Y := Y) a b fun _ => s) (lt : ε < η) (p : R.Poles split) (q : S.Poles split) (c : B.Cell tripleUltrafilter) :
    ∀ᶠ m in hyperfilter ℕ, ∀ {u y a' b'}, p.Mem u y → q.Mem u y → a + u = a' → b + u = b' → ∃ C : Matrix _ _ _, Mx.rk (R.on c m a' b' (fun _ => s) - C ⬝ c.mat m (π.app a')) ≤ η := by
  have loc (x y) := (π.isLocal x y j.1).1
  refine (((split.tendsto_mat c (M := fromRows (π.app a) (R.act a b fun _ => s)) (Sum.rec loc (R.isLocal j))).sub (split.tendsto_mat c loc)).eventually_le_const (lt_of_le_of_lt k lt)).mono fun m k => ?_
  rintro u y _ _ pu qu rfl rfl
  obtain ⟨G, reg, -⟩ := QuaternionForms.Mx.regular (c.mat m (π.app a))
  have null : c.mat m (π.app a) ⬝ (1 - G * c.mat m (π.app a)) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, reg]; simp
  have small := Summit.Model.rk_frobenius (fromCols (1 : Matrix (Fin (S.n a)) _ _) 0) (fromRows (c.mat m (π.app a)) (R.on c m a b fun _ => s)) (1 - G * c.mat m (π.app a))
  have part := QuaternionForms.Mx.rk_mul_le_right (fromCols 0 (1 : Matrix (Fin (R.n b)) _ _)) (fromRows (c.mat m (π.app a)) (R.on c m a b fun _ => s) ⬝ (1 - G * c.mat m (π.app a)))
  simp only [← Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, null, QuaternionForms.Mx.rk_zero] at small part
  rw [show c.mat m (fromRows (π.app a) (R.act a b fun _ => s)) = fromRows (c.mat m (π.app a)) (R.on c m a b fun _ => s) from fromRows_map ..] at k
  obtain ⟨N, -, inv⟩ := exists_inverse (c := c) (m := m) split pu j.1
  obtain ⟨M, back, -⟩ := exists_inverse (c := c) (m := m) split qu j.1
  have ju := Inner.Poles.joins pu j.1
  have jv := Inner.Poles.joins pu j.2
  have j' : Joins (Y := Y) (a + u) (b + u) fun _ => s := ⟨ju.2, jv.2, by rw [add_sub_add_right_eq_sub]; exact j.3⟩
  have one {a : Deg H} (p : Cvx a.1) : c.mat m (π.app a) ⬝ R.on c m a a (fun _ => 1) = c.mat m (π.app a) :=
    (mat_mul split c m (fun x y => (π.isLocal x y p).1) (R.isLocal (joins_self p))).trans (congrArg _ (π.one p))
  have comm : M ⬝ c.mat m (π.app (a + u)) = c.mat m (π.app a) ⬝ N := by
    rw [← one ju.2, ← inv, ← Matrix.mul_assoc (c.mat m _), map_on split π ju, ← Matrix.mul_assoc, ← Matrix.mul_assoc, back, ← map_on split π (joins_self j.1), one j.1]
  refine ⟨R.on c m b (b + u) (fun _ => y) ⬝ R.on c m a b (fun _ => s) ⬝ G ⬝ M, (congrArg Mx.rk ?_).trans_le ((QuaternionForms.Mx.rk_mul_le_left _ N).trans
    ((QuaternionForms.Mx.rk_mul_le_right (R.on c m b (b + u) fun _ => y) _).trans (part.trans (by linarith only [small, k]))))⟩
  rw [Matrix.mul_assoc _ M, comm]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [sub_left_inj, on_mul split j jv, ← Subring.mem_center_iff.1 y.2 s, ← on_mul split ju j', Matrix.mul_assoc, inv, on_mul split (joins_self ju.2) j', mul_one]

variable {k : Fits X z W h}

variable (k) in
omit split in
def Fits.row (s : Bool) : Deg H := bif s then high k.support else low k.support

variable (k) in
open Classical in
def Fits.scalars (x : Bool → o → Subring.center Y.Ring) (g : Deg H) (l : Bool × o) : Subring.center Y.Ring := if g = k.row l.1 then x l.1 l.2 else 0

set_option maxHeartbeats 400000 in
theorem missed_le {q : R'.Map R} (full : IsFull q) {x : Bool → o → _} (ne : low k.support ≠ high k.support) (j : ∀ s l, Joins a (k.row s + a) fun _ => Subtype.val (x s l)) (p : Cvx a.1)
    (small : ∀ s, ∃ C : o → Matrix _ _ _, Mx.rk (R.on c m (k.row s + a) (k.row s + a) (fun _ => 1) - ∑ l, R.on c m a (k.row s + a) (fun _ => (x s l).1) ⬝ C l) ≤ η) :
    missed c m k q.toHom (k.scalars x) a ≤ η + η := by
  choose C small using small
  obtain ⟨ψ, e⟩ := Mx.img_le_img.1 (full.img (c := c) (m := m) split p).ge
  have cv (s) : Cvx (k.row s + a).1 := s.rec (k.rows.1.add p) (k.rows.2.1.add p)
  have col (s t l) : R.on c m (k.row s + a) (k.row s + a) (fun _ => 1) ⬝ c.mat m (q.toHom.arrow.column (k.scalars x) (k.row s) a (t, l)) ⬝ ψ =
      if s = t then R.on c m a (k.row s + a) fun _ => (x s l).1 else 0 := by
    have key {y} (j : Joins a (k.row s + a) fun _ => y) : R.on c m (k.row s + a) (k.row s + a) (fun _ => 1) ⬝ c.mat m (R.act a (k.row s + a) (fun _ => y) ⬝ q.app a) ⬝ ψ = R.on c m a _ fun _ => y := by
      rw [← mat_mul split c m (R.isLocal j) fun x y => (q.isLocal x y p).1, Matrix.mul_assoc, Matrix.mul_assoc _ _ ψ, ← e]
      erw [on_mul split (joins_self p) j, mul_one, on_mul split j (joins_self j.2), one_mul]
    rw [Arrow.column, Fits.scalars]
    obtain rfl | n := eq_or_ne s t
    · rw [ite_eq_left rfl, ite_eq_left rfl]; exact key (j s l)
    have zero : Joins (Y := Y) a (k.row s + a) fun _ => 0 := ⟨p, cv s, fun _ => zero_mem _⟩
    rw [ite_eq_right n, ite_eq_right (by cases s <;> cases t; exacts [(n rfl).elim, ne, ne.symm, (n rfl).elim])]
    exact (key zero).trans (left_eq_add.1 (.trans (congrArg _ (add_zero _).symm) (R.on_add split c m zero zero)))
  let D (l : Bool × o) : Matrix (Fin (R'.n a)) (k.TwoRowIndex R.n a) _ := ψ ⬝ bif l.1 then fromCols 0 (C true l.2) else fromCols (C false l.2) 0
  have key {α β : Type} [Fintype α] [Fintype β] (E : Matrix α α (Op (c.Λ m).L)) (S : Matrix α β _) (D) : Mx.rk E - Mx.rk S ≤ Mx.rk (E - S ⬝ D) := by
    have := QuaternionForms.Mx.rk_add_le (E - S ⬝ D) (S ⬝ D)
    rw [sub_add_cancel] at this; linarith [QuaternionForms.Mx.rk_mul_le_left S D]
  refine (key _ _ (.of fun l => D l.1 l.2)).trans ((congrArg Mx.rk ?_).trans_le ((rk_blocks ..).trans (add_le_add (small false) (small true))))
  rw [Matrix.mul_assoc, show _ ⬝ Matrix.of (fun l : _ × _ => D l.1 l.2) = ∑ l, Term.stack k c m q.toHom.arrow (k.scalars x) a l ⬝ D l from
    Matrix.ext fun _ _ => by rw [Matrix.sum_apply]; exact Fintype.sum_prod_type _, Matrix.mul_sum]
  simp only [D, Term.stack, Fits.win, ← Matrix.mul_assoc, fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add, fromRows_mul]
  have lo := col false; have hi := col true
  dsimp only [Fits.row, Bool.cond_false, Bool.cond_true, id] at lo hi ⊢
  simp only [lo, hi]
  ext (_ | _) (_ | _) <;> simp [Matrix.sum_apply, Fintype.sum_prod_type]

variable {split} {f τ : Op (c.Λ m).L →+* L} {size : _ → ℝ} (t : Term R split k c m f size) (s : Term S split k c m f size) {π : R.Map S}

set_option maxHeartbeats 800000 in
theorem Term.exists_factor {μ} (N : Kernels μ τ) (syl : Far.Lift.IsSylvester μ) {o o'} (x : t.Z a = N.row (split := split) k o a) (y : s.Z a = N.row (split := split) k o' a) (site : S.site = R.site)
    (full : IsFull π) {σ} (j : Joins (Y := Y) a b fun _ => σ) (natural : Mx.img ((k.win fun g => c.mat m (π.app (g + a))).map f * t.Z a) ≤ Mx.img (s.Z a))
    (same : ∀ i, (c.mat m (π.app (k.row i + a))).map f = ((c.mat m (π.app _)).map R.hide).map (τ.comp od) ∧
      (S.on c m (k.row i + a) (k.row i + a) fun _ => 1).map f = ((S.on c m _ _ fun _ => 1).map R.hide).map (τ.comp od)) (C : ∀ g, Matrix _ _ _) :
    ∃ (U : Matrix _ _ L) (V : Matrix _ _ L), t.act a b σ = t.proj b ⬝ (k.win fun g => R.on c m (g + a) (g + b) (fun _ => σ) - C g ⬝ c.mat m (π.app (g + a))).map f ⬝ U +
      V ⬝ (s.proj a ⬝ (k.win fun g => c.mat m (π.app (g + a))).map f) := by
  have hide : S.hide (K := Op (c.Λ m).L) = R.hide := by simp only [Inner.hide, site]
  have eq : (k.win fun g => (c.mat m (π.app (g + a))).map R.hide).map (τ.comp od) = (k.win fun g => c.mat m (π.app (g + a))).map f := by
    rw [k.window_map₄, k.window_map₄]; exact congr(fromBlocks $((same false).1) 0 0 $((same true).1)).symm
  have odd {g g' : Deg H} {s} (l : Cvx g.1) (u : Cvx g'.1) (n : s ∈ X.self.all.sec ↑(g' - g)) : Joins (g + a) (g' + a) fun _ => Diagonal.PartialClassEmbedding.ground Y (X.self.oddCopy s) :=
    ⟨l.add j.1, u.add j.1, fun _ => Diagonal.PartialClassEmbedding.ground_mem Y (mem_moved (Model.Over.oddCopy_mem n) a)⟩
  have le {n n' : Deg H → ℕ} {x : ∀ g, Matrix (Fin (S.n (g + a))) (Fin (n (g + a))) (Op (c.Λ m).L)} {y : ∀ g, Matrix _ (Fin (n' (g + a))) _}
      (l : ∀ g : Deg H, Cvx g.1 → Mx.img (x g) ≤ Mx.img (y g)) : Mx.img (k.win x) ≤ Mx.img (k.win y) := by
    choose! C e using fun g p => Mx.img_le_img.1 (l g p)
    exact Mx.img_le_img.2 ⟨k.win C, by simp [Fits.win, fromBlocks_multiply, e _ k.rows.1, e _ k.rows.2.1]⟩
  rw [Kernels.row] at x y; rw [hide] at y
  obtain ⟨G, nat⟩ := Mx.img_le_img.1 natural
  obtain ⟨κ, U, _, V, null, one⟩ := N.exact syl (k.win_mul_symbols_comm o o' j.1 j.1 R.hide R.hide (fun g => (c.mat m (π.app (g + a))).map R.hide) fun _ _ _ l u n => by
      rw [← Matrix.map_mul, ← Matrix.map_mul]; exact congrArg (Matrix.map · _) (map_on split π (odd l u n)))
    (k.win_mul_symbols_comm o' o' j.1 j.1 R.hide R.hide (fun g => (S.on c m (g + a) (g + a) fun _ => 1).map R.hide) fun _ _ _ l u n => by
      simp only [← Matrix.map_mul, on_mul split (odd l u n) (joins_self (odd l u n).2), on_mul split (joins_self (odd l u n).1) (odd l u n), one_mul, mul_one])
    (by simp only [Fits.win, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.map_mul, mul_one,
      fun {g : Deg H} (p : Cvx g.1) => on_mul (R := S) (c := c) (m := m) (a := g + a) split (joins_self (p.add j.1)) (joins_self (p.add j.1)), k.rows.1, k.rows.2.1])
    ((le fun g p => img_map_le _ (full.img (a := g + a) split (p.add j.1)).le).antisymm (le fun g p => img_map_le _ (full.img (a := g + a) split (p.add j.1)).ge))
    (G := (QuaternionForms.Mx.regular (s.Z a)).choose) (y ▸ (QuaternionForms.Mx.regular (s.Z a)).choose_spec.1)
    (by rw [← x, ← y, eq, Matrix.mul_assoc, nat, ← Matrix.mul_assoc, ← Term.proj, s.proj_zero, Matrix.zero_mul])
  rw [← x, ← y, eq, ← Term.proj] at one
  replace null := congrArg (Matrix.map · (τ.comp od)) null
  simp only [Matrix.map_mul, eq, Matrix.map_zero _ (map_zero _)] at null
  refine ⟨κ.map (τ.comp od) * U, t.act a b σ ⬝ V, (Matrix.mul_one _).symm.trans ?_⟩
  rw [← one, show (k.win fun g => R.on c m (g + a) (g + b) (fun _ => σ) - C g ⬝ c.mat m (π.app (g + a))) =
    (k.win fun g => R.on c m (g + a) (g + b) fun _ => σ) - k.win C ⬝ k.win fun g => c.mat m (π.app (g + a)) by simp [Fits.win, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add],
    Matrix.map_sub _ f.map_sub, Matrix.map_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc _ (t.Z a), show t.act a b σ ⬝ t.Z a = 0 by
      rw [← t.proj_mul j.1 j.2 (j.3 0), Matrix.mul_assoc, t.proj_zero, Matrix.mul_zero]]
  replace null := (Matrix.mul_assoc _ _ U).symm.trans ((congrArg (· ⬝ U) null).trans (Matrix.zero_mul _))
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, null, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, Term.act]

end FormsAsCovers.Summit.Prime.Lift
