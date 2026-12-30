import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SubquotientBrackets

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

theorem equiv_of_rel {R V V' : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {X Y : Submodule R V} {X' Y' : Submodule R V'} (Γ : Submodule R (V × V'))
    (left : ∀ v ∈ Y, ∃ w ∈ Y', (v, w) ∈ Γ) (right : ∀ w ∈ Y', ∃ v ∈ Y, (v, w) ∈ Γ) (zero : ∀ t ∈ Γ, t.1 ∈ X ↔ t.2 ∈ X') :
    ∃ e : Y.map X.mkQ ≃ₗ[R] Y'.map X'.mkQ, ∀ v w, e v = w ↔ ∃ t ∈ Γ, X.mkQ t.1 = v ∧ X'.mkQ t.2 = w := by
  obtain ⟨Δ, mem⟩ : ∃ Δ : Submodule R (Y.map X.mkQ × Y'.map X'.mkQ), ∀ v, v ∈ Δ ↔ ∃ t ∈ Γ, X.mkQ t.1 = v.1 ∧ X'.mkQ t.2 = v.2 :=
    ⟨(Γ.map (X.mkQ.prodMap X'.mkQ)).comap (.prodMap (Submodule.subtype _) (Submodule.subtype _)), fun _ => exists_congr fun _ => and_congr_right' Prod.ext_iff⟩
  have same {v w v' w'} (k : (v, w) ∈ Δ) (l : (v', w') ∈ Δ) : v = v' ↔ w = w' := by
    obtain ⟨t, m, x, y⟩ := (mem _).1 (sub_mem k l)
    have := zero t m
    rwa [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero X', ← X.mkQ_apply, ← X'.mkQ_apply, x, y, Submodule.coe_eq_zero, Submodule.coe_eq_zero, Prod.mk_sub_mk, sub_eq_zero,
      sub_eq_zero] at this
  have each v : ∃ w, (v, w) ∈ Δ := by obtain ⟨_, v, m, rfl⟩ := v; obtain ⟨w, n, k⟩ := left v m; exact ⟨⟨_, w, n, rfl⟩, (mem _).2 ⟨_, k, rfl, rfl⟩⟩
  choose g k using each
  refine ⟨.ofBijective ⟨⟨g, fun v w => (same (k _) (add_mem (k v) (k w))).1 rfl⟩, fun c v => (same (k _) (Δ.smul_mem c (k v))).1 rfl⟩ ⟨fun v w => (same (k v) (k w)).2, ?_⟩,
    fun v w => .trans ⟨fun (e : g v = w) => e ▸ k v, fun l => (same (k v) l).1 rfl⟩ (mem (v, w))⟩
  rintro ⟨_, w, n, rfl⟩
  obtain ⟨v, m, l⟩ := right w n
  exact ⟨⟨_, v, m, rfl⟩, (same (v' := ⟨_, v, m, rfl⟩) (k _) ((mem _).2 ⟨_, l, rfl, rfl⟩)).1 rfl⟩

open CategoryTheory in
set_option maxHeartbeats 800000 in
theorem shadow_of_rel {K : Type} [OpField K] {V V' : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V} {X' Y' : Generic.Part V'} {W : Set (Deg H)}
    (Γ : ∀ a : W, Submodule Kᵐᵒᵖ (V.obj a × V'.obj a)) (left : ∀ a : W, ∀ v ∈ Y.row a, ∃ w ∈ Y'.row a, (v, w) ∈ Γ a) (right : ∀ a : W, ∀ w ∈ Y'.row a, ∃ v ∈ Y.row a, (v, w) ∈ Γ a)
    (zero : ∀ a, ∀ t ∈ Γ a, t.1 ∈ X.row a ↔ t.2 ∈ X'.row a) (step : ∀ a b : W, ∀ s ∈ 𝕐.all.deg H (b - a), ∀ t ∈ Γ a, ((V.act a b s).hom t.1, (V'.act a b s).hom t.2) ∈ Γ b) :
    ∃ g : Generic.Shadow (Y.mod X) (Y'.mod X') W, ∀ a, IsIso (g.app a) := by
  choose e iff using fun a : W => equiv_of_rel (Γ a) (left a) (right a) (zero a)
  refine ⟨⟨fun a => (e a).toModuleIso.hom, fun a b s m => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩, fun a => (e a).toModuleIso.isIso_hom⟩
  obtain ⟨t, n, x, y⟩ := (iff a v _).1 rfl
  have val {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X : Generic.Part V) (v : (Y.mod X).obj a) t (e : (X.row a).mkQ t = v.1) :
      (X.row b).mkQ ((V.act a b s).hom t) = (((Y.mod X).act a b s).hom v).1 := by
    rw [Generic.Part.act_mod m]; exact congrArg ((X.row a).mapQ _ _ (X.keeps m)) e
  exact (iff b (((Y.mod X).act a b s).hom v) (((Y'.mod X').act a b s).hom (e a v))).2 ⟨_, step a b s m t n, val Y X v t.1 x, val Y' X' (e a v) t.2 y⟩

def HasCoords {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X : Generic.Part V) {W : Set (Deg H)} (e : K) (D : W → Matrix Unit Unit K)
    (M : ∀ a b : W, ∀ s ∈ 𝕐.all.deg H (b - a), Matrix Unit Unit K) : Prop := ∃ Γ : ∀ a : W, Submodule Kᵐᵒᵖ (V.obj a × (Unit → K)), (∀ a t, ∃ v, (v, t) ∈ Γ a) ∧
  (∀ (a : W) v, v ∈ Y.row a ↔ ∃ t, (v, diagonal (fun _ => e) *ᵥ t) ∈ Γ a) ∧ (∀ a v t, (v, t) ∈ Γ a → (v ∈ X.row a ↔ D a *ᵥ t = 0)) ∧
    ∀ a b s k v t, (v, t) ∈ Γ a → ((V.act a b s).hom v, M a b s k *ᵥ t) ∈ Γ b

theorem HasCoords.shadow {K : Type} [OpField K] {V V' : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V} {X' Y' : Generic.Part V'} {W : Set (Deg H)} {e D M} :
    HasCoords (W := W) Y X e D M → HasCoords Y' X' e D M → ∃ g : Generic.Shadow (Y.mod X) (Y'.mod X') W, ∀ a, CategoryTheory.IsIso (g.app a) := by
  rintro ⟨Γ, all, top, bot, step⟩ ⟨Δ, all', top', bot', step'⟩
  have each (a : W) : ∃ U : Submodule Kᵐᵒᵖ (V.obj a × V'.obj a), ∀ v, v ∈ U ↔ ∃ t, (v.1, t) ∈ Γ a ∧ (v.2, t) ∈ Δ a :=
    ⟨⟨⟨⟨{v | ∃ t, (v.1, t) ∈ Γ a ∧ (v.2, t) ∈ Δ a}, fun ⟨s, x, y⟩ ⟨t, p, q⟩ => ⟨s + t, (Γ a).add_mem x p, (Δ a).add_mem y q⟩⟩, 0, (Γ a).zero_mem, (Δ a).zero_mem⟩,
      fun c _ ⟨t, x, y⟩ => ⟨c • t, (Γ a).smul_mem c x, (Δ a).smul_mem c y⟩⟩, fun _ => .rfl⟩
  choose U mem using each
  refine shadow_of_rel U ?_ ?_ ?_ ?_ <;> simp only [mem, top, top']
  exacts [fun a _ ⟨t, k⟩ => (all' a _).imp fun _ l => ⟨⟨t, l⟩, _, k, l⟩, fun a _ ⟨t, k⟩ => (all a _).imp fun _ l => ⟨⟨t, l⟩, _, l, k⟩,
    fun a _ ⟨t, k, l⟩ => (bot a _ t k).trans (bot' a _ t l).symm, fun a b s m _ ⟨t, k, l⟩ => ⟨_, step a b s m _ t k, step' a b s m _ t l⟩]

namespace Term
variable {S : F.Term p R f Θ W} {O : CellChoice f c} {i : Finset (Fin (d + 1)) × ν} {u : Deg H} {y y' : Subring.center 𝕐.Ring}

local notation:max "𝐝" i:max => g (Prod.snd i) + Finset.card (Prod.fst i) • Window.h (𝔸 (Prod.snd i))

variable (Q O m) in
def look {α β : Type} (M : Matrix α β (Op A.L)) := (Q.see c m M).map (O.φ m)

theorem look_mul {α β γ : Type} [Fintype β] {M : Matrix α β (Op A.L)} {T : Matrix β γ (Op A.L)} (x : ∀ i j, M i j ∈ Q.ring h) (y : ∀ i j, T i j ∈ Q.ring h) :
    look m Q O (M * T) = look m Q O M * look m Q O T := by rw [look, see_matrix_mul c m x y, Matrix.map_mul]; rfl

variable (S O m) in
def down (q : Cvx a.1) := Mx.lin ((S.onto O m).app a) ∘ₗ (((R.twist S.cv).cone h c m).map (O.φ m)).val q

theorem range_down (q : Cvx a.1) : (S.down m O q).range = Mx.img (look m Q O (Q.act (a + S.o) (a + S.o) 1)) := by
  rw [down, LinearMap.range_comp, Weak.Cone.range_val, ← Mx.img_mul]
  have le := (congrArg Mx.img ((S.onto O m).comm q q (𝕐.all.one_mem_sub a))).trans_le (Mx.img_mul_le ..)
  exact le.antisymm (saturated_iff_fg.2 (Mx.fg_img _) ((Weak.Rk_eq_sub le).trans (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ((S.onto O m).onto q)))))

theorem row_sub (x : S.tuple.IsTrue c X) (q : Cvx a.1) (k : p.Mem u y) (e : a + S.o = 𝐝 i + u) :
    (S.sub O X m).row a = (Mx.img (look m Q O (Q.act (𝐝 i) (a + S.o) (fun _ => y) * F.col i) * diagonal fun _ : Unit => O.φ m (od (proj X m)))).comap (S.down m O q) := by
  refine ((S.onto O m).row_pull q).trans (congrArg (Submodule.comap _) ((S.rowOf_lower O X m q).trans ?_))
  suffices ∀ (b : Deg H) (r : Cvx b.1), b = 𝐝 i + u → Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p X m) r)) =
      Mx.img (look m Q O (Q.act (𝐝 i) b (fun _ => y) * F.col i) * diagonal fun _ : Unit => O.φ m (od (proj X m))) from this _ _ e
  rintro _ r rfl
  have cv := F.isConvex i
  have : rowOf (F.parts p X m) cv = Mx.img (F.slice c m (proj X m) i) := by
    rw [← (kept x (proj_spec X m).1 (proj_spec X m).2).hull_eq, ← Weak.Cone.range_val _ cv, ← Submodule.map_comap_eq]; exact congrArg (Submodule.map _) (Submodule.ext fun _ => mem_whole cv)
  replace : rowOf (F.parts p X m) r = Mx.img ((Q.cone h c m).act (𝐝 i) (𝐝 i + u) y * F.slice c m (proj X m) i) := by
    rw [Mx.img_mul, ← this, rowOf, ← Submodule.map_comap_eq_of_surjective (Poles.bijective c m k (𝐝 i)).2 ((F.parts p X m).row _), rowOf, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg₂ Submodule.map (LinearMap.ext ((Q.cone h c m).val_step cv r (Model.Over.mem_step (p.sec k) _))) (Submodule.ext fun _ => step_iff k cv)
  rw [this, (saturated_iff_fg.2 (Mx.fg_img _)).closure_eq, Robustness.Values.grow_img, look_mul (act_mem (h := h) (Poles.joins k cv)) (F.col_mem i), slice, Matrix.map_mul,
    Matrix.map_mul, diagonal_map (map_zero _), Matrix.mul_assoc]; rfl

variable (S) in
theorem reaches (le : K ≤ W) (w : a ∈ Generic.window (Θ.D.κ m) (Θ.D.h m) K) : ∃ (i : Finset (Fin (d + 1)) × ν) (u y : _), p.Mem u y ∧ a + S.o = 𝐝 i + u := by
  obtain ⟨n, i, e⟩ := w
  obtain ⟨k, eq, -⟩ := S.rows n (Icc_subset_Icc_right le i)
  rw [Θ.on.kind, Θ.on.degree] at e
  obtain rfl | ⟨_, rfl, rfl⟩ := e
  · exact ⟨(∅, k), _, _, Poles.pow S.poles.1 (n * (N * (Θ.β * (m + 1)))), by simp only [eq, card_empty]; module⟩
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos (mem_Icc.1 i).1 (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos S.ready.suit.choose_spec.pos m.succ_pos)))
  exact ⟨(∅, k), _, _, p.mul (Poles.pow S.poles.1 j) S.poles.2.2,
    by rw [smul_add, smul_smul, e]; simp only [eq, card_empty, show ((𝕐.all.cox H).form Θ.z).g = Θ.z from rfl]; module⟩

variable (S) in
include S in
theorem isConvex_window (w : a ∈ Generic.window (Θ.D.κ m) (Θ.D.h m) K) : Cvx a.1 := by
  obtain ⟨n, i, rfl | ⟨z, k, rfl⟩⟩ := w; exact (convex P).Convex.nsmul_mem (Θ.D.ample m).nef n
  rw [Θ.on.kind] at k; obtain rfl := k
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos (mem_Icc.1 i).1 (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos S.ready.suit.choose_spec.pos m.succ_pos)))
  rw [show n • Θ.D.h m - ((𝕐.all.cox H).form Θ.z).g = n • Θ.𝔹.h + j • Θ.Φ + (Θ.Φ - Θ.z) by rw [Θ.on.degree, smul_add, smul_smul, e, show ((𝕐.all.cox H).form Θ.z).g = Θ.z from rfl]; module]
  exact up (p.isConvex S.poles.2.2) (up (p.isConvex (Poles.pow S.poles.1 j)) (nef Θ n))

theorem one_mem (i) : (F.row i * F.col i) () () ∈ F.ops p :=
  have j : Joins (𝐝 i) (𝐝 i) (1 : ℕ × ℕ × ℕ → 𝕐.Ring) := .one (F.isConvex i); have x := Poles.joins p.one j.1
  .inr ⟨i, i, Q.act _ _ 1, ⟨act_mem j, by rw [Q.mul j j, mul_one], 0, 1, _, p.one, x.mul j, Q.mul j x⟩, by rw [Matrix.mul_assoc, F.one_col]⟩

theorem look_zero (k : p.Mem u y) {b} (e : b = 𝐝 i + u) {t} : look m Q O (Q.act (𝐝 i) b (fun _ => y) * F.col i) *ᵥ t = 0 ↔ look m Q O (F.row i * F.col i) *ᵥ t = 0 := by
  subst e
  obtain ⟨M, mem, left, -⟩ := p.inv k (F.isConvex i)
  have ring := mul_mem (act_mem (h := h) (Poles.joins k (F.isConvex i))) (F.col_mem i)
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [← F.one_col, ← left, Matrix.mul_assoc, ← Matrix.mul_assoc (F.row i), look_mul (mul_mem (F.row_mem i) mem) ring, ← mulVec_mulVec, z, mulVec_zero]
  · rw [← F.one_col, ← F.col_row, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.act _ _ _), look_mul ring (mul_mem (F.row_mem i) (F.col_mem i)), ← mulVec_mulVec, z, mulVec_zero]

theorem exists_letter {j : Finset (Fin (d + 1)) × ν} {b v : Deg H} {s} (q : Cvx a.1) (r : Cvx b.1) (k : p.Mem u y) (n : p.Mem v y') (e : a + S.o = 𝐝 i + u) (e' : b + S.o = 𝐝 j + v)
    (mem : s ∈ 𝕐.all.deg H (b - a)) : ∃ M : Matrix Unit Unit (Op A.L), M () () ∈ F.ops p ∧ ∀ {c} (O : CellChoice f c) m w t, S.down m O q w = look m Q O (Q.act (𝐝 i) (a + S.o) (fun _ => y) * F.col i) *ᵥ t →
      S.down m O r ((((S.weak O).V m).act a b s).hom w) = look m Q O (Q.act (𝐝 j) (b + S.o) (fun _ => y') * F.col j) *ᵥ look m Q O M *ᵥ t := by
  have x : Joins (𝐝 i) (a + S.o) (fun _ => y.1) := e ▸ Poles.joins k (F.isConvex i); have x' : Joins (𝐝 j) (b + S.o) (fun _ => y'.1) := e' ▸ Poles.joins n (F.isConvex j)
  have o := Joins.twist (s := fun _ => 𝕐.all.value s) ⟨q, r, fun _ => Tests.Filtration.value_mem mem⟩ S.cv
  obtain ⟨M, f, eq⟩ : ∃ M, p.Fraction (𝐝 i) (𝐝 j) M ∧ Q.act (𝐝 j) (b + S.o) (fun _ => y') * M = Q.act _ _ ((fun _ => 𝕐.all.value s) * fun _ => y.1) := by
    have := o.mul x; rw [e'] at this ⊢; exact Poles.exists_fraction n (F.isConvex j) this
  refine ⟨F.row j * M * F.col i, .inr ⟨j, i, M, f, rfl⟩, fun O m w t val => ((S.onto O m).val_act q r mem w).trans ((congrArg (look m Q O (Q.act _ _ _) *ᵥ ·) val).trans ?_)⟩
  rw [mulVec_mulVec, mulVec_mulVec, ← look_mul (act_mem (h := h) o) (mul_mem (act_mem x) (F.col_mem i)), ← look_mul (mul_mem (act_mem x') (F.col_mem j)) (mul_mem (mul_mem (F.row_mem j) f.1) (F.col_mem i)),
    ← Matrix.mul_assoc, Q.mul x o, ← eq]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (F.col j), F.col_row, ← Matrix.mul_assoc (Q.act (𝐝 j) (𝐝 j) 1), f.one]

variable (S m) in
set_option maxHeartbeats 800000 in
theorem exists_coords (le : K ≤ W) : letI U := Generic.window (Θ.D.κ m) (Θ.D.h m) K
    ∃ (D : U → Matrix Unit Unit (Op A.L)) (M : ∀ a b : U, ∀ s ∈ 𝕐.all.deg H (b - a), Matrix Unit Unit (Op A.L)), (∀ a, D a () () ∈ F.ops p) ∧ (∀ a b s k, M a b s k () () ∈ F.ops p) ∧
      ∀ {c} (O : CellChoice f c) {X}, S.tuple.IsTrue c X → HasCoords (𝕐 := 𝕐) (S.sub O X m) (S.sub O ⊥ m) (O.φ m (od (proj X m))) (look m Q O <| D ·) fun a b s k => look m Q O (M a b s k) := by
  have cv (a : Generic.window (Θ.D.κ m) (Θ.D.h m) K) : Cvx a.1.1 := S.isConvex_window a.2
  choose i u y k e using fun a : Generic.window (Θ.D.κ m) (Θ.D.h m) K => S.reaches le a.2
  choose M ops step using fun (a b : Generic.window (Θ.D.κ m) (Θ.D.h m) K) s (mem : s ∈ 𝕐.all.deg H (b - a)) => exists_letter (F := F) (cv a) (cv b) (k a) (k b) (e a) (e b) mem
  refine ⟨fun a => F.row (i a) * F.col (i a), M, (one_mem <| i ·), ops, fun {c} O X x => ?_⟩
  let T (a : Generic.window (Θ.D.κ m) (Θ.D.h m) K) := look m Q O (Q.act (𝐝 (i a)) (a + S.o) (fun _ => y a) * F.col (i a))
  refine ⟨fun a => LinearMap.eqLocus (S.down m O (cv a) ∘ₗ .fst ..) (Mx.lin (T a) ∘ₗ .snd ..), fun a t => (range_down (cv a)).ge (show T a *ᵥ t ∈ _ from ?_), fun a v => ?_, fun a v t n => ?_,
    fun a b s mem v t => step a b s mem O m v t⟩
  · have j : Joins (𝐝 (i a)) (a + S.o) (fun _ => (y a).1) := e a ▸ Poles.joins (k a) (F.isConvex _)
    exact ⟨look m Q O (Q.act _ _ (fun _ => y a) * F.col (i a)) *ᵥ t, by
      rw [Mx.lin_apply, mulVec_mulVec, ← look_mul (act_mem (h := h) (.one j.2)) (mul_mem (act_mem j) (F.col_mem _)), ← Matrix.mul_assoc, Q.mul j (.one j.2), one_mul]⟩
  · refine (SetLike.ext_iff.1 (row_sub x (cv a) (k a) (e a)) v).trans (exists_congr fun t => eq_comm.trans ?_)
    exact (mulVec_mulVec t (T a) (diagonal fun _ : Unit => O.φ m (od (proj X m)))).symm.congr_right
  refine .trans ?_ ((show S.down m O (cv a) v = T a *ᵥ t from n).congr_left.trans (look_zero (k a) (e a)))
  rw [row_sub .bot (cv a) (k a) (e a), show proj (⊥ : c.Sub) m = 0 from norm_eq_zero.1 (by rw [← Op.rk_range, (proj_spec _ m).2]; exact rk_bot)]; simp

set_option maxHeartbeats 1600000 in
theorem exists_shadow {I : Type} [Countable I] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {π} {q : 𝒰.map π = tripleUltrafilter} {γ : I → B.G} {X : c.Sub} (O : CellChoice f (c.along π q)) (V plain) (le : K ≤ W)
    (same : ∀ a ∈ S.tuple.ops, ((c.twist γ).along π q).loc m (A.ι a) = (c.along π q).loc m (A.ι a)) (x : S.tuple.IsTrue (c.along π q) X) (x' : S.tuple.IsTrue ((c.twist γ).along π q) X) :
    letI O' : CellChoice f ((c.twist γ).along π q) := { V := V, consts := O.consts, plain := plain, C := O.C }
    ∃ g : Generic.Shadow ((S.sub O' X m).mod (S.sub O' ⊥ m)) ((S.sub O X m).mod (S.sub O ⊥ m)) (Generic.window (Θ.D.κ m) (Θ.D.h m) K), ∀ a, CategoryTheory.IsIso (g.app a) := by
  obtain ⟨D, M, u, v, k⟩ := S.exists_coords m le
  let O' : CellChoice f ((c.twist γ).along π q) := { V := V, consts := O.consts, plain := plain, C := O.C }
  have eq {M : Matrix Unit Unit (Op A.L)} (n : M () () ∈ F.ops p) : look m Q O' M = look m Q O M := Matrix.ext fun _ _ => congrArg (O.φ m <| Q.hide ·) (same _ n)
  have := k O' x'
  simp only [eq (u _), eq (v _ _ _ _)] at this
  exact HasCoords.shadow (K := (O.𝕋 m).base.C) this (k O x)

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
