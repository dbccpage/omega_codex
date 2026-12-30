import Gln.GaussianModel.Varieties.Contraction.Rounding.Module
import Gln.GaussianModel.Varieties.Contraction.ApproximateExactness

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract.Layout
open CategoryTheory RamanujanBound Function Finset Toric Local Local.Value TensorProduct
open Round (Ranks Weight Values)
open Jets (rlen)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks} [Nonempty S.ι]
  {L : Layout S G} [L.Divisible] {X : Variety A} [e : Embedded X S] [Jets.Base X] {w : ℕ} {x y : L.Ops X} {n : ℤ}

theorem rep_mem {M : G.Mod Λ _} {N : ℚ → Submodule Λ M} (wh : ∀ c, M.Whole (N c)) (maps : ∀ c d, M.Maps (L.between X c d) (N c) (N d)) {c d} (h : x ∈ L.deg X (d - c)) :
    ∀ q ∈ N c, rep M x q ∈ N d := deg_induction (P := fun c d x _ => ∀ q ∈ N c, rep M x q ∈ N d) (fun c o _ => rep_op M o ▸ wh c o)
  (fun c d _ l => by rw [rep_gen M (L.adm_between ..) l]; obtain ⟨_, _, _, l, rfl⟩ := l; exact maps c d l)
  (fun _ _ _ _ _ _ a b q m => map_add (rep M) .. ▸ add_mem (a q m) (b q m)) (fun _ _ _ _ _ _ _ _ a b q m => map_mul (rep M) .. ▸ b _ (a q m)) h

variable (L X) in
abbrev generic := L.weak X (L.self X) 1

variable (L X) in
def Natural (n : ℤ) (u : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ (L.integral X)), Module.End Λ M) : Prop := ∃ h : u (L.generic X) 1 ∈ (L.toric X).deg n,
  ∀ {Λ : Type} [Ring Λ] {M : G.Mod Λ _} {w act a b} (q), Linked (w := w) M act → act a b (arrow (between_mem h q)) = u M

theorem Natural.of_op {u : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _), _} (o) (h : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _), u M = M.op o) : L.Natural X 0 u := by
  have : (L.generic X).op o 1 = L.ofOp X o := mul_one (M := L.Ops X) _
  simp only [Natural, h, this]
  exact ⟨.op o, @fun _ _ _ _ _ a b q l => by obtain rfl : a = b := (by omega); exact l.op _⟩

theorem Natural.of_act {u : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _), _} {k} (l : Large (L.whole X n) k) (h : ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _), u M = M.act k) : L.Natural X n u := by
  have : u (L.generic X) 1 = L.gen X k := by rw [h]; exact mul_one (M := L.Ops X) _
  simp only [Natural, this]
  exact ⟨gen_mem l, fun q m => (m.gen _ (q ▸ l)).trans (h _).symm⟩

namespace Kernel
variable {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) (E : L.Plain X)

structure Chart where
  n : ℕ
  vec : Fin n → Vec K.P K.frame K.bounds × Vec E.P E.frame (e.bounds L.u)
  cov : Fin n → Cov K.P K.frame × Cov E.P E.frame

section
variable {K E} (c d : K.Chart E) (M : G.Mod Λ (L.integral X))

def Chart.co (j : Shape [c.n]) : K.prod M E →ₗ[Λ] M := M.eval (c.cov j.2).1 ∘ₗ (K.half M).eval (c.cov j.2).2
def Chart.re (j : Shape [c.n]) : M →ₗ[Λ] K.prod M E := (K.half M).pure (c.vec j.2).2 ∘ₗ M.pure (c.vec j.2).1

theorem Chart.natural_op (o j i) : L.Natural X 0 fun M => d.co M j ∘ₗ (K.prod M E).op o ∘ₗ c.re M i :=
  .of_op (K.frame.shift (E.frame.shift o * G.mat _ (pair (d.cov j.2).2 (c.vec i.2).2.1)) * G.mat _ (pair (d.cov j.2).1 (c.vec i.2).1.1)) fun M => LinearMap.ext fun q => by
    rw [map_mul, Module.End.mul_apply, ← eval_pure, ← eval_op, map_mul]
    exact congrArg (M.eval _) ((eval_op (Q := (K.half M).toValue) ..).trans (congrArg _ (eval_pure ..)))

theorem Chart.natural_one (j i) : L.Natural X 0 fun M => d.co M j ∘ₗ 1 ∘ₗ c.re M i := by simpa only [map_one] using c.natural_op d 1 j i

theorem Chart.natural_act {𝔣 : G.Frame} [G.Has 𝔣] {H H' m} (a : K.bounds.Adm H) (b : (e.bounds L.u).Adm H')
    (k : Entries (fun i => tens₂ (tens₂ (L.whole X n i) (H i)) (H' i)) m) (j i) : L.Natural X n fun M => d.co M j ∘ₗ (K.prod M E).act (𝔣.ker m) ∘ₗ c.re M i :=
  have a := Bounds.adm_tens (𝓑 := L.integral X) ⟨n, le_rfl⟩ a
  have : G.Has (E.frame.mul 𝔣) := inferInstance
  have : G.Has (K.frame.mul (E.frame.mul 𝔣)) := ⟨G.mul_mem K.has.mem this.mem⟩
  have l := k.coefs (l := (d.cov j.2).2) (v := (c.vec i.2).2)
  .of_act (l.coefs (l := (d.cov j.2).1) (v := (c.vec i.2).1)).large fun M => LinearMap.ext fun q =>
    (congrArg (M.eval _) ((K.half M).eval_act (Bounds.adm_tens a b) k ..)).trans (M.eval_act a l _ _ q)

end

theorem exists_chart (p) {D} (h : IsPiece E.frame (e.bounds L.u) D) : ∃ c : K.Chart E, ∀ {Λ : Type} [Ring Λ] (M : G.Mod Λ _) {N}, M.Whole N →
    Coords (c.co M) (c.re M) N ((K.half M).sub _ _ _ (K.piece M N p) ⊓ (K.half M).part _ _ D) := by
  obtain ⟨m, u, k, mu, su⟩ := (show IsPiece K.frame K.bounds _ from ⟨_, K.based p, _, K.card_le p⟩).exists_coords
  obtain ⟨n, v, l, mv, sv⟩ := h.exists_coords
  refine ⟨⟨m * n, Prod.map u v ∘ finProdFinEquiv.symm, Prod.map k l ∘ finProdFinEquiv.symm⟩, fun M N w => ⟨fun _ _ m => mem_sub.1 (mem_sub.1 m.1 _).1 _,
    fun _ _ m => pure_mem (Q := (K.half M).toValue) (w.sub.inf whole_part).stable (pure_mem w.stable m (mu _)) (mv _), fun s h => ?_⟩⟩
  refine .trans (Fintype.sum_equiv ((Equiv.punitProd _).trans finProdFinEquiv.symm) _ (fun j => (K.half M).pure (v j.2) (M.pure (u j.1) (M.eval (k j.1) ((K.half M).eval (l j.2) s))))
    fun _ => rfl) (.trans ?_ (sv (K.half M).toValue s h.2))
  rw [Fintype.sum_prod_type_right]; exact sum_congr rfl fun j _ => (map_sum ((K.half M).pure (v j)) ..).symm.trans (congrArg _ (su M.toValue _ (mem_sub.1 h.1 (l j)).2))

theorem exists_mat {p a b} (h : IsPiece E.frame (e.bounds L.u) (E.deg (b + tw (p + 1)))) (k : IsPiece E.frame (e.bounds L.u) (E.deg (b + tw p))) {x y : Fin (w + S.width + 2)}
    (hx : x.1 = a + tw (p + 1)) (hy : y.1 = a + tw p) : ∃ m, ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {z N} {ρ : Ranks (L.Window X w)}, L.Sheaf X z M N → Presents ρ M N →
    ρ m = rlen Λ ((K.terms M E N (p + 1) a b).map (K.step M E p)) := by
  obtain ⟨c, h⟩ := K.exists_chart E (p + 1) h
  obtain ⟨d, k⟩ := K.exists_chart E p k
  have nat := c.natural_act d (𝔣 := .one) (.inr ⟨p, le_rfl⟩) (L.adm_whole ..) (.diagonal (K.diff_mem p))
  have q : y.1 - x.1 = tw p - tw (p + 1) := by omega
  refine ⟨⟨fun _ => (L.toric X).line _ x, fun _ => (L.toric X).line _ y, fun i j => arrow (between_mem (nat j i).1 q)⟩, @fun Λ _ _ M z N ρ s ⟨act, l, r⟩ => (r ..).trans ?_⟩
  rw [funext₂ fun j i => (nat j i).2 q l, hx]
  exact (h M (s.fine _).whole).rank (k M (s.fine _).whole) (K.step_mem M E s.maps p a b)

variable (M : G.Mod Λ (L.integral X)) (b : ℤ)

def acts : L.Ops X →+* Module.End Λ (K.prod M (L.line X)) := rep (L.sec X (K.value M))

def topSubmodule (N : Submodule Λ M) (p : ℕ) (c : ℚ) : Submodule Λ (K.prod M (L.line X)) := L.top X (K.value M) (K.part M N p) (c + (b + tw p : ℤ))

theorem tops_eq_terms (N : ℤ → _) (p a) (g : ℤ) : K.topSubmodule M b (N (a + tw p)) p g = K.terms M (L.line X) N p a (b + g) := by rw [topSubmodule, ← Int.cast_add, add_left_comm, ← add_assoc]; rfl

variable {M} in
theorem acts_mem {N} (wh : M.Whole N) (p) {c d} (h : x ∈ L.deg X (d - c)) : ∀ s ∈ K.topSubmodule M b N p c, K.acts M x s ∈ K.topSubmodule M b N p d :=
  have wh : (K.value M).Whole (K.part M N p) := wh.sub.inf whole_part
  rep_mem (M := L.sec X (K.value M)) (whole_top wh) (maps_top wh.stable) (by rwa [add_sub_add_right_eq_sub])

theorem step_acts (p x) : Commute (K.step M (L.line X) p) (K.acts M x) := Ops.induction x
  (fun o => LinearMap.ext (by rw [show K.acts M _ = _ from rep_op (L.sec X (K.value M)) o]; exact K.linear_δ M p o))
  (fun _ _ a l => LinearMap.ext (by rw [show K.acts M _ = _ from rep_gen (L.sec X (K.value M)) a l]; obtain ⟨_, _, _, l, rfl⟩ := l; exact (K.hom_δ M p).act a l))
  (fun _ _ => map_add (K.acts M) .. ▸ .add_right) fun _ _ => map_mul (K.acts M) .. ▸ .mul_right

def chart (p : ℕ) (c : ℚ) : K.Chart (L.line X) := (K.exists_chart (L.line X) p (L.isPiece X (c + (b + tw p : ℤ)))).choose

variable {M} in
theorem coords {N} (wh : M.Whole N) (p c) : Coords ((K.chart b p c).co M) ((K.chart b p c).re M) N (K.topSubmodule M b N p c) :=
  (K.exists_chart (L.line X) p (L.isPiece X (c + (b + tw p : ℤ)))).choose_spec M wh

theorem natural_op (c d : K.Chart (L.line X)) (o j i) : L.Natural X 0 fun M => d.co M j ∘ₗ K.acts M (L.ofOp X o) ∘ₗ c.re M i := by
  have {Λ : Type} [Ring Λ] (M : G.Mod Λ _) : K.acts M (L.ofOp X o) = (K.prod M (L.line X)).op o := rep_op (L.sec X (K.value M)) o
  simpa only [this] using c.natural_op d o j i

theorem natural_gen (c d : K.Chart (L.line X)) {H k} (a : (e.bounds L.u).Adm H) (l : Large H k) (j i) : L.Natural X 0 fun M => d.co M j ∘ₗ K.acts M (L.gen X k) ∘ₗ c.re M i := by
  obtain ⟨𝔣, _, m, l, rfl⟩ := l
  have {Λ : Type} [Ring Λ] (M : G.Mod Λ _) : K.acts M (L.gen X (𝔣.ker m)) = (K.prod M (L.line X)).act (𝔣.ker fun i => (m i).map Algebra.TensorProduct.includeRight) :=
    (rep_gen (L.sec X (K.value M)) a l.large).trans (K.sec_act M a l)
  simp only [this]
  exact c.natural_act d K.bounds.one a (fun i p q => tmul_mem (tmul_mem (by simpa [whole] using X.one_mem) one_mem_one) (l i p q)) j i

attribute [irreducible] chart Chart.co Chart.re
attribute [local irreducible] acts step topSubmodule

def matrix (p q : ℕ) (u : Module.End (L.Ops X)ᵐᵒᵖ (K.prod (L.generic X) (L.line X))) (c d) : L.Ops X →+ Matrix (Fin (K.chart b q d).n) (Fin (K.chart b p c).n) (L.Ops X) :=
  .mk' (fun x j i => (K.chart b q d).co _ ((), j) (u (K.acts _ x ((K.chart b p c).re _ ((), i) (1 : L.Ops X))))) fun _ _ => by
    simp only [map_add, LinearMap.add_apply]; rfl

theorem matrix_apply (p q u c d j i) : K.matrix b p q u c d x j i = (K.chart b q d).co _ ((), j) (u (K.acts _ x ((K.chart b p c).re _ ((), i) (1 : L.Ops X)))) := rfl

theorem matrix_mul {p q r c d f u v} (h : ∀ s ∈ K.topSubmodule (L.generic X) b ⊤ p d, u s ∈ K.topSubmodule _ b ⊤ q d) (k : Commute u (K.acts _ y)) (m : x ∈ L.deg X (d - c)) :
    K.matrix b q r v d f y * K.matrix b p q u c d x = K.matrix b p r (v * u) c f (y * x) := Matrix.ext fun j i => by
  have wh : (L.generic X).Whole ⊤ := fun _ _ => id
  have := (K.coords b wh q d).sum _ (h _ (K.acts_mem b wh p m _ ((K.coords b wh p c).re_mem ((), i) (1 : L.Ops X) trivial)))
  refine .trans ?_ ((congrArg (fun s => (K.chart b r f).co _ ((), j) (v (K.acts _ y s))) this).trans (congrArg _ (congrArg v ?_)))
  · simp only [map_sum, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
    have (g : L.Ops X →ₗ[(L.Ops X)ᵐᵒᵖ] L.Ops X) z : g 1 * z = g z := (g.map_smul (.op z) 1).symm.trans (congrArg g (one_mul z))
    rw [Matrix.mul_apply]; refine sum_congr rfl fun l _ => ?_
    exact this ((K.chart b r f).co _ ((), j) ∘ₗ v ∘ₗ K.acts _ y ∘ₗ (K.chart b q d).re (L.generic X) ((), l)) _
  · rw [map_mul]; exact (LinearMap.congr_fun k _).symm

abbrev coaction (p : ℕ) : (L.toric X).Coaction where
  n c := (K.chart b p c).n
  φ := K.matrix b p p 1
  mul := K.matrix_mul b (fun _ => id) (.one_left _)
  mem := deg_induction (P := fun c d x _ => ∀ j i, K.matrix b p p 1 c d x j i ∈ L.deg X 0) (fun _ o _ j i => (K.natural_op _ _ o ((), j) ((), i)).1)
    (fun _ _ _ l j i => (K.natural_gen _ _ (L.adm_between ..) l ((), j) ((), i)).1) (fun _ _ _ _ _ _ a b j i => by rw [map_add]; exact add_mem (a j i) (b j i))
    fun _ _ _ _ _ m _ _ x y j i => by
      rw [← mul_one 1, ← K.matrix_mul b (fun _ => id) (.one_left _) m, Matrix.mul_apply]
      exact Submodule.sum_mem _ fun l _ => add_zero (0 : ℚ) ▸ Ops.Deg.mul (x l i) (y j l)

theorem step_mem_tops (p c) : ∀ s ∈ K.topSubmodule M b ⊤ (p + 1) c, K.step M (L.line X) p s ∈ K.topSubmodule M b ⊤ p c := by unfold topSubmodule step; exact K.δ_top M p c b

def arrows (p : ℕ) {a a' : Fin (w + S.width + 2)} (q : a'.1 - a.1 = tw p - tw (p + 1)) : (K.coaction b (p + 1)).functor (twists _ w) a ⟶ (K.coaction b p).functor _ a' :=
  Coaction.hom (K.matrix b (p + 1) p (K.step _ _ p)) (fun c x m j i => by
    rw [← one_mul x, ← mul_one (K.step ..), ← K.matrix_mul b (d := c) (fun _ => id) (.one_left _) (cast_mem m), Matrix.mul_apply]
    refine sum_mem fun l _ => between_mem (cast_mem ((L.toric X).mul_mem (b := (tw p - tw (p + 1) : ℤ)) ((K.coaction b _).mem (cast_mem m) l i) ?_)) q
    rw [matrix_apply, map_one, step]
    exact (Chart.natural_act (𝔣 := .one) _ _ (.inr ⟨p, le_rfl⟩) (L.adm_whole ..) (.diagonal (K.diff_mem p)) ((), j) ((), l)).1)
    (K.matrix_mul b (K.step_mem_tops _ b p _) (K.step_acts ..)) (K.matrix_mul b (fun _ => id) (.one_left _))

variable (S w) in
def place (g : ℤ) : Fin (w + S.width + 2) := .ofNat _ g.toNat

theorem place_eq {g : ℤ} (h : 0 ≤ g ∧ g ≤ w) : (place S w g).1 = g := by rw [place, Fin.val_ofNat, Nat.mod_eq_of_lt] <;> omega

variable (w) in
def round : (L.toric X).graded.Kernel w where
  X p := (K.coaction b (p + 2)).functor _ (place S w (b + tw (p + 2)))
  d p := if q : _ then K.arrows b (p + 2) q else 0
  d_d p := by
    split_ifs <;> try simp only [Limits.comp_zero, Limits.zero_comp]
    refine NatTrans.ext (funext fun P => Subtype.ext (Subtype.ext ((blow_mul (P := P) (Q := P)
      (K.matrix_mul b (r := p + 2) (f := P.a) (v := K.step _ _ (p + 2)) (K.step_mem_tops _ b (p + 3) _) (K.step_acts ..)) (𝟙 P) (𝟙 P) rfl).trans (Matrix.ext fun j i => ?_))))
    exact (congrArg _ (K.step_step ..)).trans (map_zero ((K.chart b _ _).co (L.generic X) _))

variable (w) in
theorem scalar (z : G.O) [Central z] : (K.round w b).Scalar ((L.toric X).center (central_op z)) where
  mem V j i := cast_mem ((L.toric X).mul_mem (V.mem j i) (.op z))
  map p P f q := hom_ext fun j i => by
    have k s : (K.chart b (p + 2) P.a).co (L.generic X) ((), j.2) (K.acts _ (L.ofOp X z) s) = (L.generic X).op z ((K.chart b (p + 2) P.a).co _ ((), j.2) s) := by
      rw [show K.acts (L.generic X) _ = _ from (by unfold acts; exact rep_op (L.sec X (K.value (L.generic X))) z : _ = (K.prod _ (L.line X)).op z), Chart.co]
      exact (congrArg ((L.generic X).eval _) (eval_op (Q := (K.half _).toValue) ..)).trans ((eval_op ..).trans (by simp only [Central.shift]; rfl))
    change K.matrix b _ _ 1 _ _ (entry j.1 i.1 f.1) j.2 i.2 = _
    rw [q, entry_center, matrix_apply, map_mul]; exact k _

variable {v : Values} {F : L.Window X w ⥤ v.C} [F.Additive] {M : G.Mod v.R (L.integral X)} {N : ℤ → Submodule v.R M} {act} (sh : Shows F act (N ·.1)) {z : G.O}

def carry (p a c) := sh.lift (((K.coaction b p).functor _ a).obj ((L.toric X).line _ c)) ((K.chart b p c).re M)

variable (h : L.Sheaf X z M N) (l : Linked M act)
include h l

theorem carry_bij (p a c) : Function.Injective (K.carry b sh p a c) ∧ (K.carry b sh p a c).range = K.topSubmodule M b (N a.1) p c :=
  sh.lift_bij (P := ((K.coaction b p).functor _ a).obj ((L.toric X).line _ c)) (K.coords b (h.fine _).whole p c) fun j i => by
    have := (K.natural_op (K.chart b p c) (K.chart b p c) 1 j i).2 (sub_self (a.1 : ℤ)) l
    simp only [map_one (L.ofOp X)] at this
    exact this.trans (by rw [map_one])

theorem carry_acts (p a) : Intertwines (K.acts M) ((K.coaction b p).functor _ a ⋙ F) (K.carry b sh p a) := by
  have key {c d x} (m : x ∈ L.deg X (d - c)) (n : ∀ j i, L.Natural X 0 fun M => (K.chart b p d).co M j ∘ₗ K.acts M x ∘ₗ (K.chart b p c).re M i) :=
    sh.lift_map (f := ((K.coaction b p).functor _ a).map (arrow (T := L.toric X) (tw := fun c : ℚ => c) m)) (K.coords b (h.fine _).whole p c) (K.coords b (h.fine _).whole p d)
      (fun j i => (n j i).2 (sub_self (a.1 : ℤ)) l) (K.acts_mem b (h.fine _).whole p m)
  refine fun c d x => deg_induction (P := fun c d x m => ∀ s, K.carry b sh p a d (lin (((K.coaction b p).functor _ a ⋙ F).map (arrow (T := L.toric X) (tw := fun c : ℚ => c) m)) s) =
    K.acts M x (K.carry b sh p a c s)) (fun c o m => key m (K.natural_op _ _ o)) (fun c d k m => key _ (K.natural_gen _ _ (L.adm_between ..) m)) ?_ ?_
  · intro c d x y m n i j s
    rw [map_add, LinearMap.add_apply, ← i, ← j, ← map_add]
    exact congrArg (fun f => K.carry b sh p a d (lin f s)) (((K.coaction b p).functor _ a ⋙ F).map_add (f := arrow (T := L.toric X) m) (g := arrow (T := L.toric X) n))
  · intro _ c d x y m n _ i j s
    rw [map_mul, Module.End.mul_apply, ← i, ← j, ← lin_comp]
    exact congrArg (fun f => K.carry b sh p a d (lin (((K.coaction b p).functor _ a ⋙ F).map f) s)) (free_ext fun _ _ => (entry_through ((L.toric X).elt x) ((L.toric X).elt y) ..).symm)

theorem carry_step (p : ℕ) {a a' g} (x : a.1 = g + tw (p + 1)) (y : a'.1 = g + tw p) (q) (c : ℤ) (s) :
    K.carry b sh p a' c (lin (F.map ((K.arrows b p (a := a) q).app ((L.toric X).line _ (c : ℚ)))) s) = K.step M _ p (K.carry b sh _ a c s) :=
  sh.lift_map (f := (K.arrows b p q).app ((L.toric X).line _ (c : ℚ))) (K.coords b (h.fine _).whole _ c) (K.coords b (h.fine _).whole p c) (fun j i => by
    have := (Chart.natural_act (𝔣 := .one) (K.chart b (p + 1) c) (K.chart b p c) (.inr ⟨p, le_rfl⟩) (L.adm_whole ..) (.diagonal (K.diff_mem p)) j i).2 q l
    unfold step
    refine .trans (congrArg _ (free_ext fun _ _ => ?_)) this
    exact show K.matrix b _ _ _ _ _ 1 _ _ = _ by rw [matrix_apply, map_one, step]; rfl)
    (show ∀ s ∈ K.topSubmodule M b (N a.1) _ c, _ ∈ K.topSubmodule M b (N a'.1) _ c by rw [x, y, tops_eq_terms, tops_eq_terms]; exact K.step_mem M _ h.maps _ _ _) s

end Kernel
end GaussianVarieties.Contract.Layout
