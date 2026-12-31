import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.CoordinateSubstitution
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.OrdinaryPoints

noncomputable section
namespace GaussianFoundations.Points
open Variety Filter
variable {k : Type} [Field k] [Ground k] {ι κ μ α X Y A V : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (c : Coords (Idx X) A) {E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}
  {d e : Idx X →₀ ℕ}

namespace Coords

def col (d : Idx X →₀ ℕ) (u : X → ι → k) (w : V) (i : ι) : V := c.ev d (u · i) • w

def op {κ : Type} [Fintype κ] (e : Idx X →₀ ℕ) (B : X → Matrix ι κ k) : (κ → V) →ₗ[A] ι → V := .pi fun i => ∑ a, c.ev e (B · i a) • .proj a

variable (V E) in
def values : Submodule A (ι → V) := .span A {x | ∃ (d : _) (u : X → ι → k) (w : V), (∀ i, IsForm d (u · i)) ∧ (∀ p, u p ∈ E p) ∧ c.col d u w = x}

section
omit [Finite ι] [Module k V] [IsScalarTower k A V]
variable {u : X → ι → k} (w : V)

theorem op_col {κ : Type} [Fintype κ] {B : X → Matrix ι κ k} {u : X → κ → k} (h : ∀ i a, IsForm e (B · i a)) (m : ∀ a, IsForm d (u · a)) :
    c.op e B (c.col d u w) = c.col (e + d) (fun p => act (B p) (u p)) w := by
  ext i
  simp only [op, col, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_smul, ← Finset.sum_smul,
    ← c.ev_mul (h _ _) (m _), ← map_sum]
  congr 2; ext; simp [act_apply]

theorem smul_col {g : X → k} (h : IsForm e g) (m : ∀ a, IsForm d (u · a)) : c.ev e g • c.col d u w = c.col (e + d) (fun p => g p • u p) w := by
  ext i; simp [col, c.ev_mul h (m i), mul_smul]

theorem col_sub (u v : X → ι → k) : c.col d (fun p => u p - v p) w = c.col d u w - c.col d v w :=
  funext fun i => map_sub ((smulAddHom A V).flip w |>.comp (c.ev d).toAddMonoidHom) (u · i) (v · i)

theorem col_mem (m : ∀ i, IsForm d (u · i)) (l : ∀ p, u p ∈ E p) : c.col d u w ∈ c.values V E := Submodule.subset_span ⟨d, u, w, m, l, rfl⟩

variable {c} in
@[elab_as_elim] theorem values_induction {R : (ι → V) → Prop} {x} (h : x ∈ c.values V E) (zero : R 0) (add : ∀ x y, R x → R y → R (x + y))
    (col : ∀ d (u : X → ι → k) w, (∀ i, IsForm d (u · i)) → (∀ p, u p ∈ E p) → R (c.col d u w)) : R x := by
  induction h using Submodule.closure_induction with
  | zero => exact zero
  | add x y _ _ a b => exact add x y a b
  | smul_mem a _ h =>
    obtain ⟨d, u, w, m, l, rfl⟩ := h
    convert col d u (a • w) m l using 1; exact funext fun _ => smul_comm a (c.ev d _) w

end

omit [Finite κ] in
theorem act_col (f : Matrix κ ι k) (u : X → ι → k) (w : V) : act f (c.col d u w) = c.col d (fun p => act f (u p)) w := funext fun a =>
  (act_natural f _ ((c.ev d).smulRight w) a).trans congr(c.ev d $(funext fun p => (act_natural f (fun i p => u p i) (LinearMap.proj p) a).symm) • w)

omit [Finite κ] in
theorem act_mem_values (f : Matrix κ ι k) (l : ∀ p, ∀ v ∈ E p, act f v ∈ F p) {x} (h : x ∈ c.values V E) : act f x ∈ c.values V F :=
  values_induction h (by simp) (fun _ _ a b => by simpa using add_mem a b) fun d u w m n =>
    c.act_col f u w ▸ c.col_mem w (.const_act m f) fun p => l p _ (n p)

omit [Module k V] [IsScalarTower k A V] in
theorem mem_of_charts {S : Submodule A V} {x} (h : ∀ t, ∀ᶠ N in atTop, c.ev (uniform X N) (fun p => chart t p ^ N) • x ∈ S) : x ∈ S := by
  obtain ⟨N, h⟩ := (eventually_all.2 h).exists
  simpa using c.one_mem_of_charts (I := S.comap (.toSpanSingleton A V x)) h

theorem values_lift {κ : Type} [Fintype κ] {F : X → Submodule k (κ → k)} (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k)
    (e : ∀ p, (E p).map (actₗ k f) = F p) : ∃ s : Matrix ι κ A, ∀ (V : Type) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (y : κ → V),
      (fun i => ∑ a, s i a • y a) ∈ c.values V E ∧ (y ∈ c.values V F → (act f fun i => ∑ a, s i a • y a) = y) := by
  classical
  have := Fintype.ofFinite (Idx X → Fin 2)
  obtain ⟨N, l⟩ := (eventually_all.2 (h.exists_lift h' f e)).exists
  choose B b into inv using l
  obtain ⟨r, one⟩ := Ideal.mem_span_range_iff_exists_fun.1 (c.one_mem_of_charts (N := N) fun a => Ideal.subset_span (Set.mem_range_self a))
  refine ⟨fun i a => ∑ t, r t * c.ev (uniform X N) (B t · i a), fun V _ _ _ _ y => ?_⟩
  rw [show (fun i => ∑ a, (∑ t, r t * c.ev (uniform X N) (B t · i a)) • y a) = ∑ t, r t • c.op (uniform X N) (B t) y by
    ext; simpa [op, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm]
  refine ⟨sum_mem fun t _ => Submodule.smul_mem _ _ ?_, fun o => values_induction o (by simp)
    (fun _ _ a b => by simp [Finset.sum_add_distrib, a, b]) fun d u w m l => ?_⟩
  · convert sum_mem (t := .univ) fun a _ => c.col_mem (E := E) (y a) (u := fun p i => B t p i a) (b t · a) fun p => by
      simpa [act_eq, Pi.single_apply] using into t p (Pi.single a 1)
    ext; simp [op, col]
  have s (a : A) : a • c.col d u w = c.col d u (a • w) := funext fun _ => smul_comm a (c.ev d _) w
  conv_rhs => rw [← one_smul A (c.col d u w), ← one, Finset.sum_smul]
  rw [act_sum]; congr! 1 with t
  rw [← map_smul, mul_comm, mul_smul, s, c.op_col _ (b t) m, act_col, c.smul_col _ (.chart_pow t N) m]
  simp only [inv _ _ _ (l _)]

theorem values_inter (f : Matrix κ ι k) {G} (h : Subbundle E) (h' : Subbundle F) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p)
    {x} (m : x ∈ c.values V E) (n : act f x ∈ c.values V F) : x ∈ c.values V G := by
  have := Fintype.ofFinite κ
  obtain ⟨g, s, hg⟩ := h.exists_difference f h' b e
  refine c.mem_of_charts fun t => ((h.subbundle_directSum h').exists_lift s g (fun _ => rfl) t).mono fun N ⟨B, b, into, inv⟩ => ?_
  have key {z} (m : z ∈ c.values V fun p => submoduleDirectSum (E p) (F p)) : c.ev (uniform X N) (fun p => chart t p ^ N) • z - c.op (uniform X N) B (act g z) ∈
      c.values V fun p => submoduleDirectSum (E p) (F p) ⊓ LinearMap.ker (actₗ k g) := by
    refine values_induction m (by simp) (fun _ _ a b => by simpa [add_sub_add_comm] using add_mem a b) fun d u w m l => ?_
    rw [act_col, c.op_col w b (.const_act m g), c.smul_col w (.chart_pow t N) m, ← col_sub]
    exact c.col_mem w (fun i => ((IsForm.chart_pow t N).mul (m i)).sub (.act (b i) (.const_act m g))) fun p =>
      Submodule.mem_inf.2 ⟨sub_mem (Submodule.smul_mem _ _ (l p)) (into p _), by simp [inv p (act g (u p)) ⟨_, l p, rfl⟩]⟩
  have z := add_mem (c.act_mem_values (F := fun p => submoduleDirectSum (E p) (F p)) (Mat.inl.toK k) (by simp +contextual [← Pi.zero_def]) m)
    (c.act_mem_values (Mat.inr.toK k) (by simp +contextual [← Pi.zero_def]) n)
  simpa [hg, Pi.smul_def, ← Pi.zero_def] using c.act_mem_values (F := G) (Mat.fst.toK k) (fun p v => by simp +contextual [e, hg, sub_eq_zero]; grind) (key z)

open Classical in
variable (V) in
def point : VPoint X V where
  base := ⊤
  pull E := if Subbundle E then (c.values V E).restrictScalars k else ⊥
  junk h := by simp [h]
  mem_top {ι} _ x := by
    have := Fintype.ofFinite ι
    simp only [Subbundle.const, ite_true, Submodule.restrictScalars_mem, Submodule.mem_top, implies_true, iff_true]
    convert sum_mem (t := .univ) fun i _ => c.col_mem (E := fun _ => ⊤) (u := fun _ => Pi.single i 1) (x i) (fun _ => .const _) (by simp)
    ext; simp [col, Pi.single_apply]
  bot := by
    simp only [Subbundle.const, ite_true, eq_bot_iff]
    intro ι _ x (h : x ∈ c.values V _)
    exact values_induction h (by simp) (by simp) fun d u w _ l => by ext; simp_all [col, ← Pi.zero_def]
  maps f E F h h' l x := by simpa [h, h'] using c.act_mem_values f l
  inter f E G F h h' b e x := by simpa [h, h', b] using c.values_inter f h h' b e
  onto {_ κ} _ _ f E F h h' e y m := by
    have := Fintype.ofFinite κ
    obtain ⟨s, r⟩ := c.values_lift h h' f e
    exact ⟨_, by simpa [h] using (r V y).1, (r V y).2 (by simpa [h'] using m)⟩

@[simp] theorem point_base : (c.point V).base = ⊤ := rfl
theorem mem_point (h : Subbundle E) {x} : x ∈ c.point V E ↔ x ∈ c.values V E := by simp [point, h]

theorem mem_span {u : X → ι → k} (m : ∀ i, IsForm d (u · i)) (n : ∀ p, u p ≠ 0) (x) : x ∈ c.point V (fun p => k ∙ u p) ↔ ∃ w, x = c.col d u w := by
  have := Fintype.ofFinite ι
  have b := Subbundle.span ⟨d, m⟩ n
  refine (c.mem_point b).trans ⟨fun h => ?_, fun ⟨w, e⟩ => e ▸ c.col_mem w m (by simp)⟩
  suffices x ∈ LinearMap.range (.pi fun i => c.ev d (u · i) • .id : V →ₗ[A] _) from this.imp fun _ => Eq.symm
  refine values_induction h (zero_mem _) (fun _ _ => add_mem) fun e v w f l => c.mem_of_charts fun t =>
    (b.exists_split (u := fun _ : Unit => u) (fun _ => m) (by simp) t).mono fun N ⟨d', B, s, g, r⟩ => ?_
  refine ⟨c.ev (d' + e) (fun p => act (B p) (v p) ()) • w, .trans (funext fun _ => smul_comm (c.ev d _) _ w) ((c.smul_col w (.act (g ()) f) m).trans ?_)⟩
  simp only [c.smul_col w (.chart_pow t N) f, ← r _ _ (l _), finsum_unique]; rw [← s, add_rotate d]

theorem mem_line {j v} : v ∈ c.point V (fun p => line (proj p j)) ↔ ∃ w, v = ![c.s j ^ 2 • w, (c.s j * c.t j) • w, c.t j ^ 2 • w, c.y j • w] := by
  simp [line, c.mem_span (.coord j) (by simp), col, ev_coord, funext_iff, Fin.forall_fin_succ]

theorem mem_pencil {j v} : v ∈ c.point V (fun p => pencil (proj p j)) ↔ ∃ w, v = ![c.s j • w, c.t j • w] := by
  simp [pencil, c.mem_span (.pen j) (by simp), col, st, funext_iff]

theorem smul_mem (a : A) {x} (h : x ∈ c.point V E) : a • x ∈ c.point V E := by
  by_cases b : Subbundle E <;> simp_all [point, Submodule.smul_mem]

theorem exists_lift {κ : Type} [Fintype κ] {F : X → Submodule k (κ → k)} (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k)
    (e : ∀ p, (E p).map (actₗ k f) = F p) : ∃ s : Matrix ι κ A, ∀ (V : Type) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (y : κ → V),
      (fun i => ∑ a, s i a • y a) ∈ c.point V E ∧ (y ∈ c.point V F → (act f fun i => ∑ a, s i a • y a) = y) := by
  simpa only [c.mem_point h, c.mem_point h'] using c.values_lift h h' f e

theorem exists_idempotent {ι : Type} [Fintype ι] {E : X → Submodule k (ι → k)} (h : Subbundle E) : ∃ e : Matrix ι ι A, e * e = e ∧
    ∀ (V : Type) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] x, x ∈ c.point V E ↔ ∀ i, ∑ l, e i l • x l = x i := by
  classical
  obtain ⟨e, s⟩ := c.exists_lift h h 1 fun p => by ext; simp
  simp only [act_one] at s
  exact ⟨e, funext₂ fun i l => congrFun ((s A (e · l)).2 (by simpa [Pi.single_apply] using (s A (Pi.single l 1)).1)) i,
    fun V _ _ _ _ x => ⟨fun m => congrFun ((s V x).2 m), fun r => by simpa only [r] using (s V x).1⟩⟩

theorem flat {B : Submodule k (μ → V)} (h : ∀ a : A, ∀ x ∈ B, a • x ∈ B) : (c.point V).Flat B := fun ι κ _ _ f E F b b' e y m => by
  have := Fintype.ofFinite κ
  obtain ⟨s, r⟩ := c.exists_lift b b' f e
  rw [mem_tensor] at m
  refine ⟨fun i => ∑ a, s i.1 a • y (a, i.2), mem_tensor.2 ⟨fun b => (r V fun a => y (a, b)).1, fun i => ?_⟩, fun a b => congrFun ((r V _).2 (m.1 b)) a⟩
  convert sum_mem (t := .univ) fun a _ => h (s i a) _ (m.2 a); simp

theorem commute {Q : VPoint Y V} (h : ∀ a : A, Q.MapsTo Q (Algebra.lsmul k k V a)) : (c.point V).Commute Q where
  left _ := c.flat fun a _ m => h a m
  right {μ} _ G g ι κ _ _ f E F b b' e y m := by
    classical
    have := Fintype.ofFinite μ
    obtain ⟨s, r⟩ := c.exists_lift g g 1 fun p => by ext; simp
    rw [mem_tensor] at m
    choose x n o using fun l => Q.onto f b b' e (m.1 l)
    have t l : (fun i => ∑ a, s l a • x a i) = ∑ a, fun i => Algebra.lsmul k k V (s l a) (x a i) := by ext; simp
    refine ⟨fun i => ∑ a, s i.2 a • x a i.1, mem_tensor.2 ⟨fun l => t l ▸ sum_mem fun a _ => h _ (n a), fun i => (r V (x · i)).1⟩, fun a l => ?_⟩
    simp only [t, act_sum, act_linear, o]
    simpa using congrFun ((r V _).2 (m.2 a)) l

theorem map_point {φ : X → Y} (m : Morphism φ) (c' : Coords (Idx Y) A) (l : Idx Y → Idx X) (e : ∀ p j, proj (φ p) j = proj p (l j))
    (h : ∀ j, c'.s j = c.s (l j) ∧ c'.t j = c.t (l j) ∧ c'.y j = c.y (l j)) : (c.point V).map φ = c'.point V :=
  VPoint.ext_line (by simp) fun j => by
    ext; rw [VPoint.map_apply _ _ (Subbundle.line.comp _ (.proj j))]; simp only [e, mem_line, h]

end Coords
end GaussianFoundations.Points
