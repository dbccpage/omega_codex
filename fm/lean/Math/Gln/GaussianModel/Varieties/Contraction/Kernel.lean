import Gln.GaussianModel.Varieties.Contraction.TorsionTests
import Gln.GaussianModel.Varieties.Contraction.Segre

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function TensorProduct Local Local.Value
open Jets (rlen Idx)
open Submodule (apply_mem_map₂)

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks}

theorem tmul_mem {B T : Type} [Ring B] [Algebra A B] [Ring T] [Algebra A T] {H : Submodule A B} {K : Submodule A T} {b t} (h : b ∈ H) (k : t ∈ K) : b ⊗ₜ t ∈ tens₂ H K :=
  apply_mem_map₂ _ h k

theorem one_mem_one {B : Type} [Ring B] [Algebra A B] : (1 : B) ∈ (1 : Submodule A B) := Submodule.one_le.1 le_rfl

section
variable {B T P : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
  [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)] {𝔣 : G.Frame} [G.Has 𝔣] {𝓑 : Bounds A B} {𝒯 : Bounds A T} (M : G.Mod Λ 𝓑) {b c : ∀ i, B i} {t : ∀ i, T i}

def Bounds.Has (𝓑 : Bounds A B) (b : ∀ i, B i) : Prop := ∃ H, 𝓑.Adm H ∧ ∀ i, b i ∈ H i

theorem Bounds.has_one : 𝓑.Has 1 := ⟨_, 𝓑.one, fun _ => one_mem_one⟩
theorem Bounds.Has.mul : 𝓑.Has b → 𝓑.Has c → 𝓑.Has (b * c) | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, 𝓑.mul a b, fun i => Submodule.mul_mem_mul (h i) (k i)⟩
theorem Bounds.Has.tmul : 𝓑.Has b → 𝒯.Has t → (𝓑.tens 𝒯).Has fun i => b i ⊗ₜ t i | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, adm_tens a b, fun i => tmul_mem (h i) (k i)⟩
theorem Bounds.Has.smul : 𝓑.Has b → 𝓑.Has c → M.smul (b * c) = M.smul b * M.smul c | ⟨_, a, h⟩, ⟨_, b, k⟩ => M.smul_mul a b h k
theorem Bounds.Has.linear : 𝓑.Has b → M.Linear M.toValue (M.smul b) | ⟨_, a, h⟩ => M.smul_op a h

theorem Bounds.Has.pow (h : 𝓑.Has b) : ∀ n : ℕ, 𝓑.Has (b ^ n) ∧ M.smul (b ^ n) = M.smul b ^ n
  | 0 => by simp [has_one]
  | n + 1 => have k := h.pow n; by simp only [pow_succ, k.1.mul h, k.1.smul M h, k.2, and_self]

variable {M} in
theorem Local.Mod.Hom.smul {M' f} (h : M.Hom M' f) : 𝓑.Has b → ∀ q, f (M.smul b q) = M'.smul b (f q) | ⟨_, a, k⟩ => h.act a (.diagonal k)

theorem Local.Mod.eval_smul (h : 𝓑.Has b) (k : 𝒯.Has t) (l s) :
    M.eval l ((M.tens P 𝔣 𝒯).smul (fun i => b i ⊗ₜ t i) s) = M.smul b (M.eval (fun i u => l i u ∘ₗ Algebra.lsmul A A (P i) (t i)) s) := by
  obtain ⟨⟨H, a, h⟩, K, a', k⟩ := And.intro h (h.tmul k)
  induction s using Tens.induction with
  | pure v q =>
    refine (M.eval_act a' (.diagonal k) ..).trans ?_
    rw [(M.act_expand (J := Unit) (r := fun _ => pair (fun i u => l i u ∘ₗ Algebra.lsmul A A (P i) (t i)) v.1) a fun _ => .diagonal h).1, ← smul_eq]
    · simp
    · simp [Contract.coefs, pair, Matrix.diagonal_apply]
  | _ => simp only [map_add, map_zero, *]

theorem Local.Value.eval_smul (Q : G.Value Λ) (k : 𝒯.Has t) (l s) :
    Q.eval l (((Q.toMod.tens P 𝔣 𝒯).comap (Bounds.right ..)).smul t s) = Q.eval (fun i u => l i u ∘ₗ Algebra.lsmul A A (P i) (t i)) s := by
  refine .trans ?_ ((Q.toMod.eval_smul Bounds.has_one k l s).trans (by rw [Mod.smul_one]; rfl))
  simp only [Mod.smul, Mod.map_ker]; rfl

end

structure Chain (X : Variety A) [e : Embedded X S] (u : S.ι → ℕ) (tw : ℕ → ℤ) (c : ℕ) where
  V : ℕ → Idx
  d (p) : Matrix (V (p + 1)) (V p) (X.A ⊗[A] X.A)
  splits (p) : ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim u u)).scale.Splits c (tw (p + 2)) (tw (p + 1)) (tw p) (d (p + 1)) (d p)

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S]

abbrev whole (n : ℤ) (i : G.I) := X.deg (n • e.unit (L.u i))

def integral : Bounds A fun _ : G.I => X.A where
  Adm H := ∃ n, H ≤ L.whole X n
  one := ⟨0, fun _ => Submodule.one_le.2 (by simpa [whole] using X.one_mem)⟩
  mul := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, fun i => Submodule.mul_le.2 fun _ h _ k => X.mul_mem (a i h) (b i k) (add_smul ..).symm⟩
  mono := fun ⟨n, a⟩ h => ⟨n, h.trans a⟩

structure Sheaf [BigLength Λ] (z : G.O) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) : Prop where
  fine (a) : M.Fine z (N a)
  maps (a n) : M.Maps (L.whole X n) (N a) (N (a + n))

variable {L X} in
theorem Sheaf.axes [BigLength Λ] {z} {M : G.Mod Λ _} {N} (h : L.Sheaf X z M N) : Axes N (L.axes X M) fun _ => 1 := axes_of_maps ⟨1, le_rfl⟩ (h.maps · 1)

structure Kernel (tw : ℕ → ℤ) (c : ℕ) (C : ℕ → ℝ) where
  chain (i) : Chain X (L.u i) tw c
  frame : G.Frame
  [has : G.Has frame]
  pos (i) : 0 < Fintype.card (frame.w i)
  card_le (p i) : Fintype.card ((chain i).V p) ≤ C p * Fintype.card (frame.w i)

theorem has_axis (j) : (L.integral X).Has fun i => (e.axes (L.u i)).val j := ⟨_, ⟨1, le_rfl⟩, L.axis_mem X j⟩
theorem has_axis' (j) : (e.bounds L.u).Has fun i => (e.axes (L.u i)).val j := ⟨_, L.adm_whole X 1, L.axis_mem X j⟩

namespace Kernel
attribute [instance] has
variable {L X} {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) {p q r : ℕ} {i : G.I}

abbrev V (i p) := (K.chain i).V p
abbrev P (i) := ∀ p, K.V i p → A

instance : Ring (X.A ⊗[A] End A (K.P i)) := Algebra.TensorProduct.instRing
instance : Ring ((X.A ⊗[A] End A (K.P i)) ⊗[A] X.A) := Algebra.TensorProduct.instRing

def block (p : ℕ) (i) : Submodule A (K.P i) := (LinearMap.single A _ p).range
def into (p : ℕ) (i) : Submodule A (End A (K.P i)) := ⨅ x, (K.block p i).comap (LinearMap.applyₗ x)

theorem mem_into {t} : t ∈ K.into p i ↔ ∀ x, t x ∈ K.block p i := by simp [into]

def bounds : Bounds A fun i => End A (K.P i) where
  Adm H := H ≤ 1 ∨ ∃ p, H ≤ K.into p
  one := .inl le_rfl
  mul := by
    rintro H H' (h | ⟨p, h⟩) k
    · exact k.imp (mul_le_one' h) (.imp fun _ => mul_le_of_le_one_of_le h)
    · exact .inr ⟨p, fun i => Submodule.mul_le.2 fun _ m _ _ => K.mem_into.2 fun _ => K.mem_into.1 (h i m) _⟩
  mono k h := k.imp h.trans (.imp fun _ => h.trans)

theorem block_le {x} (h : x ∈ K.block p i) : ∑ a, x p a • (Pi.single p (Pi.single a 1) : K.P i) = x := by
  obtain ⟨x, rfl⟩ := h; ext q b
  by_cases e : q = p
  · subst e; simp [Pi.single_apply]
  · simp [e]

def based (p) : Based K.frame K.bounds (fun i => (K.block p i : Set (K.P i))) (K.V · p) where
  vec _ a := Pi.single p (Pi.single a 1)
  cov i a := .proj (φ := fun _ => A) a ∘ₗ .proj (φ := (K.V i · → A)) p
  mem _ _ := ⟨_, rfl⟩
  dual := by simp [Pi.single_apply]
  sum _ _ := K.block_le
  small H a := by
    obtain ⟨q, h⟩ : ∃ q, ∀ i, ∀ t ∈ H i, ∀ x ∈ K.block p i, t x ∈ K.block q i := by
      obtain h | ⟨q, h⟩ := a
      · exact ⟨p, fun i t m x n => by obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (h i m); exact Submodule.smul_mem _ r n⟩
      · exact ⟨q, fun i t m x _ => K.mem_into.1 (h i m) x⟩
    refine small_of_card (fun _ a => Pi.single q (Pi.single a 1)) (K.card_le q) ?_
    rintro i _ ⟨t, m, a, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun A).2 ⟨_, K.block_le (h i t m _ ⟨_, rfl⟩)⟩

def unit (a : K.V i p) (b : K.V i q) : End A (K.P i) := ((K.based p).cov i a).smulRight ((K.based q).vec i b)

def mid (t : End A (K.P i)) : X.A ⊗[A] X.A →ₗ[A] (X.A ⊗[A] End A (K.P i)) ⊗[A] X.A := ((TensorProduct.mk ..).flip t).rTensor _

@[simp] theorem mid_tmul (t : End A (K.P i)) (x y) : K.mid t (x ⊗ₜ y) = (x ⊗ₜ t) ⊗ₜ y := rfl

def elt (f : ∀ i, Matrix (K.V i p) (K.V i q) (X.A ⊗[A] X.A)) (i) := ∑ a, ∑ b, K.mid (K.unit a b) (f i a b)

theorem elt_mul_elt (f : ∀ i, Matrix (K.V i p) (K.V i q) _) (g : ∀ i, Matrix (K.V i q) (K.V i r) _) : K.elt g * K.elt f = K.elt fun i => f i * g i := by
  ext i
  have k (a : K.V i p) (b b' : K.V i q) (d : K.V i r) x y : K.mid (K.unit b' d) y * K.mid (K.unit a b) x = if b' = b then K.mid (K.unit a d) (x * y) else 0 := by
    have : K.unit b' d * K.unit a b = if b' = b then K.unit a d else 0 := LinearMap.ext fun x => by by_cases e : b' = b <;> simp [unit, (K.based q).dual, e]
    induction x with
    | add _ _ a b => rw [map_add, mul_add, a, b]; split <;> simp [add_mul]
    | tmul => induction y with
      | add _ _ a b => rw [map_add, add_mul, a, b]; split <;> simp [mul_add]
      | tmul => simp only [mid_tmul, Algebra.TensorProduct.tmul_mul_tmul, this]; split <;> simp [mul_comm]
  rw [Pi.mul_apply, elt, elt, elt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simpa [Finset.sum_mul, k, Matrix.mul_apply] using Finset.sum_comm

abbrev entries (n p i) := tens₂ (tens₂ (L.whole X n i) (K.into p i)) (L.whole X n i)
abbrev all := ((L.integral X).tens K.bounds).tens (e.bounds L.u)

theorem adm (n p) : K.all.Adm (K.entries n p) := Bounds.adm_tens (Bounds.adm_tens ⟨n, le_rfl⟩ (.inr ⟨p, le_rfl⟩)) (L.adm_whole X n)

theorem element_mem {f : ∀ i, Matrix (K.V i p) (K.V i q) _} {a b} (h : ∀ i, ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim (L.u i) (L.u i))).scale.Maps a b (f i)) (i) :
    K.elt f i ∈ K.entries (b - a) q i := sum_mem fun a _ => sum_mem fun b _ => (Submodule.map₂_le (r := (K.entries _ q i).comap (K.mid _))).2
  (fun _ m _ n => tmul_mem (tmul_mem m (K.mem_into.2 fun _ => Submodule.smul_mem _ _ ((K.based q).mem i b))) n) (h i a b)

def Whole (b : ∀ i, (X.A ⊗[A] End A (K.P i)) ⊗[A] X.A) : Prop := ∃ H n, ((L.integral X).tens K.bounds).Adm H ∧ ∀ i, b i ∈ tens₂ (H i) (L.whole X n i)

variable {K} in
theorem Whole.has {b} : K.Whole b → K.all.Has b | ⟨_, n, a, m⟩ => ⟨_, Bounds.adm_tens a (L.adm_whole X n), m⟩

theorem whole_of {b n} (h : ∀ i, b i ∈ K.entries n p i) : K.Whole b := ⟨_, n, Bounds.adm_tens ⟨n, le_rfl⟩ (.inr ⟨p, le_rfl⟩), h⟩

def diff (p) := K.elt fun i => (K.chain i).d p

theorem diff_mem (p i) : K.diff p i ∈ K.entries (tw p - tw (p + 1)) p i := K.element_mem (fun i => ((K.chain i).splits p).right) i
theorem has_diff (p) : K.all.Has (K.diff p) := ⟨_, K.adm .., K.diff_mem p⟩

variable (M : G.Mod Λ (L.integral X)) (E : G.I → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)] [∀ i, Module X.A (E i)] [∀ i, IsScalarTower A X.A (E i)]
  (𝔤 : G.Frame) [G.Has 𝔤]

abbrev half := M.tens K.P K.frame K.bounds
abbrev full := (K.half M).tens E 𝔤 (e.bounds L.u)
abbrev piece (N : Submodule Λ M) (p : ℕ) : Submodule Λ (K.half M) := M.sub _ _ _ N ⊓ M.part _ _ fun i => K.block p i

def left (j : Fin (S.width + 1)) : End Λ (K.full M E 𝔤) := (K.full M E 𝔤).smul fun i => ((e.axes (L.u i)).val j ⊗ₜ 1) ⊗ₜ 1
def right (j : Fin (S.width + 1)) : End Λ (K.full M E 𝔤) := (K.full M E 𝔤).smul fun i => 1 ⊗ₜ (e.axes (L.u i)).val j

variable {E} (N : ℤ → Submodule Λ M) (D : ℤ → ∀ i, Set (E i))

abbrev term (p : ℕ) (a b : ℤ) : Submodule Λ (K.full M E 𝔤) := (K.half M).sub _ _ _ (K.piece M (N (a + tw p)) p) ⊓ (K.half M).part _ _ (D (b + tw p))

variable [BigLength Λ] {z : G.O} {M N D}

theorem fine_piece [Central z] {N} (h : M.Fine z N) (p) : (K.half M).Fine z (K.piece M N p) :=
  have ⟨_, _, _, k⟩ := (K.based p).exists_ratio K.pos (K.card_le p)
  ⟨h.whole.sub.inf whole_part, fun s m => Tens.ext fun l => by simpa [Central.shift] using h.kill _ (mem_sub.1 m.1 l), (k h).1⟩

omit [BigLength Λ]
variable (h : ∀ a n, M.Maps (L.whole X n) (N a) (N (a + n))) (k : ∀ a n i, ∀ f ∈ L.whole X n i, ∀ m ∈ D a i, f • m ∈ D (a + n) i)
include h k

theorem smul_mem {H m n a b a' b' x s} (adm : K.bounds.Adm H) (hH : ∀ i, ∀ t ∈ H i, ∀ v ∈ K.block p i, t v ∈ K.block q i)
    (hx : ∀ i, x i ∈ tens₂ (tens₂ (L.whole X m i) (H i)) (L.whole X n i)) (mem : s ∈ K.term M 𝔤 N D p a b) (e : a + tw p + m = a' + tw q ∧ b + tw p + n = b' + tw q) :
    (K.full M E 𝔤).smul x s ∈ K.term M 𝔤 N D q a' b' := by
  have A : (L.integral X).Adm _ := ⟨m, le_rfl⟩
  rw [term, ← e.1, ← e.2]
  exact ⟨(Mod.Maps.sub (M := K.half M) (N' := K.piece M _ q) (Bounds.adm_tens A adm) (L.adm_whole X n) fun _ _ _ e s (n : s ∈ K.piece M _ p) =>
    ⟨(h _ m).sub A adm e s n.1, M.maps_part A adm hH e s n.2⟩).smul hx mem.1, ((K.half M).maps_part (Bounds.adm_tens A adm) (L.adm_whole X n) (k _ n)).smul hx mem.2⟩

set_option maxHeartbeats 600000 in
theorem split (p) : Split (.closure ((K.full M E 𝔤).smul '' {b | K.Whole b})) (fun q g => K.term M 𝔤 N D (p + q) g.1 g.2.1) (K.left M E 𝔤) (K.right M E 𝔤) c
    ((K.full M E 𝔤).smul (K.diff (p + 1))) ((K.full M E 𝔤).smul (K.diff p)) := by
  have wx j : K.Whole fun i => ((e.axes (L.u i)).val j ⊗ₜ 1) ⊗ₜ 1 := have ⟨H, a, m⟩ := (L.has_axis X j).tmul (K.bounds.has_one)
    ⟨H, 0, a, fun i => tmul_mem (m i) (by simpa [whole] using X.one_mem)⟩
  have wy j : K.Whole fun i => 1 ⊗ₜ (e.axes (L.u i)).val j := ⟨_, 1, Bounds.one _, fun i => tmul_mem one_mem_one (L.axis_mem X j i)⟩
  have hx j := (wx j).has
  have hy j := (wy j).has
  have mem {b} (h : K.Whole b) := Subring.subset_closure (Set.mem_image_of_mem (K.full M E 𝔤).smul (a := {b | K.Whole b}) h)
  have cen {b} (h : K.all.Has b) (c : ∀ i x t y, Commute ((x ⊗ₜ t) ⊗ₜ y) (b i)) :=
    (Subring.closure_le (s := (K.full M E 𝔤).smul '' {b | K.Whole b}) (t := .centralizer {(K.full M E 𝔤).smul b})).2 <| by
      rintro _ ⟨a, k, rfl⟩ _ rfl
      replace k := Whole.has k
      rw [← h.smul _ k, ← Bounds.Has.smul _ k h]; congr 1; ext1 i
      refine (show Commute (a i) (b i) from ?_).symm
      induction a i with
      | add _ _ a b => exact a.add_left b
      | tmul x y => induction x; apply c; rw [add_tmul]; exact .add_left ‹_› ‹_›
  have cx u m j : Commute u (K.left M E 𝔤 j) := (cen (hx j) (by simp [commute_iff_eq, mul_comm]) m _ rfl).symm
  have cy u m j : Commute u (K.right M E 𝔤 j) := (cen (hy j) (by simp [commute_iff_eq, mul_comm]) m _ rfl).symm
  have one i : 1 ∈ L.whole X 0 i := by simpa [whole] using X.one_mem
  have sc q i (t : End A (K.P i)) (m : t ∈ (1 : Submodule A _)) v (n : v ∈ K.block q i) : t v ∈ K.block q i := by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 m; exact Submodule.smul_mem _ r n
  have sh {p q n x} {d : Deg} (hx : ∀ i, x i ∈ K.entries n q i) (e : tw p + n = d.1 + tw q ∧ d.2.1 = d.1) :
      Shifts (fun g : Deg => K.term M 𝔤 N D p g.1 g.2.1) (fun g => K.term M 𝔤 N D q g.1 g.2.1) d ((K.full M E 𝔤).smul x) :=
    fun _ _ _ m r => K.smul_mem 𝔤 h k (.inr ⟨q, le_rfl⟩) (fun _ _ m _ _ => K.mem_into.1 m _) hx m (by simp [← r]; omega)
  refine ⟨fun q => ⟨fun j _ _ _ m r => K.smul_mem 𝔤 h k K.bounds.one (sc _) (fun i => tmul_mem (tmul_mem (L.axis_mem X j i) one_mem_one) (one i)) m (by simp [← r]; omega),
      fun i => cx _ (mem (wx i))⟩,
    fun q => ⟨fun j _ _ _ m r => K.smul_mem 𝔤 h k K.bounds.one (sc _) (fun i => tmul_mem (tmul_mem (one i) one_mem_one) (L.axis_mem X j i)) m (by simp [← r]; omega),
      fun i => cy _ (mem (wy i))⟩, cx, cy, (mem <| wx ·), (mem <| wy ·), mem (K.whole_of (K.diff_mem _)), mem (K.whole_of (K.diff_mem _)),
    sh (K.diff_mem _) (by simp), sh (K.diff_mem _) (by simp), ?_, fun i j => ?_⟩
  · rw [← (K.has_diff _).smul _ (K.has_diff _), diff, diff, elt_mul_elt, funext fun i => ((K.chain i).splits p).zero, ← Mod.smul_zero]
    congr; ext i; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => map_zero _
  obtain ⟨t, ht⟩ := (S.prod S).axis_surjective (Sum.rec (S.axis i) (S.axis j))
  choose u v mu mv eq using fun i => ((K.chain i).splits p).out t
  have hu : K.all.Has _ := ⟨_, K.adm .., K.element_mem mu⟩
  have hv : K.all.Has _ := ⟨_, K.adm .., K.element_mem mv⟩
  refine ⟨_, mem (K.whole_of (K.element_mem mu)), _, mem (K.whole_of (K.element_mem mv)), sh (K.element_mem mu) (by simp [add_comm]), sh (K.element_mem mv) (by simp [add_comm]), fun a s m => sub_eq_zero.2 ?_⟩
  have id : K.bounds.Has fun i => ∑ a : K.V i (p + 1), K.unit a a :=
    ⟨_, .inr ⟨_, le_rfl⟩, fun i => sum_mem fun a _ => K.mem_into.2 fun _ => Submodule.smul_mem _ _ ((K.based _).mem i a)⟩
  have pw := ((hx i).mul (hy j)).pow (K.full M E 𝔤) c
  have fix : (K.full M E 𝔤).smul (fun i => (1 ⊗ₜ ∑ a : K.V i (p + 1), K.unit a a) ⊗ₜ 1) s = s := Tens.ext fun l =>
    ((K.half M).eval_smul (Bounds.has_one.tmul id) Bounds.has_one l s).trans <| Tens.ext fun l' => (M.eval_smul Bounds.has_one id ..).trans <| by
      simp only [Mod.smul_one, Pi.one_apply, map_one]
      exact sub_eq_zero.1 (((evalHom ((K.half M).eval l s)).map_sub ..).symm.trans (mem_part.1 (mem_sub.1 m.1 l).2 _ fun i u x n => by simp [unit, (K.based _).sum i x n, -map_sum]))
  rw [← hu.smul _ (K.has_diff _), ← (K.has_diff _).smul _ hv, diff, diff, elt_mul_elt, elt_mul_elt, ← Mod.smul_add _ (K.adm ..)
    (K.element_mem fun i => ((K.chain i).splits p).right.mul (mu i)) (K.element_mem fun i => (mv i).mul ((K.chain i).splits p).left.cast)]
  refine .trans ?_ (congrArg _ fix)
  rw [← End.mul_apply, show K.left M E 𝔤 i * K.right M E 𝔤 j = _ from ((hx i).smul _ (hy j)).symm, ← pw.2]
  refine LinearMap.congr_fun (.trans (congrArg _ (funext fun n => ?_)) (pw.1.smul _ ((Bounds.has_one.tmul id).tmul Bounds.has_one))) s
  have ax : ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim (L.u n) (L.u n))).val t = (e.axes (L.u n)).val i ⊗ₜ[A] (e.axes (L.u n)).val j := by
    rw [← mul_one (Variety.System.val _ i), ← one_mul (Variety.System.val _ j), ← Algebra.TensorProduct.tmul_mul_tmul]
    refine .trans ?_ (congrArg₂ (· * ·) (e.prodReduce_inl e _) (e.prodReduce_inr e _))
    rw [← map_mul]; exact congrArg (e.prodReduce e) (by simp [Blocks.axes, ht, Blocks.inl, Blocks.inr])
  simp only [Pi.add_apply, elt, ← Finset.sum_add_distrib, ← map_add, ← Matrix.add_apply]
  refine (congrArg (fun f : Matrix _ _ _ => ∑ a, ∑ b, K.mid (K.unit a b) (f a b)) (eq n)).trans ?_
  simp [Jets.Scale.pow, Matrix.diagonal_apply, apply_ite (K.mid _), ax, tmul_sum, sum_tmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => congrArg (K.mid _) (Algebra.TensorProduct.tmul_pow ..)

end Kernel
end Layout
end GaussianVarieties.Contract
