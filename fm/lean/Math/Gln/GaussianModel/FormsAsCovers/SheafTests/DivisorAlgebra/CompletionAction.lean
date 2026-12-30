import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FibreCompletion
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.GradedModule

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset CategoryTheory
open Polynomial (C)
open scoped Polynomial

theorem ExactOn.pow {C M σ : Type} [CommRing C] [AddCommGroup M] [Module C M] [LinearOrder σ] {x : σ → C} {X : C} {N : ℕ → AddSubgroup M}
    (h : ExactOn x X fun j => (N j : Set M)) (reg : IsSMulRegular M X) (mem : ∀ j, ∀ v ∈ N j, X • v ∈ N j) (n : ℕ) : ExactOn x (X ^ n) fun j => (N j : Set M) := by
  have pow (n : ℕ) {j v} (m : v ∈ N j) : X ^ n • v ∈ N j := by induction n <;> simp [*, pow_succ', mul_smul]
  induction n with
  | zero => exact fun c _ m _ _ => ⟨0, c, fun _ => (N _).zero_mem, m, by simp⟩
  | succ n ih =>
    intro c e mc me z
    rw [pow_succ', mul_smul] at z
    obtain ⟨b, f, mb, mf, rfl⟩ := h c (X ^ n • e) mc (fun T => pow n (me T)) z
    obtain ⟨b', g, mb', mg, rfl⟩ := ih f e mf me (funext fun T => reg (by simpa using congrFun z T))
    exact ⟨b + X • b', g, fun T => (N _).add_mem (mb T) (mem _ _ (mb' T)), mg, by simp [pow_succ', mul_smul, add_assoc]⟩

namespace Filtration
variable {P A R M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring R] [AddCommGroup M] [Module R M] [Module A M] {z U V : P → ℝ}
  {n : ℕ} {s t : PowerSeries A} {p q : A[X]}

theorem sec_mono (F : Filtration Y d A) : Monotone F.sec := fun _ _ l _ m => by simpa using F.mul (F.one (sub_nonneg.2 l)) m

theorem Mod.mono (W : F.Mod R M) : Monotone W.N := fun _ _ l _ m => by simpa using W.smul (F.one (sub_nonneg.2 l)) m

variable (F) in
structure Vanishes (z : P → ℝ) : Prop where
  unit : IsUnit F.X.1
  nonneg : 0 ≤ z
  mem : F.X.1 ∈ F.sec (-z)

variable (F) in
def eval : A[X] →+* A := Polynomial.eval₂RingHom' (.id A) F.X.1 (Subring.mem_center_iff.1 F.X.2)

@[simp] theorem eval_C (a : A) : F.eval (C a) = a := Polynomial.eval₂_C ..
@[simp] theorem eval_X : F.eval .X = F.X := Polynomial.eval₂_X ..

variable (F) in
structure Truncates (n : ℕ) (U : P → ℝ) (s : PowerSeries A) (p : A[X]) : Prop where
  mem (j) : p.coeff j ∈ F.sec U
  eq : ∀ j < n, p.coeff j = s.coeff j

namespace Truncates

theorem add (h : F.Truncates n U s p) (k : F.Truncates n U t q) : F.Truncates n U (s + t) (p + q) :=
  ⟨fun j => by simpa using add_mem (h.1 j) (k.1 j), fun j l => by simp [h.2 j l, k.2 j l]⟩

theorem mul (h : F.Truncates n U s p) (k : F.Truncates n V t q) : F.Truncates n (U + V) (s * t) (p * q) :=
  ⟨fun j => p.coeff_mul q j ▸ sum_mem fun _ _ => F.mul (h.1 _) (k.1 _), fun j l => by
    rw [p.coeff_mul, s.coeff_mul]; exact sum_congr rfl fun i m => by rw [HasAntidiagonal.mem_antidiagonal] at m; rw [h.2 _ (by omega), k.2 _ (by omega)]⟩

theorem const {a : A} (h : a ∈ F.sec U) : F.Truncates n U (.C a) (C a) :=
  ⟨fun j => by rw [Polynomial.coeff_C]; split; exacts [h, zero_mem _], by simp [Polynomial.coeff_C, PowerSeries.coeff_C]⟩

theorem trunc (h : ∀ j, s.coeff j ∈ F.sec U) : F.Truncates n U s (s.trunc n) :=
  ⟨fun j => by rw [PowerSeries.coeff_trunc]; split; exacts [h j, zero_mem _], by simp +contextual [PowerSeries.coeff_trunc]⟩

end Truncates

namespace Vanishes
variable (h : F.Vanishes z)

abbrev hat : Filtration Y d (PowerSeries A) := F.complete h.unit.isRegular.left

include h in
theorem pow_mem (n : ℕ) : F.X.1 ^ n ∈ F.sec (-(n • z)) := by
  induction n with
  | zero => simpa using F.one le_rfl
  | succ n ih => rw [pow_succ, succ_nsmul, neg_add]; exact F.mul ih h.mem

include h in
theorem eval_mem (m : ∀ j, p.coeff j ∈ F.sec U) (e : ∀ j < n, p.coeff j = 0) (l : V ≤ n • z) : F.eval p ∈ F.sec (U - V) := by
  change p.eval₂ _ _ ∈ _
  rw [Polynomial.eval₂_eq_sum]
  refine sum_mem fun j k => F.sec_mono ?_ (F.mul (m j) (h.pow_mem j))
  grw [← sub_eq_add_neg, l, nsmul_le_nsmul_left h.nonneg (not_lt.1 (mt (e j) (Polynomial.mem_support_iff.1 k)))]

end Vanishes

structure Layer (z : P → ℝ) (H : Y.Convex) where
  g : Y.under H
  nonneg : 0 ≤ g.1
  le : ∃ n : ℕ, g.1 ≤ n • z

namespace Mod
variable (W : F.Mod R M) (h : F.Vanishes z) {H : Y.Convex} (D : Layer z H) {a b g g' : Y.under H} {v w : M}

abbrev Quot (a : Y.under H) : Type := W.N a ⧸ (W.N (a - D.g)).comap (W.N a).subtype

def Has (x : W.Quot D a) (v : M) : Prop := ∃ m : v ∈ W.N a, Submodule.Quotient.mk ⟨v, m⟩ = x

variable {W D} {x y : W.Quot D a}

theorem exists_has (x : W.Quot D a) : ∃ v, W.Has D x v := by obtain ⟨v⟩ := x; exact ⟨v, v.2, rfl⟩
theorem Has.add : W.Has D x v → W.Has D y w → W.Has D (x + y) (v + w) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨add_mem a b, rfl⟩
theorem Has.eq_iff : W.Has D x v → W.Has D y w → (x = y ↔ v - w ∈ W.N (a - D.g)) := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact Submodule.Quotient.eq _
theorem Has.eq (p : W.Has D x v) (q : W.Has D y w) (e : v = w) : x = y := (p.eq_iff q).2 (by simp [e])
theorem Has.eq_zero (p : W.Has D x v) : x = 0 ↔ v ∈ W.N (a - D.g) := by simpa using p.eq_iff (y := 0) ⟨zero_mem _, rfl⟩

variable [SMulCommClass A R M] (W D)

theorem exists_trunc {ζ} (k : ζ ∈ h.hat.deg H (b - a)) : ∃ f : W.Quot D a →ₗ[R] W.Quot D b, ∀ s ∈ h.hat.sec ↑(b - a), h.hat.of (b - a) s = ζ →
    ∀ {n : ℕ} {p x v}, D.g.1 ≤ n • z → F.Truncates n ↑(b - a) s p → W.Has D x v → W.Has D (f x) (F.eval p • v) := by
  obtain ⟨t, m, rfl⟩ := exists_of k
  obtain ⟨n, l⟩ := D.le
  have tr := Truncates.trunc (n := n) (F.mem_complete.1 m)
  have mem {p : A[X]} (m : ∀ j, p.coeff j ∈ F.sec ↑(b - a)) v (k : v ∈ W.N a) : F.eval p • v ∈ W.N b := by
    simpa using W.smul (h.eval_mem (n := 0) m nofun le_rfl) k
  refine ⟨Submodule.mapQ _ _ ((DistribSMul.toLinearMap R M (F.eval (t.trunc n))).restrict (mem tr.1)) fun v k =>
    show F.eval (t.trunc n) • v.1 ∈ W.N _ by simpa using W.smul (h.eval_mem (n := 0) tr.1 nofun le_rfl) k, ?_⟩
  rintro s ms e n' p _ v l' tr' ⟨mv, rfl⟩
  obtain ⟨u, mu, q⟩ := exists_X (sub_mem ms m) (add_eq_right.1 ((of_add (sub_mem ms m) m).symm.trans (by rw [sub_add_cancel, e])))
  have same j : (C F.X.1 - .X).coeff j = F.gap.1.coeff j := by
    simp [gap, const, Polynomial.coeff_C, Polynomial.coeff_X, PowerSeries.coeff_C, PowerSeries.coeff_X, eq_comm]
  have gap : F.Truncates n 0 F.gap (C F.X.1 - .X) := ⟨fun j => same j ▸ F.mem_complete.1 h.hat.mem j, fun j _ => same j⟩
  replace gap := zero_add (b - a).1 ▸ gap.mul (.trunc (F.mem_complete.1 mu))
  have := W.smul (h.eval_mem (p := p - t.trunc n - (C F.X.1 - .X) * u.trunc n) (n := min n n') (V := D.g)
    (fun j => by rw [Polynomial.coeff_sub, Polynomial.coeff_sub]; exact sub_mem (sub_mem (tr'.1 j) (tr.1 j)) (gap.1 j))
    (fun j l => by rw [Polynomial.coeff_sub, Polynomial.coeff_sub, tr.2 j (by omega), tr'.2 j (by omega), gap.2 j (by omega), ← map_sub, q]; exact sub_self _)
    (by rcases min_choice n n' with e | e <;> rwa [e])) mv
  refine ⟨mem tr'.1 v mv, (Submodule.Quotient.eq _).2 (show F.eval p • v - F.eval (t.trunc n) • v ∈ W.N _ from ?_)⟩
  rw [map_sub, map_mul, show F.eval (C F.X.1 - .X) = 0 by simp] at this
  simpa [sub_smul, sub_right_comm b.1 a.1] using this

abbrev layer : GrMod (h.hat.deg H) (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (W.Quot D a)) (fun _ _ _ k => ModuleCat.ofHom (W.exists_trunc h D k).choose)
    (fun a b _ _ p q => ModuleCat.hom_ext <| LinearMap.ext fun x => by
      obtain ⟨⟨s, m, rfl⟩, t, k, rfl⟩ := And.intro (exists_of p) (exists_of q)
      obtain ⟨⟨v, e⟩, n, l⟩ := And.intro (exists_has x) D.le
      have u := Truncates.trunc (n := n) (F.mem_complete.1 m)
      have w := Truncates.trunc (n := n) (F.mem_complete.1 k)
      exact ((W.exists_trunc h D (add_mem p q)).choose_spec _ (add_mem m k) (of_add m k) l (u.add w) e).eq
        (((W.exists_trunc h D p).choose_spec s m rfl l u e).add ((W.exists_trunc h D q).choose_spec t k rfl l w e)) (by rw [map_add, add_smul]))
    (fun a p => ModuleCat.hom_ext <| LinearMap.ext fun x => by
      obtain ⟨⟨v, e⟩, n, l⟩ := And.intro (exists_has x) D.le
      exact ((W.exists_trunc h D p).choose_spec (.C 1) (h.hat.one (by simp)) (by rw [sub_self, map_one, of_one]) l (.const (F.one (by simp))) e).eq e (by simp))
    fun a b c _ _ p q r => ModuleCat.hom_ext <| LinearMap.ext fun x => by
      obtain ⟨⟨s, m, rfl⟩, t, k, rfl⟩ := And.intro (exists_of p) (exists_of q)
      obtain ⟨⟨v, e⟩, n, l⟩ := And.intro (exists_has x) D.le
      have u := Truncates.trunc (n := n) (F.mem_complete.1 m)
      have w := Truncates.trunc (n := n) (F.mem_complete.1 k)
      exact ((W.exists_trunc h D r).choose_spec (t * s) (by simpa using h.hat.mul k m) (of_mul k m (by simp)) l (show F.Truncates n _ _ (t.trunc n * s.trunc n) by simpa using w.mul u) e).eq
        ((W.exists_trunc h D q).choose_spec t k rfl l w ((W.exists_trunc h D p).choose_spec s m rfl l u e)) (by rw [map_mul, mul_smul])

variable {W D}

theorem Has.act (k : W.Has D x v) (e : b - a = g) (m : s ∈ h.hat.sec g) (l : D.g.1 ≤ n • z) (t : F.Truncates n g s p) :
    W.Has D ((W.layer h D).act a b (h.hat.of g s) x) (F.eval p • v) := by
  subst e; rw [GrMod.mk'_act (of_mem ..)]; exact (W.exists_trunc h D (of_mem ..)).choose_spec s m rfl l t k

theorem Has.smul (k : W.Has D x v) (e : b - a = g) {s : A} (m : s ∈ F.sec g) : W.Has D ((W.layer h D).act a b (h.hat.of g (.C s)) x) (s • v) := by
  have := k.act h e (F.mem_complete.2 fun j => by rw [PowerSeries.coeff_C]; split; exacts [m, zero_mem _]) D.le.choose_spec (.const m)
  rwa [eval_C] at this

variable (W D) in
theorem good_layer (cv : g.1 ∈ Y.Convex) (cv' : g.1 - D.g ∈ Y.Convex) : ∀ n : ℕ, (h.hat.axes H).Good (W.layer h D) (g + n • (h.hat.axes H).h) := by
  obtain ⟨V, ⟨E⟩⟩ : ∃ V, Nonempty ((affine (h.hat.axes H)).Elements (fun n : ℤ => g + n • (h.hat.axes H).h) (W.layer h D) V) :=
    ⟨_, ⟨rayElements _ (W.layer h D) g (𝟭 _)⟩⟩
  obtain ⟨_, ⟨x, ch, mx, rfl⟩, -, e⟩ := (h.hat.exists_params (g' := Y.polar H) H.2).choose_spec.2.1
  obtain ⟨k, l⟩ := D.le
  refine (good_iff_koszul E).2 fun n _ c m zero => ?_
  let G (j : ℕ) := g + (n + j : ℤ) • (h.hat.axes H).h
  have ex U (u : g.1 - U ∈ Y.Convex) : ExactOn x (F.X ^ k) fun j => (W.N (G j - U) : Set M) := by
    refine .pow (N := fun j => (W.N (G j - U)).toAddSubgroup) (X := F.X) ?_ (by exact (h.unit.smul_bijective (β := M)).1) (fun _ _ m => W.mono (zero_add _).le (W.smul F.mem m)) k
    have e j : G j - U = g - U + n • H.1 + j • H.1 := by change g.1 + (n + j : ℤ) • H.1 - U = _; module
    simp only [e]; exact W.exact ch (add_mem u (nsmul_mem H.2 n))
  let Γ (j : ℕ) := ((W.N (G j)).subtype.toAddMonoidHom.prod ((E.of (n + j : ℤ)).comp ((W.N (G j - D.g)).comap (W.N (G j)).subtype).mkQ.toAddMonoidHom)).range
  have null {j a b} : (a, b) ∈ Γ j → (b = 0 ↔ a ∈ W.N (G j - D.g)) := by rintro ⟨v, ⟨⟩⟩; exact E.of_eq_zero.trans (Submodule.Quotient.mk_eq_zero _)
  have step i {j a b} : (a, b) ∈ Γ j → (x i • a, (coords 0 d).val i • b) ∈ Γ (j + 1) := by
    rintro ⟨v, ⟨⟩⟩
    have k : (coords 0 d).val i ∈ (Sp 0 d).deg (n + (j + 1 : ℕ) - (n + j) : ℤ) := (show (1 : ℤ) = n + (j + 1 : ℕ) - (n + j) by omega) ▸ (coords 0 d).mem i
    obtain ⟨m, w⟩ := Has.smul (W := W) (D := D) h ⟨v.2, rfl⟩ (show G (j + 1) - G j = Y.polar H by simp only [G]; change _ = (h.hat.axes H).h; module) (mx i)
    refine ⟨⟨_, m⟩, Prod.ext rfl (.trans (congrArg (E.of _) ?_) (E.of_act k (Submodule.Quotient.mk v)))⟩
    rw [affine_coords, show (h.hat.axes H).x i = _ from e i]; exact w
  have dd {a : _ → M} {c : _ → V} (m : ∀ T, (a T, c T) ∈ Γ #T) T : (Koszul.d x a T, Koszul.d (coords 0 d).val c T) ∈ Γ #T := by
    rw [Koszul.d_apply, Koszul.d_apply, prod_mk_sum]
    exact sum_mem fun i l => (Γ _).zsmul_mem (x := (_, _)) (card_erase_add_one l ▸ step i (m _)) _
  have (T : Finset (Fin (d + 1))) : ∃ a ∈ W.N (G #T), (a, c T) ∈ Γ #T := by
    obtain ⟨⟨v⟩, e⟩ := (E.mem_deg (g := (n + #T : ℤ)) (m := c T)).1 (V.mem_of_eq (m.mem T) (show (n + ∑ _ ∈ T, 1 : ℤ) = _ by simp))
    exact ⟨_, v.2, v, Prod.ext rfl e⟩
  choose a ma rel using this
  have le j := W.mono (sub_le_self (G j).1 D.nonneg)
  obtain ⟨a', f, ma', mf, w⟩ := ex _ cv' (Koszul.d x a) 0 (fun T => (null (dd rel T)).1 (congrFun zero T)) (fun _ => Submodule.zero_mem _) (by simp)
  have top := ex 0 (by simpa)
  simp only [sub_zero] at top
  obtain ⟨b, f, mb, mf, w⟩ := top (a - a') f (fun T => Submodule.sub_mem _ (ma T) (le _ (ma' T))) (fun T => le _ (mf T)) (by rw [map_sub, ← w, add_sub_cancel_left])
  have rel' T : (b T, E.of (n + #T : ℤ) (Submodule.Quotient.mk ⟨b T, mb T⟩)) ∈ Γ #T := ⟨⟨_, mb T⟩, rfl⟩
  refine ⟨_, funext fun T => (sub_eq_zero.1 ((null (a := _ - _) (b := _ - _) (sub_mem (rel T) (dd rel' T))).2 ?_)).symm⟩
  rw [show a T - Koszul.d x b T = a' T + F.X ^ k • f T by rw [← eq_sub_iff_add_eq.1 w]; simp only [Pi.add_apply, Pi.smul_apply]; abel]
  exact add_mem (ma' T) (W.mono (by grw [neg_add_eq_sub, l]) (W.smul (h.pow_mem k) (mf T)))

end Mod
end Filtration
end FormsAsCovers.Tests
