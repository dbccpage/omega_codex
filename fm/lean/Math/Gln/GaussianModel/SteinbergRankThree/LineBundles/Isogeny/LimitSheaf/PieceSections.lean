import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureModule
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.TensorFunctions
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Function Matrix TwistMixture Submodule
open Fintype (card)
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {P Q : Submodule ℚ ℂ} {N : Numbers ι} {S : Stage R H τ N Q} {i : Fin N.n}
  {x x' : Bool → ι → ℂ} {f : Bool} {s : ι → ℤ} {d : ℤ} {c : ℂ} {y : α → ℂ} {z : β → ℂ} {σ : ℂ → N.Idx → H}

variable (S P i) in
structure Cutter where
  room : Room τ P Q
  π : (Bool → ι → ℂ) → Module.End R (N.Idx → H)
  π_eq {x x' : _} : Same τ x x' → π x' = π x
  ker_π {x : _} : Over P x → LinearMap.ker (π x) = (S.U i.castSucc).fibre x
  π_zero {x : _} : ¬Over P x → π x = 0

namespace Cutter

theorem nonempty (room : Room τ P Q) : Nonempty (Cutter P S i) := by
  classical
  refine ⟨room, fun x => if Over P x then Classical.epsilon fun π => LinearMap.ker π = (S.U i.castSucc).fibre x else 0, fun h => ?_, fun h => ?_, fun h => by simp [h]⟩
  · simp only [over_same room.period h, (S.U _).fibre_eq h]
  · simpa [h] using Classical.epsilon_spec (S.exists_ker i.castSucc fun f j => room.le (h f j))

theorem finDim (h : Over Q x) (j f s d c) : FinDim ((S.U j).Γ f x s d c) := by
  have : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩
  refine .of_le (B := (pi .univ fun a => tensor R H (Sec (τ f) (deg (S.L a) f s + d) (par (S.L a) f x s + c))).map
    (.pi fun y => .pi fun a => ((S.L a).θ (x + along f s y))⁻¹ • LinearMap.proj (φ := fun _ => H) y ∘ₗ LinearMap.proj (R := R) (φ := fun _ => ℂ → H) a)) ((S.mono f s d c h j.le_last).trans ?_)
  simp only [S.last f s d c h, span_le]
  rintro _ ⟨g, v, m, rfl⟩
  exact ⟨fun a y => g a y • v, fun a _ => smul_mem_tensor (m a) v, by ext; simp [smul_smul, div_eq_inv_mul]⟩

variable (P Q) in
def Pole (x : Bool → ι → ℂ) : Prop := Over Q x ∧ ¬Over P x

variable (S i x f s d c y) in
abbrev lifts : Submodule R (ℂ → N.Idx → H) :=
  (S.U i.succ).Γ f x s d c ⊓ ⨅ j, ((S.U i.castSucc).fibre (x + along f s (y j))).comap (.proj (y j))

theorem mem_lifts : σ ∈ lifts S i x f s d c y ↔ σ ∈ (S.U i.succ).Γ f x s d c ∧ ∀ j, σ (y j) ∈ (S.U i.castSucc).fibre (x + along f s (y j)) := by simp

theorem le_lifts (h : Over Q x) : (S.U i.castSucc).Γ f x s d c ≤ lifts S i x f s d c y := fun _ m =>
  mem_lifts.2 ⟨S.mono f s d c h i.castSucc_le_succ m, fun _ => (S.U _).mem_fibre _ m⟩

variable (C : Cutter P S i)

def down (x : Bool → ι → ℂ) (f : Bool) (s : ι → ℤ) (g : ℂ → ℂ) : (ℂ → N.Idx → H) →ₗ[R] ℂ → N.Idx → H :=
  .pi fun z => (g z)⁻¹ • C.π (x + along f s z) ∘ₗ .proj z

@[simp] theorem down_apply (g : ℂ → ℂ) : C.down x f s g σ = fun z => (g z)⁻¹ • C.π (x + along f s z) (σ z) := rfl

variable (x f s d c) in
inductive Gen : (ℂ → N.Idx → H) → Prop
  | mk {α : Type} [Fintype α] {y : α → ℂ} {c' g σ} : Apart (τ f) y → (∀ j, Pole P Q (x + along f s (y j))) → g ∈ Sec (τ f) (card α) c' → g ≠ 0 →
    (∀ j, g (y j) = 0) → σ ∈ lifts S i x f s (d + card α) (c + c') y → Gen (C.down x f s g σ)

theorem apart_roots {τ : ℍ} (h : Apart τ y) {n : ℤ} (k : n ≠ 0) : Apart τ fun p : α × Fin n.natAbs × Fin n.natAbs => (y p.1 + smallPeriod τ p.2) / n := by
  rintro ⟨a, p⟩ ⟨b, q⟩ ne ⟨r, e⟩
  have e : period τ (n • r) = y a + smallPeriod τ p - (y b + smallPeriod τ q) := by rw [map_zsmul, e, zsmul_eq_mul]; field_simp
  obtain rfl : a = b := h.eq <| not_not.2 <| by
    convert add_mem (sub_mem (period_mem (n • r)) (smallPeriod_mem (τ := τ) p)) (smallPeriod_mem q) using 1; rw [e]; ring
  rw [add_sub_add_left_eq_sub, smallPeriod, smallPeriod, ← map_sub, (period_injective τ).eq_iff, Prod.ext_iff] at e
  have key (u v : Fin n.natAbs) (t : ℤ) (e : n * t = u - v) : u = v := by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨t, e.symm⟩ (by omega); omega
  exact ne (congrArg _ (Prod.ext (key _ _ _ e.1) (key _ _ _ e.2)))

def presheaf : Presheaf R (N.Idx → H) τ ι where
  fibre x := ((S.U i.succ).fibre x).map (C.π x)
  Γ f x s d c := span R {φ | C.Gen x f s d c φ}
  fibre_eq h := by rw [C.π_eq h, (S.U _).fibre_eq h]
  periodic f s d c h := periodic_of_le (Γ := fun x => span R {φ | C.Gen x f s d c φ}) h fun x x' h => span_mono <| by
    rintro _ @⟨α, _, y, c', g, σ, a, p, u, n, z, m⟩
    simpa [C.π_eq (same_add h _)] using Gen.mk (C := C) (x := x') (s := s) (d := d) (c := c) (σ := σ) a
      (by simpa only [Pole, over_same C.room.period (same_add h _), over_same (fun f p => C.room.le (C.room.period f p)) (same_add h _)] using p) u n z
      (by simpa only [mem_lifts, Presheaf.periodic _ _ _ _ _ h, Presheaf.fibre_eq _ (same_add h _)] using m)
  mem_fibre {f x s d c φ} y m := by
    refine span_induction ?_ (by simp) (fun _ _ _ _ => by rw [Pi.add_apply]; exact add_mem) (fun r _ _ => by rw [Pi.smul_apply]; exact smul_mem _ r) m
    rintro _ ⟨a, p, u, n, z, m⟩
    rw [down_apply]; exact smul_of_tower_mem _ _ (mem_map_of_mem ((S.U _).mem_fibre y m.1))
  automorphic {f x s d c φ} m := by
    refine span_induction ?_ .zero (fun _ _ _ _ => .add) (fun r _ _ h p y => by simp [h p y, smul_comm r]) m
    rintro _ @⟨α, _, y, c', g, σ, a, p, u, n, z, m⟩
    refine (u.2.inv.smul (d' := d + card α) (c' := c + c') (φ := fun z => C.π (x + along f s z) (σ z)) fun p z => ?_).cast (by ring) (by ring)
    simp only [(S.U _).automorphic m.1 p z, C.π_eq (same_along (f := f) (s := s) (y := z) (z := z + period (τ f) p) x (by simp)), LinearMap.map_smul_of_tower]
  shift {f x s d c φ} b m := mem_span_of (.funLeft R _ (· + b)) m <| by
    rintro _ @⟨α, _, y, c', g, σ, a, p, u, n, z, m⟩
    obtain ⟨m, l⟩ := mem_lifts.1 m
    have := Gen.mk (C := C) (x := x + along f s b) (s := s) (d := d) (c := c + d * b) (σ := fun z => σ (z + b)) (a.add_const (-b)) (by simpa [along_shift] using p)
      (Sec.shift u b) (fun e => n <| funext fun z => by simpa using congrFun e (z - b)) (by simpa using z)
      (mem_lifts.2 ⟨by convert (S.U _).shift b m using 2; push_cast; ring, by simpa [along_shift] using l⟩)
    simp only [down_apply, along_shift] at this; exact this
  scale {f x s d c φ k} h m := mem_span_of (.funLeft R _ ((k : ℂ) * ·)) m <| by
    rintro _ @⟨α, _, y, c', g, σ, a, p, u, n, z, m⟩
    obtain ⟨m, l⟩ := mem_lifts.1 m
    have e (w : ℂ) : k * (w / k) = w := mul_div_cancel₀ _ (mod_cast h)
    have o : (card (α × Fin k.natAbs × Fin k.natAbs) : ℤ) = k ^ 2 * card α := by simp [sq, mul_comm]
    have t (j) (q : Fin k.natAbs × Fin k.natAbs) := same_along (τ := τ) (f := f) (s := s) (y := y j) (z := y j + smallPeriod (τ f) q) x (by simp [smallPeriod])
    have := Gen.mk (C := C) (x := x) (s := k • s) (d := k ^ 2 * d) (c := k * c) (σ := fun z => σ (k * z)) (g := fun z => g (k * z)) (apart_roots a h)
      (fun j => by simpa only [along_smul, e, Pole, over_same C.room.period (t _ _), over_same (fun f p => C.room.le (C.room.period f p)) (t _ _)] using p j.1)
      (o ▸ Sec.scale u k) (fun v => n <| funext fun z => by simpa [e] using congrFun v (z / k)) (fun j => u.2.eq_zero_of_sub_mem (z j.1) (by simp [e, smallPeriod]))
      (mem_lifts.2 ⟨by simpa only [o, mul_add] using (S.U _).scale h m, fun j => by
        rw [along_smul, e, Presheaf.fibre_eq _ (t _ _), smallPeriod, (S.U _).automorphic m]; exact smul_of_tower_mem _ _ (l _)⟩)
    simp only [down_apply, along_smul] at this; exact this
  mul {f x s d c d' c' φ k} h m := mem_span_of (times R k) m <| by
    rintro _ @⟨α, _, y, c'', g, σ, a, p, u, n, z, m⟩
    simpa [smul_comm (k _)] using Gen.mk (C := C) (d := d + d') (c := c + c') (σ := fun z => k z • σ z) a p u n z
      (mem_lifts.2 ⟨by rw [add_right_comm d, add_right_comm c]; exact (S.U _).mul h m.1, fun j => smul_of_tower_mem _ _ ((mem_lifts.1 m).2 j)⟩)

variable (x f s d c y) in
abbrev part : Submodule R (ℂ → N.Idx → H) := (lifts S i x f s (d + card α) (c + -∑ j, y j) y).map (C.down x f s fun z => ∏ j, sigma (τ f) (z - y j))

theorem part_le (a : Apart (τ f) y) (p : ∀ j, Pole P Q (x + along f s (y j))) : C.part x f s d c y ≤ C.presheaf.Γ f x s d c := by
  rintro _ ⟨σ, m, rfl⟩
  obtain ⟨w, h⟩ := exists_notMem_of_countable (Set.countable_iUnion fun j => (countable_periods (τ f)).image (· + y j))
  exact subset_span <| Gen.mk a p (prod_sigma_mem _ _ _) (ne_iff.2 ⟨w, Finset.prod_ne_zero_iff.2 fun j _ => sigma_ne_zero fun k =>
    h (Set.mem_iUnion.2 ⟨j, _, k, by simp⟩)⟩) (fun j => Finset.prod_eq_zero (Finset.mem_univ j) (by simp)) m

include C in
theorem sub_notMem {a b} (p : Pole P Q (x + along f s a)) (o : Over P (x + along f s b)) : b - a ∉ periods (τ f) := fun m =>
  p.2 ((over_same C.room.period (same_along x m)).1 o)

theorem mem_part {c' g} (a : Apart (τ f) y) (u : g ∈ Sec (τ f) (card α) c') (n : g ≠ 0) (v : ∀ j, g (y j) = 0)
    (m : σ ∈ lifts S i x f s (d + card α) (c + c') y) (p : ∀ k, Pole P Q (x + along f s (z k))) (l : ∀ j, ∃ k, y j - z k ∈ periods (τ f)) :
    C.down x f s g σ ∈ C.part x f s d c z := by
  obtain ⟨h, e, k⟩ : ∃ h ∈ Sec (τ f) (card β - card α) (-∑ k, z k - c'), ∀ w, ∏ k, sigma (τ f) (w - z k) = g w * h w := by
    obtain ⟨A, ma, ea⟩ := Sec.exists_factors u a v
    obtain ⟨B, mb, eb⟩ := Sec.exists_factors (prod_sigma_mem (τ f) .univ z) a fun j => by simpa [Finset.prod_eq_zero_iff, sigma_eq_zero] using l j
    rw [sub_self] at ma
    have o (w) : A w ≠ 0 := by
      rw [Sec.eq_expUnit ma]; exact mul_ne_zero (fun o => n <| funext fun w => by simp [ea w, Sec.eq_expUnit ma w, o]) (by simp)
    exact ⟨B / A, ⟨mb.1.div ma.1 o, (mb.2.div ma.2).cast (by simp) (by ring)⟩, fun w => by rw [eb, ea, Pi.div_apply]; field_simp [o w]⟩
  obtain ⟨m, b⟩ := mem_lifts.1 m
  refine ⟨fun w => h w • σ w, mem_lifts.2 ⟨by convert (S.U _).mul e m using 2 <;> ring, fun j => ?_⟩, funext fun w => ?_⟩
  · by_cases t : ∃ k, z j - y k ∈ periods (τ f)
    · obtain ⟨k, t⟩ := t
      obtain ⟨q, e⟩ := id t
      rw [Presheaf.fibre_eq _ (same_along x t), ← add_eq_of_eq_sub' e, (S.U _).automorphic m]
      exact smul_of_tower_mem _ _ (smul_of_tower_mem _ _ (b k))
    · suffices h (z j) = 0 by simp [this]
      refine (mul_eq_zero.1 <| (k _).symm.trans <| Finset.prod_eq_zero (Finset.mem_univ j) (by simp)).resolve_left fun o => n ?_
      refine Sec.eq_zero_of_lt_card (y := fun o : Option α => o.elim (z j) y) u ?_ (by simp) (Option.forall.2 ⟨o, v⟩)
      rintro (_ | k) (_ | k') ne
      exacts [(ne rfl).elim, fun m => t ⟨k', m⟩, fun m => t ⟨k, by simpa using neg_mem m⟩, a (by simpa using ne)]
  · by_cases o : Over P (x + along f s w)
    · have : g w * h w ≠ 0 := k w ▸ Finset.prod_ne_zero_iff.2 fun j _ => sigma_ne_zero (C.sub_notMem (p j) o)
      simp only [down_apply, k, LinearMap.map_smul_of_tower, smul_smul, mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul this)]
    · simp [C.π_zero o]

theorem exists_le_part {B : Submodule R (ℂ → N.Idx → H)} (l : B ≤ C.presheaf.Γ f x s d c) (h : B.FG) :
    ∃ (α : Type) (_ : Fintype α) (y : α → ℂ), Apart (τ f) y ∧ (∀ j, Pole P Q (x + along f s (y j))) ∧ B ≤ C.part x f s d c y := by
  let I := {q : ℂ ⧸ periods (τ f) // Pole P Q (x + along f s q.out)}
  have k {φ} (m : φ ∈ C.presheaf.Γ f x s d c) : ∀ᶠ F : Finset I in .atTop, φ ∈ C.part x f s d c fun q : F => q.1.1.out := by
    refine span_induction ?_ (by simp only [zero_mem, Filter.eventually_true]) (fun _ _ _ _ a b => by filter_upwards [a, b] with _ using add_mem)
      (fun r _ _ h => h.mono fun _ => smul_mem _ r) m
    rintro _ @⟨α, _, y, c', g, σ, a, p, u, n, z, m⟩
    have t (j) : (y j : ℂ ⧸ periods (τ f)).out - y j ∈ periods (τ f) := QuotientAddGroup.eq_iff_sub_mem.1 (by simp)
    let q (j) : I := ⟨y j, by
      simpa only [Pole, over_same C.room.period (same_along x (t j)), over_same (fun f p => C.room.le (C.room.period f p)) (same_along x (t j))] using p j⟩
    filter_upwards [Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop {q j}] with F h
    exact C.mem_part a u n z m (·.1.2) fun j => ⟨⟨q j, by simpa using h j⟩, by simpa using neg_mem (t j)⟩
  obtain ⟨T, rfl⟩ := h
  obtain ⟨F, h⟩ := (T.eventually_all.2 fun φ m => k (l (subset_span m))).exists
  exact ⟨F, _, _, fun a b n m => n (by simpa [Subtype.val_inj] using QuotientAddGroup.eq_iff_sub_mem.2 m), (·.1.2), span_le.2 h⟩

section
variable (o : Over P x) (p : ∀ j, Pole P Q (x + along f s (y j))) (m : ∀ k, z k ∈ P)
include o p m

theorem eval_eq_zero (h : σ ∈ lifts S i x f s d c y) :
    LinearMap.funLeft R _ z (C.down x f s (fun z => ∏ j, sigma (τ f) (z - y j)) σ) = 0 ↔ σ ∈ lifts S i x f s d c (Sum.elim y z) := by
  have : ∀ k, ∏ j, sigma (τ f) (z k - y j) ≠ 0 := fun k => Finset.prod_ne_zero_iff.2 fun j _ => sigma_ne_zero (C.sub_notMem (p j) (over_along o (m k)))
  rw [funext_iff]; simp [this, mem_lifts.1 h, ← C.ker_π (over_along o (m _))]

include C in
theorem excess_le (n : s ≠ 0) (a : Apart (τ f) y) (b : Apart (τ f) z) (c) :
    excess (lifts S i x f s (d + card α) c (Sum.elim y z)) ((S.U i.castSucc).Γ f x s (d + card α) c) ≤
      N.r i * max (d + entry (N.g i f) s s - card β) 0 + N.e i f s := by
  have q : Over Q x := fun f j => C.room.le (o f j)
  refine (S.upper i _ c q n (Sum.forall.2 ⟨fun j => mem_of_over q n (p j).1, fun k => C.room.le (m k)⟩) ?_).trans_eq (by congr 3; simp; ring)
  have t (j k) := C.sub_notMem (p j) (over_along o (m k))
  rintro (j | j) (k | k) ne
  exacts [a (by simpa using ne), fun h => t j k (by simpa using neg_mem h), t k j, b (by simpa using ne)]

end

theorem dim_ker_le (o : Over P x) (m : ∀ k, z k ∈ P) (n : s ≠ 0) (b : Apart (τ f) z) :
    dim (C.presheaf.Γ f x s d c ⊓ LinearMap.ker (.funLeft R _ z)) ≤ .ofReal (N.r i * max (d + entry (N.g i f) s s - card β) 0 + N.e i f s) := by
  refine dim_le_of_fg fun B l h => ?_
  obtain ⟨α, _, y, a, p, k⟩ := C.exists_le_part (le_inf_iff.1 l).1 h
  have := finDim (S := S) (x := x) fun f j => C.room.le (o f j)
  grw [← C.excess_le o p m n a b (c + -∑ j, y j), excess, ofReal_realDim, ← dim_map_le_dim_map (f := C.down x f s fun z => ∏ j, sigma (τ f) (z - y j))]
  · refine dim_mono fun φ h => ?_
    obtain ⟨σ, t, rfl⟩ := k h
    exact ⟨σ, (C.eval_eq_zero o p m t).1 (l h).2, rfl⟩
  · refine fun σ _ e => funext fun w => (smul_eq_zero_of_right (M := ℂ) (A := N.Idx → H) _ ?_ :)
    by_cases o : Over P (x + along f s w)
    · exact (C.ker_π o).ge ((S.U _).mem_fibre w ((Quotient.mk_eq_zero _).1 e))
    · simp [C.π_zero o]

theorem le_realDim_map_funLeft (o : Over P x) (m : ∀ k, z k ∈ P) (n : s ≠ 0) (b : Apart (τ f) z) :
    N.r i * min (d + entry (N.g i f) s s) (card β) - N.e i f s ≤ realDim ((C.presheaf.Γ f x s d c).map (.funLeft R _ z)) := by
  have q : Over Q x := fun f j => C.room.le (o f j)
  have := finDim (S := S) q
  have : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩
  refine le_of_forall_pos_le_add fun ε h => ?_
  obtain ⟨D, h⟩ := Filter.eventually_atTop.1 (S.lower i f q n h)
  obtain ⟨w, u, v⟩ := C.room.spare
  let y (j : Fin (D - d).toNat) := w j
  have p (j) : Pole P Q (x + along f s (y j)) := ⟨over_along q (u j), fun k => v.ne_zero j.1 (by simpa using mem_of_over o n k)⟩
  have a : Apart (τ f) y := fun j k ne ⟨r, e⟩ => ne (Fin.ext (v.injective ((Submodule.Quotient.eq _).2 (e ▸ C.room.period f r))))
  specialize h (d + card (Fin (D - d).toNat)) (by simp; omega) (c + -∑ j, y j)
  grw [← C.part_le a p, part, ← map_comp, ← excess_eq_realDim_map fun _ t => (C.eval_eq_zero o p m t).symm]
  have e₁ := C.excess_le (d := d) o p m n a b (c + -∑ j, y j)
  have e₂ (k c) : excess ((S.U i.succ).Γ f x s k c) (lifts S i x f s k c y) ≤ ∑ _ : Fin (D - d).toNat, N.r i := by
    grw [lifts, excess_inf_left, excess_iInf_le]; refine Finset.sum_le_sum fun j _ => ?_
    rw [excess_comap]
    refine (excess_mono (B := (S.U i.succ).fibre _) (map_le_iff_le_comap.2 fun _ => (S.U _).mem_fibre (y j)) le_rfl).trans_eq ?_
    rw [excess_of_ge (S.mono_fibre (p j).1 i.castSucc_le_succ), S.dim_fibre i (p j).1, add_sub_cancel_left]
  have l {d c} : lifts S i x f s d c (Sum.elim y z) ≤ lifts S i x f s d c y := fun _ t => mem_lifts.2 ⟨t.1, fun j => (mem_lifts.1 t).2 (.inl j)⟩
  rw [← excess_add inf_le_left (le_lifts (y := y) q), ← excess_add l (le_lifts q)] at h
  grw [e₂, e₁] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Int.cast_add, Int.cast_natCast] at h
  rw [show ∀ a b : ℝ, min a b = a - max (a - b) 0 by grind]; linarith

theorem flat (L : Bundle τ ι) (n : s ≠ 0) {δ : ℝ} (h : |deg L f s - entry (N.g i f) s s| ≤ δ) :
    (twist L C.presheaf).NearlyFlat P (N.r i) f s (N.e i f s + N.r i * δ) := by
  intro x d c β _ z o m b
  rw [abs_le] at h
  constructor
  · refine ((dim_mono ?_).trans ((dim_map_le (times R fun y => L.θ (x + along f s y)) _).trans
      (C.dim_ker_le (d := d - deg L f s) (c := c - par L f x s) o m n b))).trans (ENNReal.ofReal_le_ofReal ?_)
    · rintro _ ⟨⟨φ, k, rfl⟩, e⟩
      exact ⟨φ, ⟨k, funext fun j => (smul_eq_zero_iff_right (L.ne_zero _)).1 (congrFun e j)⟩, rfl⟩
    · have : max ((d - deg L f s : ℤ) + entry (N.g i f) s s - card β) 0 ≤ max (d - card β : ℝ) 0 + δ := by rw [Int.cast_sub]; grind
      nlinarith [N.r_nonneg i]
  · refine le_trans ?_ ((C.le_realDim_map_funLeft (d := d - deg L f s) (c := c - par L f x s) o m n b).trans_eq ?_)
    · have : min (d : ℝ) (card β) ≤ min ((d - deg L f s : ℤ) + entry (N.g i f) s s) (card β) + δ := by rw [Int.cast_sub]; grind
      nlinarith [N.r_nonneg i]
    · simp only [twist, ← map_comp]
      exact realDim_map_eq_realDim_map fun φ _ => by rw [funext_iff, funext_iff]; simp [L.ne_zero]

end Cutter

theorem Stage.nonempty_piece (S : Stage R H τ N Q) (room : Room τ P Q) (i) : Nonempty (S.Piece P i) := by
  obtain ⟨C⟩ := Cutter.nonempty (S := S) (i := i) room
  have : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩
  obtain ⟨L, e, k⟩ := exists_bundle τ (fun f => (N.g i f).map round) 0 fun f => (N.symm i f).map _
  have near (f j k) : |L.M f j k - N.g i f j k| ≤ 1 := by rw [e, abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)
  refine ⟨twist L C.presheaf, L, k, near, C.π, C.π_eq, C.ker_π, C.π_zero, fun _ => rfl, ⟨fun {x} o => ?_, fun o => by simp [twist, Cutter.presheaf, C.π_zero o]⟩, ?_,
    fun f s n => C.flat L n ?_⟩
  · have q : Over Q x := fun f j => room.le (o f j)
    rw [← ofReal_realDim]; congr 1
    exact (excess_ker ..).symm.trans (by rw [C.ker_π o, excess_of_ge (S.mono_fibre q i.castSucc_le_succ), S.dim_fibre i q, add_sub_cancel_left])
  · intro f x s d c c' σ g α _ y o a p n u v w m l
    exact ⟨_, subset_span (Cutter.Gen.mk a (fun j => ⟨over_along (fun f j => room.le (o f j)) (p j).1, fun k => (p j).2 (mem_of_over o n k)⟩) u v w
      (Cutter.mem_lifts.2 ⟨m, l⟩)), by simp [smul_smul, div_eq_mul_inv]⟩
  · have : deg L f s - entry (N.g i f) s s = ∑ j, ∑ k, s j * s k * (L.M f j k - N.g i f j k) := by
      simp only [deg, entry, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr! 2; ring
    grw [this, sq, Finset.sum_mul_sum, Finset.abs_sum_le_sum_abs]; gcongr with j
    grw [Finset.abs_sum_le_sum_abs]; gcongr with k
    grw [abs_mul, near, abs_mul, mul_one]
