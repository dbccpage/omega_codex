import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.LocalIntersectionNumbers
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Order.Filter.Germ.Basic

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] {f f' : X → ℝ}

@[fun_prop] def Lip (f : X → ℝ) : Prop := ∃ K, LipschitzWith K f

namespace Lip
@[fun_prop] protected theorem const (c : ℝ) : Lip fun _ : X => c := ⟨0, .const c⟩
@[fun_prop] protected theorem dist (o : X) : Lip fun x => dist x o := ⟨1, .dist_left o⟩
@[fun_prop] protected theorem add : Lip f → Lip f' → Lip fun x => f x + f' x | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.add b⟩
@[fun_prop] protected theorem sub : Lip f → Lip f' → Lip fun x => f x - f' x | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.sub b⟩
@[fun_prop] protected theorem max : Lip f → Lip f' → Lip fun x => max (f x) (f' x) | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.max b⟩
@[fun_prop] protected theorem min : Lip f → Lip f' → Lip fun x => min (f x) (f' x) | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.min b⟩
@[fun_prop] theorem const_mul (h : Lip f) (c : ℝ) : Lip fun x => c * f x := let ⟨_, a⟩ := h; ⟨_, (lipschitzWith_smul c).comp a⟩
end Lip

def IsSigned (f : X → ℝ) : Prop := Lip f ∧ ∀ x, |f x| ≤ 1

def IsWeight (f : X → ℝ) : Prop := Lip f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem IsWeight.signed (h : IsWeight f) : IsSigned f := ⟨h.1, fun x => by have := h.2 x; grind⟩

def cutoffFunction (t : ℝ) : ℝ := max 0 (min t 1)

theorem Lip.isWeight_cutoffFunction (h : Lip f) : IsWeight fun x => cutoffFunction (f x) := ⟨(Lip.const 0).max (h.min (.const 1)), by grind [Graph.cutoffFunction]⟩

theorem swap_weight (γ : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (alt : γ.IsAlt) (w : IsWeight f)
    (loc : ∀ {f g}, IsSigned f → IsSigned g → (∀ x, f x = 0 ∨ g x = 0) → γ f g = 0) (bound : ∀ {f g}, IsSigned f → IsSigned g → |γ f g| ≤ C) : γ f 1 = 0 := by
  have key {t : X → ℝ} (lip : Lip t) (pos : ∀ x, 0 ≤ t x) (m : ℕ) : |γ (fun x => min (t x) m) 1| ≤ C := by
    obtain ⟨hat, e⟩ : ∃ hat : ℝ → X → ℝ, ∀ m, hat m = fun x => cutoffFunction (min (t x - m) (m - t x) + 1) := ⟨_, fun _ => rfl⟩
    have sg (m) : IsSigned (hat m) := e m ▸ (Lip.isWeight_cutoffFunction (by fun_prop)).signed
    have step {F : X → ℝ} {a m : ℝ} (h : Lip F ∧ ∀ x, |F x| ≤ cutoffFunction (m - t x)) (l : |a| ≤ 1) :
        Lip (F + a • hat m) ∧ ∀ x, |(F + a • hat m) x| ≤ cutoffFunction (m + 1 - t x) :=
      ⟨h.1.add ((sg m).1.const_mul a), fun x => by
        grw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_add_le, abs_mul, l, h.2, e]; clear * -; grind [cutoffFunction]⟩
    have sign {F : X → ℝ} {m : ℝ} (h : Lip F ∧ ∀ x, |F x| ≤ cutoffFunction (m - t x)) : IsSigned F := ⟨h.1, fun x => (h.2 x).trans (by simp [cutoffFunction])⟩
    suffices ∃ (F G : X → ℝ) (a b : ℝ), (Lip F ∧ ∀ x, |F x| ≤ cutoffFunction (m - t x)) ∧ (Lip G ∧ ∀ x, |G x| ≤ cutoffFunction (m - t x)) ∧ |a| ≤ 1 ∧ |b| ≤ 1 ∧
        a ^ 2 + b ^ 2 = 1 ∧ γ (F + a • hat m) (G + b • hat m) = γ (fun x => min (t x) m) 1 from
      let ⟨_, _, _, _, F, G, a, b, _, e⟩ := this; e ▸ bound (sign (step F a)) (sign (step G b))
    induction m with
    | zero => exact ⟨0, 0, 1, 0, ⟨.const 0, by simp [cutoffFunction]⟩, ⟨.const 0, by simp [cutoffFunction]⟩, by simp [pos, ← Pi.zero_def]⟩
    | succ m ih =>
      push_cast
      generalize (m : ℝ) = m at *
      obtain ⟨F, G, a, b, hF, hG, la, lb, one, q⟩ := ih
      refine ⟨_, _, b, -a, step hF la, step hG lb, lb, by simpa, by linarith, ?_⟩
      have far {F : X → ℝ} (h : Lip F ∧ ∀ x, |F x| ≤ cutoffFunction (m - t x)) : γ F (hat (m + 1)) = 0 :=
        loc (sign h) (sg _) fun x => by have := h.2 x; rw [e]; clear * - this; grind [cutoffFunction]
      have up (m : ℝ) := (lip.sub (.const m)).isWeight_cutoffFunction.signed
      have i := loc (up m) ((Lip.const m).sub lip).isWeight_cutoffFunction.signed (by clear * -; grind [cutoffFunction])
      have j := loc (up (m + 1)) (sg m) (by rw [e]; clear * -; grind [cutoffFunction])
      have e₁ : (fun x => min (t x) (m + 1)) = (fun x => min (t x) m) + fun x => cutoffFunction (t x - m) := by ext; rw [Pi.add_apply]; clear * -; grind [cutoffFunction]
      have e₂ : 1 = (fun x => cutoffFunction (t x - m)) + hat m + fun x => cutoffFunction (m - t x) := by ext; simp only [Pi.add_apply, Pi.one_apply, e]; clear * -; grind [cutoffFunction]
      have e₃ : (fun x => cutoffFunction (t x - m)) = hat (m + 1) + fun x => cutoffFunction (t x - (m + 1)) := by ext; simp only [Pi.add_apply, e]; clear * -; grind [cutoffFunction]
      have : γ (fun x => cutoffFunction (t x - m)) 1 = γ (hat (m + 1)) (hat m) := by rw [e₂, map_add, map_add, alt, i, e₃]; simp [j]
      rw [e₁, map_add γ (fun x => min (t x) m), LinearMap.add_apply, this, ← q]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt _, far hF, ← alt.neg G (hat (m + 1)), far hG,
        ← alt.neg (hat (m + 1)) (hat m)]
      linear_combination γ (hat (m + 1)) (hat m) * one
  by_contra ne
  obtain ⟨m, l⟩ := exists_lt_nsmul (abs_pos.2 ne) C
  have := key (w.1.const_mul m) (fun x => mul_nonneg m.cast_nonneg (w.2 x).1) m
  rw [show (fun x => min (m * f x) m) = (m : ℝ) • f from funext fun x => min_eq_left (mul_le_of_le_one_right m.cast_nonneg (w.2 x).2)] at this
  exact l.not_ge (by simpa using this)

variable {d : ℕ} {P : Type} [Meets d P] {u v z A D : P → ℝ} {l l' : Filter P} {g : P → X}

structure Times (l : Filter P) (D : P → ℝ) (g : P → X) where
  mul : (X → ℝ) →ₗ[ℝ] (P → ℝ) →ₗ[ℝ] P → ℝ
  mem (f : X → ℝ) (u : P → ℝ) : mul f u ∈ under D
  eq {f : X → ℝ} {u : P → ℝ} : IsSigned f → u ∈ under D → ∀ᶠ p in l, mul f u p = f (g p) * u p
  dom {u : P → ℝ} : u ∈ under D → ∃ H, IsConvex H ∧ ∀ f, IsSigned f → ∃ v, IsConvex v ∧ ∀ᶠ p in l, v p = H p + f (g p) * u p

def Times.mono (W : Times l D g) (le : l' ≤ l) : Times l' D g :=
  ⟨W.mul, W.mem, fun a b => le (W.eq a b), fun m => (W.dom m).imp fun _ => .imp_right fun h f s => (h f s).imp fun _ => .imp_right (le ·)⟩

theorem IsLabel.times {C : ℝ} (lab : IsLabel z A g) (pos : 0 ≤ D) (le : ∀ p, D p ≤ C * max (A p) 0) (h : ∀ᶠ p in l, z p = 0) : Nonempty (Times l D g) := by
  have dom {u} (m : u ∈ under D) : ∃ H, IsConvex H ∧ ∀ f, IsSigned f → ∃ v, IsConvex v ∧ ∀ᶠ p in l, v p = H p + f (g p) * u p :=
    let ⟨a, B, b⟩ := m
    (lab u (|B| * C) a fun p => by have : 0 ≤ D p := pos p; grw [b, mul_assoc, ← le, ← le_abs_self]).imp fun H => .imp_right fun k f ⟨⟨K, i⟩, j⟩ =>
      (k f K i j).imp fun _ => .imp_right h.mono
  let q : (P → ℝ) →ₗ[ℝ] Germ l ℝ := ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨r, e⟩ := (q ∘ₗ (under D).subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨s, rfl⟩ := r.exists_extend
  refine ⟨(LinearMap.mul ℝ _ ∘ₗ .funLeft ℝ ℝ g).compr₂ ((under D).subtype ∘ₗ s ∘ₗ q), fun _ _ => Subtype.prop _, fun {f u} sg m => ?_, dom⟩
  obtain ⟨H, c, k⟩ := dom m
  obtain ⟨v, a, b⟩ := k f sg
  refine Germ.coe_eq.1 (congrArg Subtype.val (LinearMap.congr_fun e ⟨q fun p => f (g p) * u p,
    ⟨_, under_of_le m (m.1.abs.clip (a.isDivisor.sub c.isDivisor)) fun p => abs_clip_le (abs_nonneg _)⟩, Germ.coe_eq.2 (b.mono fun p e => ?_)⟩))
  rw [← sub_eq_iff_eq_add'] at e
  exact (clamp_eq_self_of_abs_le (by grw [e, abs_mul, sg.2, one_mul])).trans e

namespace Local
variable (T : Local l D) (W : Times l D g)

theorem move (w : IsWeight f) (a : u ∈ under D) (b : v ∈ under D) (x) : T.B (W.mul f u) (cl v * x) = T.B (W.mul f v) (cl u * x) := by
  induction x using cycle_induction with
  | nef x n => ?_
  | _ => simp_all [mul_add]
  let β := (T.B ∘ₗ W.mul.flip u).compl₂ (LinearMap.mulRight ℝ x ∘ₗ cl ∘ₗ W.mul.flip v)
  obtain ⟨H, c, dom⟩ := W.dom b
  have loc {f f'} (i : IsSigned f) (j : IsSigned f') (h : ∀ x, f x = 0 ∨ f' x = 0) : β f f' = 0 :=
    T.eq_zero (W.mem f u) (W.mem f' v).1 (by filter_upwards [W.eq i a, W.eq j b] with p e e'; exact (h (g p)).imp (by simp [e, ·]) (by simp [e', ·])) x
  have bound {f f'} (i : IsSigned f) (j : IsSigned f') : |β f f'| ≤ 3 * T.B (fun p => |u p|) (cl H * x) := by
    have j' : IsSigned fun x => -1 * f' x := ⟨j.1.const_mul _, by simpa using j.2⟩
    obtain ⟨⟨V, k, e⟩, V', k', e'⟩ := dom f' j, dom _ j'
    have m := under_of_le a a.1.abs (by simp)
    have le : ∀ᶠ p in l, |W.mul f u p| ≤ |u p| := (W.eq i a).mono fun p e => by grw [e, abs_mul, i.2, one_mul]
    have same {u v w} (m : u ∈ under D) (a : IsDivisor v) (b : IsDivisor w) (e : ∀ᶠ p in l, v p = w p) : T.B u (cl v * x) = T.B u (cl w * x) :=
      T.eq_of_res (S := univ) m (by simp) (by rw [map_mul, map_mul, T.res_congr a b (e.mono fun _ e _ => e)])
    change |T.B (W.mul f u) (cl (W.mul f' v) * x)| ≤ _
    have p := same (W.mem f u) (W.mem f' v).1 (k.isDivisor.sub c.isDivisor) (by filter_upwards [e, W.eq j b] with p e e'; linarith)
    have q := same m (k.add k').isDivisor (c.add c).isDivisor (by filter_upwards [e, e'] with p e e'; linarith)
    simp only [cl_add, cl_sub, add_mul, sub_mul, map_add, map_sub] at p q
    grw [p, abs_sub, T.abs_le (W.mem ..) m le (n.cons k), T.abs_le (W.mem ..) m le (n.cons c)]
    linarith [T.nonneg m (by simp) (n.cons k')]
  have : T.B (W.mul f u) (cl (W.mul 1 v) * x) - T.B (W.mul 1 u) (cl (W.mul f v) * x) = 0 :=
    swap_weight (β - β.flip) (fun _ => sub_self _) w (fun i j h => by simp [loc i j h, loc j i fun x => (h x).symm])
      fun i j => (abs_sub _ _).trans (add_le_add (bound i j) (bound j i))
  have one {u} (a : u ∈ under D) : T.B (W.mul 1 u) = T.B u := T.congr (W.mem ..) a (by simpa using W.eq (f := 1) ⟨.const 1, by simp⟩ a)
  rwa [T.symm (W.mem ..) (W.mem ..), one a, one b, T.symm a (W.mem ..), T.symm b (W.mem ..), sub_eq_zero] at this

def weigh (w : IsWeight f) : Local (l ⊓ 𝓟 {p | 0 < f (g p)}) D where
  B := T.B ∘ₗ W.mul f
  nonneg a h := T.nonneg (W.mem ..) <| by
    filter_upwards [eventually_inf_principal.1 h, W.eq w.signed a] with p h e
    obtain z | z := (w.2 (g p)).1.eq_or_lt'
    exacts [by simp [e, z], e ▸ mul_nonneg z.le (h z)]
  le a pos n := (T.mono (W.mem ..) a ((W.eq w.signed a).mono fun p e => e.trans_le (mul_le_of_le_one_left (pos p) (w.2 _).2)) n).trans (T.le a pos n)
  symm := T.move W w
  apart a b h := T.eq_zero (W.mem ..) b ((W.eq w.signed a).mono fun p e => (h p).imp_left (by simp [e, ·]))

include W in
theorem nearly_flat {K : Set X} (m : D ∈ under D) (pos : ∀ p, 0 ≤ D p) (a : IsDivisor u) (compact : IsCompact K) (mem : ∀ᶠ p in l, g p ∈ K)
    (near : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∃ S U, FlatOn S U ∧ ∀ᶠ p in l, dist (g p) x < δ → 0 < D p → p ∈ S ∧ |u p - U p| ≤ ε * majorant p) (x) :
    T.B D (cl u * x) = 0 := by
  refine eq_zero_of_nef _ (fun x n => T.eq_zero_of_cut m fun δ z v b cut => ?_) x
  obtain ⟨H, dom⟩ := b.1
  refine abs_nonpos_iff.1 (le_zero_of_small (C := T.B D (cl H * x)) fun ε e _ => ?_)
  obtain ⟨f, w, one, good⟩ : ∃ f, IsWeight f ∧ (∀ y ∈ K, f y = 1) ∧ ∀ f', IsWeight f' → (∀ y, f' y ≤ f y) →
      |T.B (W.mul f' v) (cl u * x)| ≤ ε * T.B (W.mul f' D) (cl H * x) := by
    refine compact.induction_on ?_ (fun s t l ⟨f, w, one, k⟩ => ⟨f, w, fun y m => one y (l m), k⟩) ?_ fun y my => ?_
    · exact ⟨0, ⟨.const 0, by simp⟩, by simp, fun f w l => by simp [show f = 0 from funext fun y => (l y).antisymm (w.2 y).1]⟩
    · rintro s t ⟨f₁, ⟨l₁, w₁⟩, o₁, g₁⟩ ⟨f₂, ⟨l₂, w₂⟩, o₂, g₂⟩
      refine ⟨_, ⟨l₁.max l₂, by clear * - w₁ w₂; grind⟩, by clear * - w₁ w₂ o₁ o₂; grind, fun f ⟨lip, w⟩ le => ?_⟩
      have i := g₁ _ ⟨lip.min l₁, by clear * - w w₁; grind⟩ fun _ => min_le_right ..
      have j := g₂ (f - fun y => min (f y) (f₁ y)) ⟨lip.sub (lip.min l₁), by simp only [Pi.sub_apply]; clear * - w w₁; grind⟩
        (by simp only [Pi.sub_apply]; clear * - le w₁ w₂; grind)
      simp only [map_sub, LinearMap.sub_apply, abs_le] at i j ⊢
      constructor <;> linarith [i.1, i.2, j.1, j.2]
    obtain ⟨η, zη, S, U, flat, h⟩ := near y my (ε * δ) (by positivity)
    refine ⟨_, (((Lip.const η).sub (.dist y)).const_mul (η / 2)⁻¹).isWeight_cutoffFunction |> fun w => ⟨mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (half_pos zη)),
      _, w, fun y' k => ?_, fun f w le => ?_⟩⟩
    · rw [cutoffFunction, min_eq_right ((le_inv_mul_iff₀ (half_pos zη)).2 (by linarith [Metric.mem_ball.1 k]))]; simp
    obtain ⟨V, _, c, -, q⟩ := id flat
    replace h : ∀ᶠ p in l ⊓ 𝓟 {p | 0 < f (g p)}, p ∈ {p | v p ≠ 0} → (p ∈ S ∧ V p = U p) ∧ |u p - V p| ≤ ε * D p := by
      refine eventually_inf_principal.2 (h.mono fun p h i j => ?_)
      have big := ((cut p).resolve_left j).trans_eq (abs_of_nonneg (pos p))
      obtain ⟨s, k⟩ := h (by simpa [cutoffFunction, zη] using lt_of_lt_of_le i (le _)) ((mul_pos z (majorant_pos p)).trans_le big)
      exact ⟨⟨s, (q p s).1.symm⟩, by grw [← (q p s).1, k, mul_assoc, big]⟩
    have small (p) := abs_clip_le (x := u p - V p) (mul_nonneg e.le (pos p))
    have m' : (fun p => clip (ε * D p) (u p - V p)) ∈ under D := ⟨(m.1.const_mul ε).clip (a.sub c.isDivisor), ε, small⟩
    have := (T.weigh W w).dominated m' (Submodule.smul_mem _ ε m) (.of_forall small) dom n
    rwa [Local.symm _ m' b, Local.eq_of_res _ b (S := {p | v p ≠ 0}) (.of_forall fun _ => id) (y := cl u * x), map_smul] at this
    rw [map_mul, map_mul, Local.res_congr _ m'.1 (a.sub c.isDivisor) (h.mono fun p k j => clamp_eq_self_of_abs_le (k j).2), cl_sub, map_sub,
      Local.res_flat _ c.isDivisor flat (h.mono fun p k j => (k j).1), sub_zero]
  have same {u} (a : u ∈ under D) : T.B (W.mul f u) = T.B u :=
    T.congr (W.mem ..) a (by filter_upwards [W.eq w.signed a, mem] with p e m; simp [e, one _ m])
  simpa only [same m, same b] using good f w fun _ => le_rfl

end Local
end
end FormsAsCovers.Graph
