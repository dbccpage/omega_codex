import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open Cyc (deg Moving)
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {ξ η ρ : NS 𝓕} {c : Cyc 𝓕} {t : ℝ} {α : Type*} {s : Finset α} {X Y : ∀ n, Sys (Ω n)}

local notation "d" => Fintype.card ι

namespace NS

@[simp] theorem vol_mk (ξ : 𝓕.Cl) : (mk ξ).vol = 𝓕.vol ξ := by rw [vol, coe_mk, ← map_pow, Cyc.deg_mk, Varieties.vol]
@[simp] theorem degree_mk (i) (ξ : 𝓕.Cl) : degree i (mk ξ) = 𝓕.degree i ξ := by
  classical
  rw [Varieties.degree_apply, ← Cyc.deg_mk, map_mul, map_prod]; rfl
theorem degree_apply [DecidableEq ι] (i) (ξ : NS 𝓕) : degree i ξ = deg 𝓕 (ξ * ∏ j ∈ {i}ᶜ, (ruling 𝓕 j : Cyc 𝓕)) := by
  simp only [degree, LinearMap.comp_apply, LinearMap.mulRight_apply]; congr!
theorem vol_smul (t : ℝ) (ξ : NS 𝓕) : (t • ξ).vol = t ^ d * ξ.vol := by simp [vol, smul_pow, mul_div_assoc]
theorem cls_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : cls 𝓕 (X * Y) = cls 𝓕 X + cls 𝓕 Y := by rw [cls, Varieties.cls_mul x y, map_add]
theorem cls_pow (x : 𝓕.Rational X) (m : ℕ) : cls 𝓕 (X ^ m) = (m : ℝ) • cls 𝓕 X := by rw [cls, Varieties.cls_pow x, map_smul]
theorem H_eq : H 𝓕 = ∑ i, ruling 𝓕 i := map_sum ..
theorem ruling_sq (i) : (ruling 𝓕 i : Cyc 𝓕) ^ 2 = 0 := by classical exact Cycles.ruling_sq 𝓕 i
theorem deg_prod_ruling : deg 𝓕 (∏ i, (ruling 𝓕 i : Cyc 𝓕)) = 1 := by
  simp only [coe_mk, ← map_prod, Cyc.deg_mk, 𝓕.inter_prod_ruling]
theorem le_norm (ξ : NS 𝓕) : ξ ≤ ‖ξ‖ • H 𝓕 := (norm_le_iff.1 le_rfl).2

@[fun_prop] theorem continuous_deg_mul (c : Cyc 𝓕) : Continuous fun ξ : NS 𝓕 => deg 𝓕 (ξ * c) := by
  obtain ⟨c, rfl⟩ := Cyc.mk_surjective c
  induction c using Cycles.pow_induction with
  | pow η n m =>
    have v := (Varieties.Moving.of n).pow m
    refine AddMonoidHomClass.continuous_of_bound (deg 𝓕 ∘ₗ LinearMap.mulRight ℝ _ ∘ₗ toCyc) (deg 𝓕 (H 𝓕 * Cyc.mk ((η : 𝓕.Chow) ^ m))) fun ξ => ?_
    have := ((norm_le_iff (ξ := ξ)).1 le_rfl).imp (· v) (· v)
    simp only [coe_neg, coe_smul, neg_mul, smul_mul_assoc, map_neg, map_smul, smul_eq_mul, mul_comm ‖ξ‖] at this
    exact abs_le.2 this
  | add a b x y => simp only [map_add, mul_add]; exact x.add y
  | smul t a x => simp only [map_smul, mul_smul_comm]; exact x.const_smul t

theorem isClosed_nef : IsClosed {ξ : NS 𝓕 | ξ.Nef} := isClosed_closure
@[simp] theorem nef_cls (X) : (cls 𝓕 X).Nef := subset_closure ⟨X, rfl⟩
theorem nef_mk {ξ : 𝓕.Cl} (h : Varieties.Nef ξ) : (mk ξ).Nef := by obtain ⟨X, -, rfl⟩ := h.exists_cls; exact nef_cls X
@[simp] theorem nef_H : (H 𝓕).Nef := nef_mk 𝓕.nef_rulings
@[simp] theorem nef_ruling (i) : (ruling 𝓕 i).Nef := nef_mk (𝓕.nef_ruling i)

@[elab_as_elim] theorem Nef.induction {P : NS 𝓕 → Prop} (x : ξ.Nef) (closed : IsClosed {ξ | P ξ}) (of : ∀ ξ, Varieties.Nef ξ → P (mk ξ)) : P ξ :=
  closure_minimal (Set.range_subset_iff.2 fun X => of _ (.cls X)) closed x

theorem Nef.exists_tendsto (h : ξ.Nef) : ∃ x : ℕ → 𝓕.Cl, (∀ m, Varieties.Nef (x m)) ∧ Tendsto (fun m => mk (x m)) atTop (𝓝 ξ) := by
  obtain ⟨x, r, t⟩ := mem_closure_iff_seq_limit.1 h
  choose X e using r
  exact ⟨_, fun m => .cls (X m), t.congr fun m => (e m).symm⟩

theorem Nef.of_tendsto {l : Filter α} [l.NeBot] {x : α → NS 𝓕} (t : Tendsto x l (𝓝 ξ)) (n : ∀ᶠ a in l, (x a).Nef) : ξ.Nef :=
  isClosed_nef.mem_of_tendsto t n

@[simp] theorem Nef.zero : (0 : NS 𝓕).Nef := by simpa using nef_mk (𝓕 := 𝓕) .zero
theorem Nef.add (x : ξ.Nef) (y : η.Nef) : (ξ + η).Nef := 
  x.induction (isClosed_nef.preimage (continuous_add_const η)) fun ξ a =>
    y.induction (isClosed_nef.preimage (continuous_const_add (mk ξ))) fun _ b => by simpa using nef_mk (a.add b)
theorem Nef.smul (p : 0 ≤ t) (x : ξ.Nef) : (t • ξ).Nef :=
  x.induction (isClosed_nef.preimage (continuous_const_smul t)) fun _ n => by simpa using nef_mk (n.smul p)
theorem Nef.sum {ξ : α → NS 𝓕} (h : ∀ a ∈ s, (ξ a).Nef) : (∑ a ∈ s, ξ a).Nef := Finset.sum_induction _ _ (fun _ _ => add) zero h

instance : OrderClosedTopology (NS 𝓕) := ⟨by
  change IsClosed {p : NS 𝓕 × NS 𝓕 | ∀ c : 𝓕.Chow, Varieties.Moving c → deg 𝓕 (p.1 * Cyc.mk c) ≤ deg 𝓕 (p.2 * Cyc.mk c)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_le (continuous_deg_mul _).fst' (continuous_deg_mul _).snd'⟩

theorem Nef.nonneg (x : ξ.Nef) : 0 ≤ ξ := x.induction isClosed_Ici fun _ n => by simpa using mk_mono n.nonneg

end NS

namespace Cyc

theorem Moving.prod {c : α → Cyc 𝓕} (h : ∀ a ∈ s, Moving (c a)) : Moving (∏ a ∈ s, c a) := Finset.prod_induction _ _ (fun _ _ => mul) one h
theorem Moving.pow (h : Moving c) (m : ℕ) : Moving (c ^ m) := by simpa using Moving.prod (s := .range m) fun _ _ => h

theorem _root_.Maass.Varieties.Moving.cyc {c : 𝓕.Chow} (m : Varieties.Moving c) : Moving (mk c) := by
  induction m with
  | one => simpa using .one
  | of h => exact .of (NS.nef_mk h)
  | add _ _ a b => simpa using a.add b
  | mul _ _ a b => simpa using a.mul b
  | smul p _ a => simpa using a.smul p

theorem Moving.keeps (m : Moving c) {a : Cyc 𝓕} (h : ∀ b : 𝓕.Chow, Varieties.Moving b → 0 ≤ deg 𝓕 (a * mk b)) (b : 𝓕.Chow)
    (v : Varieties.Moving b) : 0 ≤ deg 𝓕 (c * a * mk b) := by
  induction m generalizing a b with
  | one => simpa using h b v
  | of n =>
    rw [mul_assoc]
    exact n.induction (isClosed_le continuous_const (NS.continuous_deg_mul _)) fun ξ x => by
      simpa only [map_mul, NS.coe_mk, mul_left_comm] using h _ (.mul (.of x) v)
  | add _ _ x y => simpa [add_mul] using add_nonneg (x h b v) (y h b v)
  | mul _ _ x y => simpa only [mul_assoc] using x (y h) b v
  | smul p _ x => simpa using mul_nonneg p (x h b v)

theorem deg_mul_mono (l : ξ ≤ η) (m : Moving c) : deg 𝓕 (ξ * c) ≤ deg 𝓕 (η * c) := by
  simpa [sub_mul, mul_comm c] using m.keeps (a := η - ξ) (fun b v => by simpa [sub_mul] using l v) 1 .one
theorem deg_mul_nonneg (l : 0 ≤ ξ) (m : Moving c) : 0 ≤ deg 𝓕 (ξ * c) := by simpa using deg_mul_mono l m

theorem abs_deg_mul_le (ξ : NS 𝓕) (m : Moving c) : |deg 𝓕 (ξ * c)| ≤ ‖ξ‖ * deg 𝓕 (NS.H 𝓕 * c) := by
  simpa [abs_le] using ((NS.norm_le_iff (ξ := ξ)).1 le_rfl).imp (deg_mul_mono · m) (deg_mul_mono · m)

theorem Moving.deg_nonneg (m : Moving c) : 0 ≤ deg 𝓕 c := by simpa using m.keeps (a := 1) (fun b v => by simpa using v.inter_nonneg) 1 .one
theorem exists_sub (c : Cyc 𝓕) : ∃ a b, Moving a ∧ Moving b ∧ c = a - b := by
  obtain ⟨c, rfl⟩ := mk_surjective c
  induction c using Cycles.pow_induction with
  | pow ξ n m => exact ⟨_, _, ((Varieties.Moving.of n).pow m).cyc, .of .zero, by simp⟩
  | add _ _ x y =>
    obtain ⟨⟨a, b, p, q, e⟩, a', b', p', q', e'⟩ := And.intro x y
    exact ⟨_, _, p.add p', q.add q', by rw [map_add, e, e']; ring⟩
  | smul t _ x =>
    obtain ⟨a, b, p, q, e⟩ := x
    obtain l | l := le_total 0 t
    · exact ⟨_, _, p.smul l, q.smul l, by rw [map_smul, e, smul_sub]⟩
    · exact ⟨_, _, q.smul (neg_nonneg.2 l), p.smul (neg_nonneg.2 l), by rw [map_smul, e]; module⟩

theorem deg_pow_mul_mono (x : ξ.Nef) (y : η.Nef) (l : ξ ≤ η) (e : ℕ) (m : Moving c) :
    deg 𝓕 ((ξ : Cyc 𝓕) ^ e * c) ≤ deg 𝓕 ((η : Cyc 𝓕) ^ e * c) := by
  induction e generalizing c with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ', mul_assoc, mul_assoc]
    exact (ih (.mul (.of x) m)).trans (by rw [mul_left_comm]; exact deg_mul_mono l (((Moving.of y).pow e).mul m))

theorem Moving.eq_zero (m : Moving c) (h : ∀ e : ℕ, deg 𝓕 (c * (NS.H 𝓕 : Cyc 𝓕) ^ e) = 0) : c = 0 := ext fun k => by
  obtain ⟨k, rfl⟩ := mk_surjective k
  rw [zero_mul, map_zero]
  induction k using Cycles.pow_induction with
  | pow ξ n e =>
    refine le_antisymm ?_ (m.mul ((Varieties.Moving.of n).pow e).cyc).deg_nonneg
    have := deg_pow_mul_mono (NS.nef_mk n) (NS.nef_H.smul (norm_nonneg _)) (NS.le_norm _) e m
    rw [NS.coe_mk] at this
    simpa [smul_pow, mul_comm _ c, h] using this
  | _ => simp [mul_add, *]

theorem deg_prod_eq_zero (ξ : α → NS 𝓕) (h : s.card ≠ d) : deg 𝓕 (∏ a ∈ s, (ξ a : Cyc 𝓕)) = 0 := by
  obtain ⟨x, rfl⟩ := NS.mk_surjective.comp_left ξ
  simp only [Function.comp, NS.coe_mk, ← map_prod, deg_mk]
  simpa using Cycles.inter_other (s.1.map x) (by simpa)

inductive Tends (l : Filter α) : (α → Cyc 𝓕) → Cyc 𝓕 → Prop
  | const (c : _) : Tends l (fun _ => c) c
  | of {x : α → NS 𝓕} {ξ : NS 𝓕} : (∀ᶠ a in l, (x a).Nef) → Tendsto x l (𝓝 ξ) → Tends l (fun a => (x a : Cyc 𝓕)) ξ
  | add {x y : _} {c c' : _} : Tends l x c → Tends l y c' → Tends l (fun a => x a + y a) (c + c')
  | mul {x y : _} {c c' : _} : Tends l x c → Tends l y c' → Tends l (fun a => x a * y a) (c * c')
  | smul {s : α → ℝ} {t : ℝ} {x : _} {c : _} : Tendsto s l (𝓝 t) → Tends l x c → Tends l (fun a => s a • x a) (t • c)

namespace Tends
variable {l : Filter α} {x y : α → Cyc 𝓕} {c' : Cyc 𝓕}

theorem neg (h : Tends l x c) : Tends l (fun a => -x a) (-c) := by simpa using h.smul (tendsto_const_nhds (x := -1))

theorem sub (h : Tends l x c) (k : Tends l y c') : Tends l (fun a => x a - y a) (c - c') := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Tends l x c) : ∀ m : ℕ, Tends l (fun a => x a ^ m) (c ^ m)
  | 0 => by simpa using const 1
  | m + 1 => by simpa only [pow_succ] using (h.pow m).mul h

variable (l) in
inductive Monomial : (α → Cyc 𝓕) → Cyc 𝓕 → Prop
  | one : Monomial (fun _ => 1) 1
  | mul {x : α → NS 𝓕} {ξ : NS 𝓕} {y : _} {c : _} : (∀ᶠ a in l, (x a).Nef) → Tendsto x l (𝓝 ξ) → Monomial y c → Monomial (fun a => x a * y a) (ξ * c)

theorem Monomial.moving (h : Monomial l x c) : ∀ᶠ a in l, Moving (x a) := by
  induction h with
  | one => exact .of_forall fun _ => .one
  | mul n _ _ m => filter_upwards [n, m] with a n m using .mul (.of n) m

theorem Monomial.deg_mul (h : Monomial l x c) (k : Cyc 𝓕) : Tendsto (fun a => deg 𝓕 (x a * k)) l (𝓝 (deg 𝓕 (c * k))) := by
  induction h generalizing k with
  | one => exact tendsto_const_nhds
  | @mul x ξ y c _ t m ih =>
    suffices h : ∀ k : Cyc 𝓕, Moving k → Tendsto (fun a => deg 𝓕 (x a * y a * k)) l (𝓝 (deg 𝓕 (ξ * c * k))) by
      obtain ⟨a, b, p, q, rfl⟩ := exists_sub k
      simpa only [mul_sub, map_sub] using (h a p).sub (h b q)
    intro k v
    have z : Tendsto (fun a => deg 𝓕 ((x a - ξ : NS 𝓕) * (y a * k))) l (𝓝 0) := by
      refine squeeze_zero_norm' (m.moving.mono fun a w => abs_deg_mul_le _ (w.mul v)) ?_
      simpa only [zero_mul, mul_left_comm] using (tendsto_iff_norm_sub_tendsto_zero.1 t).mul (ih (NS.H 𝓕 * k))
    convert z.add (ih (ξ * k)) using 2
    · rw [← map_add, NS.coe_sub]; congr 1; ring
    · rw [zero_add]; congr 1; ring

protected theorem deg (h : Tends l x c) : Tendsto (fun a => deg 𝓕 (x a)) l (𝓝 (deg 𝓕 c)) := by
  let P (x : α → Cyc 𝓕) (c) := ∀ y m, Monomial l y m → ∀ k, Tendsto (fun a => deg 𝓕 (x a * (y a * k))) l (𝓝 (deg 𝓕 (c * (m * k))))
  suffices ∀ z g, P z g → P (fun a => x a * z a) (c * g) by
    simpa using this (fun _ => 1) 1 (fun y m h k => by simpa using h.deg_mul k) _ _ .one 1
  induction h with intro z g p y m h k
  | const c => convert p y m h (c * k) using 3 <;> ring
  | of n t => convert p _ _ (.mul n t h) k using 3 <;> ring
  | add _ _ a b => simpa only [add_mul, map_add] using (a z g p y m h k).add (b z g p y m h k)
  | mul _ _ a b => simpa only [mul_assoc] using a _ _ (b z g p) y m h k
  | smul t _ a => simpa only [smul_mul_assoc, map_smul] using t.smul (a z g p y m h k)

end Tends
end Cyc

namespace NS

theorem tendsto_vol {l : Filter α} {x : α → NS 𝓕} (n : ∀ᶠ a in l, (x a).Nef) (t : Tendsto x l (𝓝 ξ)) : Tendsto (fun a => (x a).vol) l (𝓝 ξ.vol) :=
  ((Cyc.Tends.of n t).pow d).deg.div_const _

@[fun_prop] theorem continuous_vol_line (ξ η : NS 𝓕) : Continuous fun t : ℝ => (ξ + t • η).vol := by
  simpa [vol] using (Cycles.continuous_line (deg 𝓕) ξ η 1 d).div_const ((d).factorial : ℝ)

@[fun_prop] theorem continuous_degree (i) : Continuous (degree (𝓕 := 𝓕) i) := continuous_deg_mul _
theorem Nef.vol_nonneg (x : ξ.Nef) : 0 ≤ ξ.vol := div_nonneg ((Moving.of x).pow _).deg_nonneg (by positivity)
theorem Nef.vol_mono (x : ξ.Nef) (y : η.Nef) (l : ξ ≤ η) : ξ.vol ≤ η.vol := by
  unfold vol; gcongr; simpa using Cyc.deg_pow_mul_mono x y l d .one
@[simp] theorem vol_H : (H 𝓕).vol = 1 := by
  rw [vol, H_eq, coe_sum, ← Finset.card_univ, (Cycles.sum_pow_card _ ruling_sq).1, ← nsmul_eq_mul, map_nsmul, deg_prod_ruling]
  simp [Nat.factorial_ne_zero]
theorem degree_mono (i) (l : ξ ≤ η) : degree i ξ ≤ degree i η := Cyc.deg_mul_mono l (.prod fun j _ => .of (nef_ruling j))

theorem minkowski (x : ξ.Nef) (y : η.Nef) : ξ.vol ^ (d : ℝ)⁻¹ + η.vol ^ (d : ℝ)⁻¹ ≤ (ξ + η).vol ^ (d : ℝ)⁻¹ := by
  obtain ⟨⟨a, p, s⟩, b, q, t⟩ := And.intro x.exists_tendsto y.exists_tendsto
  have lim {x : ℕ → 𝓕.Cl} {ξ} (n : ∀ m, Varieties.Nef (x m)) (t : Tendsto (fun m => mk (x m)) atTop (𝓝 ξ)) :=
    (tendsto_vol (.of_forall fun m => nef_mk (n m)) t).rpow_const (p := (d : ℝ)⁻¹) (.inr (by positivity))
  refine le_of_tendsto_of_tendsto' ((lim p s).add (lim q t)) (lim (fun m => (p m).add (q m)) (by simpa using s.add t)) fun m => ?_
  simpa only [vol_mk, Varieties.volume_eq_vol, p m, q m, (p m).add (q m)] using Varieties.minkowski (p m) (q m)

theorem teissier_inequality₂ (x : ξ.Nef) (y : η.Nef) :
    deg 𝓕 ((ξ : Cyc 𝓕) ^ d) ^ (d - 1) * deg 𝓕 ((η : Cyc 𝓕) ^ d) ≤ deg 𝓕 ((ξ : Cyc 𝓕) ^ (d - 1) * η) ^ d := by
  obtain ⟨⟨a, p, s⟩, b, q, t⟩ := And.intro x.exists_tendsto y.exists_tendsto
  have s := Cyc.Tends.of (.of_forall fun m => nef_mk (p m)) s
  have t := Cyc.Tends.of (.of_forall fun m => nef_mk (q m)) t
  refine le_of_tendsto_of_tendsto' (((s.pow d).deg.pow _).mul (t.pow d).deg) (((s.pow _).mul t).deg.pow _) fun m => ?_
  simpa only [coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk] using Varieties.teissier_inequality (p m) (q m)

theorem siu_theorem (x : ξ.Nef) (y : η.Nef) (h : d * deg 𝓕 ((η : Cyc 𝓕) ^ (d - 1) * ξ) < deg 𝓕 ((η : Cyc 𝓕) ^ d)) : ξ ≤ η := by
  obtain ⟨⟨a, p, s⟩, b, q, t⟩ := And.intro x.exists_tendsto y.exists_tendsto
  refine le_of_tendsto_of_tendsto s t ?_
  have s := Cyc.Tends.of (.of_forall fun m => nef_mk (p m)) s
  have t := Cyc.Tends.of (.of_forall fun m => nef_mk (q m)) t
  filter_upwards [(((t.pow _).mul s).deg.const_mul _).eventually_lt (t.pow d).deg h] with m l
  exact mk_le_mk_of_siu_inequality (p m) (q m) (by simpa only [coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk, Roofs.along_apply, Roofs.power] using l)

end NS
end RankTwoForms.Hybrid
