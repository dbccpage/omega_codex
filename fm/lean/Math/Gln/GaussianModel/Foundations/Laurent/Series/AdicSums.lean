import Gln.GaussianModel.Foundations.Laurent.Series.Scalars

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
variable {F F' : Type} [OpField F] [OpField F'] {ι κ γ : Type*} [MulAction Sym γ] {z : γ} {f f' : ι → Ser F} {X : Ser F} {a : ℝ}

structure Converges (f : ι → Ser F) : Prop where
  series (i) : f i ∈ series F
  small (a : ℝ) : ∀ᶠ i in cofinite, f i ∈ Val a

namespace Converges

theorem of_val {v : ι → ℝ} (h : ∀ i, f i ∈ Val (v i)) (l : Tendsto v cofinite atTop) : Converges f :=
  ⟨fun i => Val.series (h i), fun a => (l.eventually_ge_atTop a).mono fun i => Val.mono (h i)⟩

theorem of_linear {f : ℕ → Ser F} {r : ℝ} (p : 0 < r) (h : ∀ n : ℕ, f n ∈ Val (n * r + a)) : Converges f :=
  of_val h (Nat.cofinite_eq_atTop ▸ tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const p))

theorem of_finset (h : ∀ i, f i ∈ Ser.series F) (k : ∀ a, ∃ s : Finset ι, ∀ i ∉ s, f i ∈ Val a) : Converges f :=
  ⟨h, fun a => let ⟨s, e⟩ := k a; s.eventually_cofinite_notMem.mono e⟩

theorem exists_finset (c : Converges f) (a) : ∃ s : Finset ι, ∀ i ∉ s, f i ∈ Val a := ⟨(eventually_cofinite.1 (c.small a)).toFinset, by simp⟩

theorem exists_val (c : Converges f) : ∃ a, ∀ i, f i ∈ Val a := by
  obtain ⟨s, h⟩ := c.exists_finset 0
  choose n k using fun i => Ser.exists_val (c.series i)
  obtain ⟨a, p, l⟩ := ((eventually_le_atBot 0).and (s.eventually_all.2 fun i _ => eventually_le_atBot (n i : ℝ))).exists
  exact ⟨a, fun i => (em (i ∈ s)).elim (fun m => Val.mono (k i) (l i m)) fun m => Val.mono (h i m) p⟩

theorem finite (c : Converges f) (n) : (support fun i => coeff n (f i)).Finite :=
  eventually_cofinite.1 ((c.small _).mono fun _ h => Val.coeff_eq_zero h (lt_add_one _))

theorem comp (c : Converges f) {e : κ → ι} (i : Injective e) : Converges fun k => f (e k) :=
  ⟨fun _ => c.series _, fun a => i.tendsto_cofinite.eventually (c.small a)⟩

theorem exists_sum (c : Converges f) : ∃ X ∈ Ser.series F, ∀ n, coeff n X = ∑ᶠ i, coeff n (f i) :=
  let ⟨a, h⟩ := c.exists_val
  (exists_coeff_eq (a := a) fun n l => by simp [Val.coeff_eq_zero (h _) l]).imp fun _ => .imp_left Val.series

end Converges

open Classical in
def adicSum (f : ι → Ser F) : Ser F := if c : Converges f then c.exists_sum.choose else 0

@[inherit_doc adicSum] scoped notation3 "∑ₜ " (...) ", " r:67:(scoped f => adicSum f) => r

theorem adicSum_of_not_converges (c : ¬Converges f) : adicSum f = 0 := by simp [adicSum, c]

@[simp] theorem adicSum_mem_series : adicSum f ∈ series F := by
  unfold adicSum; split_ifs with c; exacts [c.exists_sum.choose_spec.1, zero_mem _]

theorem coeff_adicSum (c : Converges f) (n) : coeff n (adicSum f) = ∑ᶠ i, coeff n (f i) := by simp [adicSum, c, c.exists_sum.choose_spec.2]

attribute [irreducible] adicSum

macro_rules | `(tactic| is_series) => `(tactic| with_reducible first | exact adicSum_mem_series | exact mk_mem_series)

protected theorem Val.adicSum (h : ∀ i, f i ∈ Val a) : adicSum f ∈ Val a := by
  by_cases c : Converges f
  · exact mem_val.2 ⟨by simp, fun n l => by simp [coeff_adicSum c, Val.coeff_eq_zero (h _) l]⟩
  · simp [adicSum_of_not_converges c]

theorem Converges.sub_sum (c : Converges f) (s : Finset ι) (h : ∀ i ∉ s, f i ∈ Val a) : adicSum f - ∑ i ∈ s, f i ∈ Val a :=
  mem_val.2 ⟨sub_mem adicSum_mem_series (sum_mem fun i _ => c.series i), fun n l => by
    rw [map_sub, map_sum, coeff_adicSum c, sub_eq_zero]
    exact finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun i m => Val.coeff_eq_zero (h i m) l)⟩

theorem sums (h : ∀ i, f i ∈ series F) (k : ∀ a, ∃ s : Finset ι, (∀ i ∉ s, f i ∈ Val a) ∧ X - ∑ i ∈ s, f i ∈ Val a) : Converges f ∧ adicSum f = X :=
  have c : Converges f := .of_finset h fun a => (k a).imp fun _ => And.left
  ⟨c, eq_of_val fun n => let ⟨s, p, q⟩ := k n; by simpa using sub_mem (c.sub_sum s p) q⟩

theorem adicSum_eq_sum (s : Finset ι) (h : ∀ i, f i ∈ series F) (z : ∀ i ∉ s, f i = 0) : adicSum f = ∑ i ∈ s, f i :=
  (sums h fun _ => ⟨s, by simp +contextual [z]⟩).2

theorem adicSum_eq_single (j) (h : f j ∈ series F) (z : ∀ i ≠ j, f i = 0) : adicSum f = f j := by
  rw [adicSum_eq_sum {j} (fun i => by by_cases e : i = j <;> simp [*]) (by simpa), Finset.sum_singleton]

@[simp] theorem adicSum_zero : ∑ₜ _ : ι, (0 : Ser F) = 0 := eq_zero_of_val fun _ => Val.adicSum fun _ => zero_mem _

theorem Converges.map (c : Converges f) (φ : Ser F →+ Ser F') (h : ∀ X ∈ Ser.series F, φ X ∈ Ser.series F') (k : ∀ a, ∃ b, ∀ X ∈ Val b, φ X ∈ Val a) :
    (Converges fun i => φ (f i)) ∧ ∑ₜ i, φ (f i) = φ (adicSum f) :=
  sums (fun i => h _ (c.series i)) fun a => let ⟨b, p⟩ := k a; let ⟨s, q⟩ := c.exists_finset b
    ⟨s, fun i m => p _ (q i m), by simpa using p _ (c.sub_sum s q)⟩

theorem Converges.sandwich {Y} (c : Converges f) (h : X ∈ Ser.series F) (k : Y ∈ Ser.series F) :
    (Converges fun i => X * f i * Y) ∧ ∑ₜ i, X * f i * Y = X * adicSum f * Y :=
  let ⟨m, p⟩ := Ser.exists_val h; let ⟨n, q⟩ := Ser.exists_val k
  c.map ((AddMonoidHom.mulRight Y).comp (.mulLeft X)) (fun _ m => mul_mem (mul_mem h m) k) fun a => ⟨a - m - n, fun _ r => Val.mul_le (Val.mul p r) q⟩

theorem Converges.mul_left (c : Converges f) (h : X ∈ Ser.series F) : Converges fun i => X * f i := by simpa using (c.sandwich h (one_mem _)).1
theorem Converges.mul_right (c : Converges f) (h : X ∈ Ser.series F) : Converges fun i => f i * X := by simpa using (c.sandwich (one_mem _) h).1
theorem mul_adicSum (c : Converges f) (h : X ∈ series F) : X * adicSum f = ∑ₜ i, X * f i := by simpa using (c.sandwich h (one_mem _)).2.symm
theorem adicSum_mul (c : Converges f) (h : X ∈ series F) : adicSum f * X = ∑ₜ i, f i * X := by simpa using (c.sandwich (one_mem _) h).2.symm
theorem Converges.smul (c : Converges f) (s : Scalar (Ser F)) : Converges fun i => s • f i := by simpa only [Algebra.smul_def] using c.mul_left scalar_mem_series
theorem smul_adicSum (c : Converges f) (s : Scalar (Ser F)) : s • adicSum f = ∑ₜ i, s • f i := by simpa only [Algebra.smul_def] using mul_adicSum c scalar_mem_series

theorem Converges.add (c : Converges f) (d : Converges f') : Converges fun i => f i + f' i :=
  ⟨fun i => add_mem (c.series i) (d.series i), fun a => ((c.small a).and (d.small a)).mono fun _ h => add_mem h.1 h.2⟩

theorem Converges.sub (c : Converges f) (d : Converges f') : Converges fun i => f i - f' i :=
  ⟨fun i => sub_mem (c.series i) (d.series i), fun a => ((c.small a).and (d.small a)).mono fun _ h => sub_mem h.1 h.2⟩

theorem adicSum_add (c : Converges f) (d : Converges f') : ∑ₜ i, (f i + f' i) = adicSum f + adicSum f' :=
  ext (by simp) (by is_series) fun n => by simp [coeff_adicSum, c, d, c.add d, finsum_add_distrib (c.finite n) (d.finite n)]

theorem adicSum_sub (c : Converges f) (d : Converges f') : ∑ₜ i, (f i - f' i) = adicSum f - adicSum f' := by
  rw [eq_sub_iff_add_eq, ← adicSum_add (c.sub d) d]; simp

@[simp] theorem converges_copy {g : Sym} : (Converges fun i => g • f i) ↔ Converges f := by constructor <;> rintro ⟨⟩ <;> constructor <;> simp_all

@[simp] theorem copy_adicSum (g : Sym) : g • adicSum f = ∑ₜ i, g • f i := by
  by_cases c : Converges f
  · exact (c.map (DistribSMul.toAddMonoidHom _ g) (fun _ => copy_mem_series) fun a => ⟨a, fun _ => Val.copy⟩).2.symm
  · simp [adicSum_of_not_converges, c]

theorem adicSum_apart (h : f ⫫ z) : adicSum f ⫫ z := h.of fun g e => (copy_adicSum g).trans (congrArg adicSum e)
theorem lies_adicSum [Countable ι] {S} (h : ∀ i, Lies S (f i)) : Lies S (adicSum f) := (lies_pi.2 h).of fun g e => (copy_adicSum g).trans (congrArg adicSum e)

theorem adicSum_equiv (e : κ ≃ ι) (f : ι → Ser F) : ∑ₜ k, f (e k) = adicSum f := by
  by_cases c : Converges f
  · exact ext (by simp) (by simp) fun n => by rw [coeff_adicSum c, coeff_adicSum (c.comp e.injective), ← finsum_comp_equiv e]
  · rw [adicSum_of_not_converges c, adicSum_of_not_converges fun d => c (by simpa using d.comp e.symm.injective)]

theorem adicSum_comp (c : Converges f) {e : κ → ι} (i : Injective e) (z : ∀ i ∉ range e, f i = 0) : ∑ₜ k, f (e k) = adicSum f :=
  (sums (fun _ => c.series _) fun a => let ⟨s, h⟩ := c.exists_finset a
    ⟨s.preimage e i.injOn, by simp +contextual [h], by rw [Finset.sum_preimage e s _ f fun i _ => z i]; exact c.sub_sum s h⟩).2

theorem Converges.group (c : Converges f) (π : ι → κ) (S : κ → Finset ι) (e : ∀ i k, i ∈ S k ↔ π i = k) :
    (Converges fun k => ∑ i ∈ S k, f i) ∧ ∑ₜ k, ∑ i ∈ S k, f i = adicSum f := by
  classical
  refine sums (fun _ => sum_mem fun i _ => c.series i) fun a => ?_
  obtain ⟨s, h⟩ := c.exists_finset a
  refine ⟨s.image π, fun k m => sum_mem fun i n => h i (by grind), ?_⟩
  rw [← Finset.sum_biUnion fun _ _ _ _ _ => Finset.disjoint_left.2 (by grind)]
  exact c.sub_sum _ fun i m => h i fun n => m (by simp [e]; grind)

theorem Converges.row {f : ι × κ → Ser F} (c : Converges f) (i) : Converges fun k => f (i, k) := c.comp (Prod.mk_right_injective i)

theorem Converges.rows {f : ι × κ → Ser F} (c : Converges f) : (Converges fun i => ∑ₜ k, f (i, k)) ∧ ∑ₜ i, ∑ₜ k, f (i, k) = adicSum f := by
  classical
  refine sums (by simp) fun a => ?_
  obtain ⟨s, h⟩ := c.exists_finset a
  refine ⟨s.image Prod.fst, fun i m => Val.adicSum fun k => h _ (by grind), ?_⟩
  simpa [Finset.sum_product] using sub_mem (c.sub_sum (s.image Prod.fst ×ˢ s.image Prod.snd) fun p m => h p fun n => m (Finset.subset_product n))
    (sum_mem (t := s.image Prod.fst) fun i _ => (c.row i).sub_sum (s.image Prod.snd) fun k m => h _ (by grind))

theorem adicSum_comm {f : ι → κ → Ser F} (c : Converges (uncurry f)) : ∑ₜ i, ∑ₜ k, f i k = ∑ₜ k, ∑ₜ i, f i k :=
  c.rows.2.trans ((c.comp Prod.swap_injective).rows.2.trans (adicSum_equiv (.prodComm ..) _)).symm

theorem Converges.mul {f' : κ → Ser F} (c : Converges f) (d : Converges f') : Converges fun p : ι × κ => f p.1 * f' p.2 :=
  .of_finset (fun _ => mul_mem (c.series _) (d.series _)) fun a => by
    obtain ⟨⟨u, p⟩, v, q⟩ := And.intro c.exists_val d.exists_val
    obtain ⟨⟨s, h⟩, r, k⟩ := And.intro (c.exists_finset (a - v)) (d.exists_finset (a - u))
    exact ⟨s ×ˢ r, fun x m => (not_and_or.1 (Finset.mem_product.not.1 m)).elim (fun m => Val.mul_le (h _ m) (q _)) fun m => Val.mul_le (p _) (k _ m)⟩

theorem adicSum_mul_adicSum {f' : κ → Ser F} (c : Converges f) (d : Converges f') : adicSum f * adicSum f' = ∑ₜ p : ι × κ, f p.1 * f' p.2 := by
  rw [← (c.mul d).rows.2, adicSum_mul c adicSum_mem_series]; simp only [mul_adicSum d (c.series _)]

theorem Converges.cauchy {f f' : ℕ → Ser F} (c : Converges f) (d : Converges f') : (Converges fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * f' p.2) ∧
    ∑ₜ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * f' p.2 = adicSum f * adicSum f' :=
  adicSum_mul_adicSum c d ▸ (c.mul d).group (fun p => p.1 + p.2) _ (by simp)

variable {A : Type*} [Ring A]

structure IsSubstitutable (φ : A →+* Ser F) (s : ℤ → Ser F) : Prop where
  bounded : ∃ a, ∀ x, φ x ∈ Val a
  series (n) : s n ∈ series F
  zero : s 0 = 1
  add (m n) : s (m + n) = s m * s n
  commute (n x) : Commute (s n) (φ x)
  small (a : ℝ) : ∀ᶠ n in atTop, s n ∈ Val a

namespace IsSubstitutable
variable {φ : A →+* Ser F} {s : ℤ → Ser F} (e : IsSubstitutable φ s)
include e

theorem converges (P : LaurentSeries A) : Converges fun n => φ (P.coeff n) * s n := by
  obtain ⟨b, h⟩ := e.bounded
  refine ⟨fun n => mul_mem (Val.series (h _)) (e.series n), fun a => ?_⟩
  rw [Int.cofinite_eq, eventually_sup]
  exact ⟨(eventually_lt_atBot P.order).mono fun n l => by simp [Formal.mem_order P n l], (e.small (a - b)).mono fun n m => Val.mul_le (h _) m⟩

theorem sum_single (m : ℤ) (x : A) : ∑ₜ n, φ ((HahnSeries.single m x).coeff n) * s n = φ x * s m := by
  rw [adicSum_eq_single m ((e.converges _).series m) (by simp +contextual)]; simp

def hom : LaurentSeries A →+* Ser F where
  toFun P := ∑ₜ n, φ (P.coeff n) * s n
  map_zero' := by simp
  map_one' := (e.sum_single 0 1).trans (by simp [e.zero])
  map_add' P Q := by simp [add_mul, adicSum_add (e.converges P) (e.converges Q)]
  map_mul' P Q := by
    let σ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2, p.1 - p.2), fun p => (p.1 + p.2, p.1), fun _ => by simp, fun _ => by simp⟩
    have c := (e.converges P).mul (e.converges Q)
    rw [adicSum_mul_adicSum (e.converges P) (e.converges Q), ← adicSum_equiv σ, ← (c.comp σ.injective).rows.2]
    refine congrArg _ (funext fun n => ?_)
    rw [adicSum_eq_sum (.Icc P.order (n - Q.order)) fun i => c.series (σ (n, i)), Formal.coeff_mul (Formal.mem_order P) (Formal.mem_order Q)]
    · simp [σ, Finset.sum_mul, (e.commute ..).mul_mul_mul_comm, ← e.add]
    · intro i m
      obtain l | l : i < P.order ∨ n - i < Q.order := by grind
      all_goals simp [σ, Formal.mem_order _ _ l]

theorem hom_apply (P) : e.hom P = ∑ₜ n, φ (P.coeff n) * s n := rfl
@[simp] theorem hom_single (n : ℤ) (x : A) : e.hom (HahnSeries.single n x) = φ x * s n := e.sum_single n x

end IsSubstitutable
end GaussianFoundations.Laurent.Ser
