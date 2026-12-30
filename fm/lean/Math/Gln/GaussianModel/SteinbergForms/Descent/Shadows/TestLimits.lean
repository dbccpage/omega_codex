import Gln.GaussianModel.SteinbergForms.Descent.Shadows.NearlyNaturalTests
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Uniqueness

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Maass Real Finset Filter Topology Shadow

variable {I Λ : Type} [DecidableEq I] [Fintype I] [DecidableEq Λ] {J S₀ : Finset I} {ε : ℝ}

namespace CoinSiteAssignment
variable {Ω : Lin} [Tensor Ω] (C : CoinSiteAssignment Ω I) (w : Weight I)

open Classical in
def rank (θ : ℝ) (G : Cx Ω (Finset I)) : ℝ :=
  if h : ∀ m, ∃ D : Datum Ω I I, D.Nice C w θ univ ∅ m ∧ G.In fun _ => On D.Zᶜ then limUnder (hyperfilter ℕ) fun m => (h m).choose.h univ 0 ∅ 0 G else 0

def χ (θ : ℝ) (G : Cx Ω (Finset I)) : ℝ := ∑ᶠ i : ℕ, (-1) ^ i * C.rank w (θ + (-1 - i : ℤ) * π) G

def mass (G : Cx Ω (Finset I)) : ℝ := (∫ θ, C.rank w θ G) / 2

omit [DecidableEq I] in
theorem sum_h_le (G : Cx Ω (Finset I)) (S) (F : Finset ℤ) : ∑ n ∈ F, G.h n S ≤ C.size G := by
  refine le_trans ?_ (single_le_sum (fun S _ => div_nonneg (G.size_nonneg S) (C.unit_pos S).le) (mem_univ S))
  refine le_trans ?_ (le_div_self (G.size_nonneg S) (C.unit_pos S) (prod_le_one₀ (fun k _ => (C.μ_pos k).le) fun k _ => C.μ_le k))
  rw [Cx.size, ← tsum_eq_finsum (L := .unconditional _) (G.finite_h S)]
  exact (summable_of_hasFiniteSupport (G.finite_h S)).sum_le_tsum _ fun _ _ => Cx.h_nonneg ..

end CoinSiteAssignment

namespace Shadow

section
variable {Ω : Lin} [Tensor Ω] {G : Cx Ω (Finset I)}

omit [DecidableEq I] in
theorem exists_sites (G : Cx Ω (Finset I)) : ∃ R : Set Site, R.Countable ∧ ∀ {Z}, Disjoint Z R → G.In fun _ => On Zᶜ :=
  let ⟨R, r, o⟩ := exists_on_family fun p : ℤ × Finset I => G.sub p.1 p.2; ⟨R, r, fun d n S => On.compl (o (n, S)) d⟩

omit [Fintype I] in
theorem exists_sum {P} (g : G.In P) (F : Finset ℤ) : ∃ E : Cx Ω (Finset I), E.In P ∧ (∀ n S, E.h n S ≤ ∑ m ∈ F, G.h (n + m) S) ∧
    ∀ {Λ} (K : Kernel Ω I Λ) j n S, ((value K E).twist j).h n S = ∑ m ∈ F, ((value K G).twist j).h (n + m) S := by
  induction F using Finset.induction with
  | empty => exact ⟨_, .zero, by simp, fun K j n S => h_value_eq_zero j n (by simp)⟩
  | insert m F f ih =>
    obtain ⟨E, e, a, b⟩ := ih
    refine ⟨_, (g.shift (m - 1)).cone e (.zero _ _), fun n S => ?_, fun K j n S => ?_⟩
    · grw [Cx.Hom.h_cone_le, a, sum_insert f, add_comm, Cx.h_shift, add_add_sub_cancel]
    have z n : ((onMap K (.zero (G.shift (m - 1)) E)).twist j).rank n S = 0 := excess_eq_zero₂.2 (Lin.Sub.map_le_iff.2 fun x _ => by simp [onMap_zero K x])
    rw [h_value_cone, z, z, b, h_value_shift, sum_insert f, add_add_sub_cancel]; ring

end

section
variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {C : ∀ i, CoinSiteAssignment (Ω i) I} {w : ℕ → Weight I} {θ : ℕ → ℝ} {D : ∀ i, Datum (Ω i) I Λ} {c : ℕ → NNReal}
  {j : ℕ → Λ → ℤ} {𝒰 : Ultrafilter ℕ} {P : ∀ i, Class (Ω i)}

omit [Fintype I] in
theorem Approx.valid (h : Approx C w θ D c J j S₀) (f : 𝒰 ≤ (atTop : Filter ℕ)) (u) (p : ∀ i k, Movable ((C i).sites k) (P i))
    (o : ∀ i, P i ≤ On (D i).Zᶜ) : Valid ⟨𝒰, fun i => (C i).within (P i), u⟩ C D c J S₀ j :=
  ⟨f, fun i => ⟨_, p i, rfl⟩, h.μ_eq, h.sound, h.natural, fun i _ _ _ _ x => o i x.2, h.window.imp fun _ w => f w, h.disjoint⟩

omit [Fintype I] in
theorem Approx.movable (h : Approx C w θ D c J j S₀) (i A) : Movable A (On (D i).Zᶜ : Class (Ω i)) := let ⟨_, s⟩ := h.sound; .off (s i).countable

end

abbrev Obj.const {Ω : Lin} [Tensor Ω] {𝒰 P} {G : Cx Ω (Finset I)} (g : ∀ i : ℕ, G.In (P i)) : Obj (Ω := fun _ => Ω) ⟨𝒰, P, 1⟩ :=
  ⟨fun _ => G, g, ∑ S, G.size S, .of_forall fun _ _ S => by simpa using Cx.h_le_size.trans (single_le_sum (fun S _ => G.size_nonneg S) (mem_univ S))⟩

theorem exists_near {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {C : CoinSiteAssignment Ω I} {w : Weight I} {G : Cx Ω (Finset I)} (s : w.IsStable) (g : G.In C.cls)
    (θ) (i : ℕ) (u : ℝ) (e : 0 < ε) : ∃ m ≥ i, ∃ D : Datum Ω I I, D.Nice C w θ univ ∅ m ∧ (G.In fun _ => On D.Zᶜ) ∧
      dist (u * D.h univ 0 ∅ 0 G) (u * C.rank w θ G) < ε := by
  obtain ⟨R, r, o⟩ := exists_sites G
  have ex m : ∃ D : Datum Ω I I, D.Nice C w θ univ ∅ m ∧ G.In fun _ => On D.Zᶜ :=
    (exists_nice C s θ (by simp) (by simp) r m).imp fun _ => .imp_right o
  have a := approx_of_nice (fun m => (ex m).choose_spec.1) tendsto_id (fun _ => rfl) (fun _ => s)
    ((Finite.exists_le fun S => (w S).1).imp fun _ h _ => h) (by simp)
  have t := (a.valid Nat.hyperfilter_le_atTop 1 (fun i _ => a.movable i _) fun _ => le_rfl).good.tame 0
    (.const fun m n S => ⟨g n S, (ex m).choose_spec.2 n S⟩)
  replace t : Tendsto (fun m => (ex m).choose.h univ 0 ∅ 0 G) (hyperfilter ℕ) (𝓝 (C.rank w θ G)) := by
    rw [CoinSiteAssignment.rank, dite_eq_left ex]; exact tendsto_nhds_limUnder ⟨_, t.congr fun _ => by simp [Datum.h]⟩
  obtain ⟨m, x, y⟩ := ((Metric.tendsto_nhds.1 (t.const_mul u) ε e).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop i))).exists
  exact ⟨m, y, _, (ex m).choose_spec.1, (ex m).choose_spec.2, x⟩

theorem Approx.tendsto_rank {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] {C : ∀ i, CoinSiteAssignment (Ω i) I} {w θ c j}
    {D : ∀ i, Datum (Ω i) I Λ} {X} (h : Approx C w θ D c J j S₀) (v : Valid X C D c J S₀ j) (n : ℤ) (E : Obj X) :
    Tendsto (fun i => X.u i * (C i).rank (w i) (θ i + n * π) (E.cx i)) X.𝒰 (𝓝 ((probe X D c J S₀ j).h n E)) := by
  choose P p e using v.classes
  have g i : (E.cx i).In ((C i).within (P i)) := e i ▸ E.isIn i
  choose m large D' nice off near using fun i => exists_near (h.stable i) (fun n S => (g i n S).1) (θ i + n * π) i (X.u i) (i.one_div_pos_of_nat (α := ℝ))
  have a := approx_of_nice nice (tendsto_atTop_mono large tendsto_id) h.μ_eq h.stable h.bounded (by simp)
  have mov i k := (h.movable i ((C i).sites k)).inf (a.movable i _)
  have v' := a.valid v.free X.u mov fun _ _ _ _ => And.right
  let F : Obj ⟨X.𝒰, fun i => (C i).within (On (D i).Zᶜ ⊓ On (D' i).Zᶜ), X.u⟩ :=
    ⟨E.cx, fun i n S => ⟨(g i n S).1, v.off i S (E.isIn i n S), off i n S⟩, E.bounded⟩
  have same := v'.unique (o := -n) (h.valid v.free X.u mov fun _ _ _ _ => And.left) (subset_univ _) (by simp)
    (fun S => (((a.table S).shift (-n)).add (h.table S).neg).congr fun i k => by push_cast; ring_nf) n F
  rw [add_neg_cancel] at same
  refine (same ▸ v'.good.tame 0 F).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left v.free))
  simpa only [Pi.one_apply, Pi.zero_apply, one_mul, Datum.h, F] using (near i).le

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {C : CoinSiteAssignment Ω I} {w : Weight I} {θ : ℝ} {D : ℕ → Datum Ω I Λ} {c : ℕ → NNReal} {j : ℕ → Λ → ℤ}
  {G : Cx Ω (Finset I)}

variable (C w θ) in
abbrev Steady (D : ℕ → Datum Ω I Λ) := Approx (fun _ => C) (fun _ => w) (fun _ => θ) D

variable (C) in
theorem exists_steady (s : w.IsStable) (θ : ℝ) (d : Disjoint S₀ J) (z : ∀ S, S \ J ≠ S₀ → (w S).1 = 0) {R : Set Site} (r : R.Countable) :
    ∃ D : ℕ → Datum Ω I I, Steady C w θ D 1 J 0 S₀ ∧ ∀ i, Disjoint (D i).Z R := by
  choose D n o using exists_nice C s θ d z r
  exact ⟨D, approx_of_nice n tendsto_id (fun _ => rfl) (fun _ => s) ((Finite.exists_le fun S => (w S).1).imp fun _ h _ => h) d, o⟩

theorem Steady.tendsto (h : Steady C w θ D c J j S₀) (g : G.In C.cls) (o : ∀ i, G.In fun _ => On (D i).Zᶜ) (n : ℤ) :
    Tendsto (fun i => c i * (D i).h J (j i) S₀ n G) atTop (𝓝 (C.rank w (θ + n * π) G)) := (tendsto_iff_ultrafilter ..).2 fun 𝒰 f => by
  have v := h.valid f 1 (fun i _ => h.movable i _) fun _ => le_rfl
  have g i : G.In (C.within (On (D i).Zᶜ)) := fun n S => ⟨g n S, o i n S⟩
  have e : _ = C.rank w (θ + n * π) G := tendsto_nhds_unique (h.tendsto_rank v n (.const g)) (by simp)
  simpa [e, Datum.h] using v.good.tame n (.const g)

end

theorem Approx.uniform {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] {C : ∀ i, CoinSiteAssignment (Ω i) I} {w θ c j}
    {D : ∀ i, Datum (Ω i) I Λ} (h : Approx C w θ D c J j S₀) (e : 0 < ε) : ∀ᶠ i in atTop, ∀ G : Cx (Ω i) (Finset I), G.In ((C i).within (On (D i).Zᶜ)) →
    ∀ F : Finset ℤ, ∑ n ∈ F, |c i * (D i).h J (j i) S₀ n G - (C i).rank (w i) (θ i + n * π) G| ≤ ε * (C i).size G := by
  let err i (n : ℤ) G := c i * (D i).h J (j i) S₀ n G - (C i).rank (w i) (θ i + n * π) G
  have one : ∀ᶠ i in atTop, ∀ G : Cx (Ω i) (Finset I), G.In ((C i).within (On (D i).Zᶜ)) → (∀ n S, ε / 2 * G.h n S ≤ |err i 0 G|) → err i 0 G = 0 := by
    refine mem_iff_ultrafilter.2 fun 𝒰 f => by_contra fun no => ?_
    have (i : ℕ) : Nonempty {G : Cx (Ω i) (Finset I) // G.In ((C i).within (On (D i).Zᶜ))} := ⟨_, .zero⟩
    obtain ⟨G, bad⟩ := (Filter.skolem (P := fun i (G : {G : Cx (Ω i) (Finset I) // G.In ((C i).within (On (D i).Zᶜ))}) =>
      (∀ n S, ε / 2 * G.1.h n S ≤ |err i 0 G|) ∧ err i 0 G ≠ 0)).1 ((Ultrafilter.eventually_not.2 no).mono fun i x => by
        push Not at x; exact let ⟨G, g, x⟩ := x; ⟨⟨G, g⟩, x⟩)
    have v := h.valid f (fun i => ‖err i 0 (G i)‖₊⁻¹) (fun i _ => h.movable i _) fun _ => le_rfl
    have t E := ((v.good.tame 0 E).sub (h.tendsto_rank v 0 E)).abs
    refine zero_ne_one' ℝ (Eq.trans (by simp) (tendsto_nhds_unique_of_eventuallyEq (t ⟨fun i => G i, fun i => (G i).2, 2 / ε, bad.mono fun i b n S => ?_⟩)
      tendsto_const_nhds (bad.mono fun i b => Eq.trans ?_ (inv_mul_cancel₀ (abs_ne_zero.2 b.2)))))
    · have := abs_pos.2 b.2
      simp only [NNReal.coe_inv, coe_nnnorm, Real.norm_eq_abs]; field_simp; linarith [b.1 n S]
    · conv_rhs => rw [← abs_abs (err ..), ← abs_inv, abs_abs, ← abs_mul]
      refine congrArg _ ?_
      simp only [NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm, Real.norm_eq_abs]; generalize |err i 0 (G i)| = x; simp only [err, Datum.h]; ring
  filter_upwards [one] with i one G g F
  have half F : |∑ n ∈ F, err i n G| ≤ ε / 2 * (C i).size G := by
    obtain ⟨E, m, a, b⟩ := exists_sum g F
    obtain ⟨R, r, o⟩ := exists_sites G
    obtain ⟨R', r', o'⟩ := exists_sites E
    obtain ⟨D', s, d⟩ := exists_steady (J := univ) (S₀ := ∅) (C i) (h.stable i) (θ i) (by simp) (by simp) (r.union r')
    have add := tendsto_nhds_unique (s.tendsto (fun n S => (m n S).1) (fun i => o' (Set.disjoint_union_right.1 (d i)).2) 0) <|
      (tendsto_finsetSum F fun n _ => s.tendsto (fun n S => (g n S).1) (fun i => o (Set.disjoint_union_right.1 (d i)).1) n).congr (by simp [Datum.h, b])
    rw [show ∑ n ∈ F, err i n G = err i 0 E by simp only [err, add, Datum.h, b, zero_add, sum_sub_distrib, mul_sum]]
    refine le_of_not_gt fun l => l.not_ge ?_
    have := (C i).size_nonneg G
    rw [one E m fun n S => by grw [← l, a, ← (C i).sum_h_le G S (F.map (addLeftEmbedding n))]; simp, abs_zero]; positivity
  have : ∑ n ∈ F, |err i n G| = ∑ n ∈ F with 0 ≤ err i n G, err i n G - ∑ n ∈ F with err i n G < 0, err i n G := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by grind
  exact this.trans_le (by grw [le_abs_self (_ - _), abs_sub, half, half]; linarith)

end Shadow
end SteinbergForms.Descent
