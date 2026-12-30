import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Reduction (Reduces Keeps)

variable {τ : Scale} {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {s t θ v ε : ℝ} {x y : τ → Qbar} {c : Qbar} {T : τ → Qbar[X] → Qbar[X]}

theorem redMod_sup {A B : K.Sub Unit} (i : Indep A B) : redMod θ (A ⊔ B) = redMod θ A ⊔ redMod θ B := by
  rw [← fibMod_lat, lat_sup (ValuedField.red.map_sup_of_indep i), fibMod_sup (by simp)]; simp

variable (τ K p) in
structure Polys extends Acts (Width.N τ) Adm K where
  sites : Set Site
  countable : sites.Countable
  on {a} : Entries Adm a → On sites (act a).graph
  abs : AbsoluteValue Qbar ℝ
  ultra : IsNonarchimedean abs
  abs_emb (x : Fld) : abs (datum.emb x) = p.abv x
  integral {a} {t : ℝ} : Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ u v, abs (a i u v) ≤ (p : ℝ) ^ (-(t * τ.N i))) →
    (ValuedField.sub (act a).graph).relImage (ball 0) ≤ ball t

namespace Polys
variable (𝒜 : Polys τ K p)

theorem abs_gen : 𝒜.abs (intEmb p.gen) = (p : ℝ)⁻¹ := (𝒜.abs_emb _).trans p.norm_gen

structure Order (t : ℝ) (x : τ → Qbar) : Prop where
  adm : Adm x
  le : ∀ᶠ i in τ.𝒰, 𝒜.abs (x i) ≤ (p : ℝ) ^ (-(t * τ.N i))

instance : SumClosed (𝒜.Order t) where
  congr h e := ⟨SumClosed.congr h.1 e, (h.2.and e).mono fun _ h => h.2 ▸ h.1⟩
  neg h := ⟨SumClosed.neg h.1, by simpa using h.2⟩
  long_sum {ι s f} k h := by
    refine ⟨SumClosed.long_sum k fun x m => (h x m).1, (τ.𝒰.em fun i => (s i).Nonempty).elim (fun n => ?_) fun n => n.mono fun i n => ?_⟩
    · obtain ⟨x, m⟩ := (n.mono fun i n => have ⟨u, m, l⟩ := 𝒜.ultra.finset_image_add_of_nonempty (f i) n
        show ∃ x, (∃ u ∈ s i, f i u = x) ∧ 𝒜.abs (∑ u ∈ s i, f i u) ≤ 𝒜.abs x from ⟨_, ⟨u, m, rfl⟩, l⟩).choice
      exact (m.and (h x (m.mono fun _ => And.left)).2).mono fun _ h => h.1.2.trans h.2
    · rw [Finset.not_nonempty_iff_eq_empty.1 n, Finset.sum_empty, map_zero]; positivity

instance : PolyClosed (𝒜.Order 0) where
  one := ⟨RingClosed.one, by simp⟩
  mul h k := ⟨RingClosed.mul h.1 k.1, (h.2.and k.2).mono fun i h => by simp at h ⊢; grw [h.1, h.2]; simp⟩
  choose s k := ⟨.choose s k, .of_forall fun _ => by simpa using 𝒜.ultra.apply_natCast_le_one (by simp) (by simp)⟩

theorem powers {q : Fld} (h : p.abv q ≤ 1) : Powers (𝒜.Order 0) (datum.emb q) :=
  fun _ s => ⟨Powers.adm _ s, .of_forall fun _ => by simpa [𝒜.abs_emb] using pow_le_one₀ (by simp) h⟩

theorem distinct {a b : Fld} (h : p.abv (a - b) = 1) : Distinct (𝒜.Order 0) (datum.emb a) (datum.emb b) :=
  ⟨fun e => by simp [datum.emb.injective e] at h, by simpa using 𝒜.powers (q := (a - b)⁻¹) (by simp [h])⟩

theorem act_ball {a} (h : Entries (𝒜.Order t) a) : (𝒜.act a).act (ball 0) ≤ ball t := by
  rw [act_eq_relImage]
  refine 𝒜.integral (h.mono fun _ => Order.adm) (by_contra fun n => ?_)
  obtain ⟨x, m⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i n =>
    show ∃ x, (∃ u v, a i u v = x) ∧ ¬𝒜.abs x ≤ (p : ℝ) ^ (-(t * τ.N i)) by grind).choice
  obtain ⟨i, k⟩ := (m.and (h (m.mono fun _ => And.left)).2).exists
  exact k.1.2 k.2

theorem oper_unit {R Q L} (ℬ : Acts (τ := τ) Q R L) : ℬ.oper Unit Unit T = ℬ.act (Space.part (.monomials Q Unit) (.monomials Q Unit) (operMatrix _ _ T) () ()) := by
  ext x; rw [Acts.oper, Acts.op_apply]; simp

theorem oper_ball (h : ∀ j : τ → ℕ, Short j → Coeffs (𝒜.Order t) fun i => T i (X ^ j i)) : (𝒜.oper Unit Unit T).act (ball s) ≤ ball (s + t) := by
  have e : Entries (𝒜.Order t) (operMatrix (fun i => Nat.card Unit * τ.N i) (fun i => Nat.card Unit * τ.N i) T) :=
    .of_nat (fun i u v => (T i (X ^ v)).coeff u) fun u v _ l => h v ⟨1, l.mono fun _ l => by simpa using l.le⟩ u
  rw [ValuedField.act_ball, ← twist_ball, twist_le_twist_iff]
  rw [oper_unit]; exact 𝒜.act_ball (e.part ..)

theorem on_oper (h : IsOper Adm T) : (On 𝒜.sites).HasMap (𝒜.oper Unit Unit T) := 𝒜.hasMap_op _ _ fun _ _ => 𝒜.on (h.block.part ..)

theorem stable {A : K.Sub Unit} (h : On 𝒜.sitesᶜ A) : 𝒜.Stable A := fun _ e _ => mem_of_rk_tens (Tensor.rk_tens (𝒜.on e) h)

theorem kernel_eq_ker {R Q L} [PolyClosed R] [Ranked L] [Width.Linear (τ := τ) Q] (ℬ : Acts Q R L) : ℬ.kernel Unit 1 c ε = (ℬ.jet Unit c ε).ker := by
  rw [Acts.kernel, ℬ.polys_eq_top (by simp), top_inf_eq]

theorem on_kernel (c ε) : On 𝒜.sites (𝒜.kernel Unit 1 c ε) := by
  rw [kernel_eq_ker]; exact (𝒜.on_oper (.jet (.adm c) _)).preimage (Class.bot _)

variable (θ) in
def reduce (f : K.Map Unit Unit) : (K.Red θ).Map Unit Unit := Classical.epsilon fun g : (K.Red θ).Map Unit Unit => Reduces (redMod θ).toSpec f g

theorem reduce_eq {f : K.Map Unit Unit} {g : (K.Red θ).Map Unit Unit} (h : Reduces (redMod θ).toSpec f g) : reduce θ f = g :=
  DFunLike.coe_injective ((Classical.epsilon_spec (p := fun g : (K.Red θ).Map Unit Unit => Reduces _ f g) ⟨g, h⟩).unique h)

theorem reduces_act {a} (h : Entries (𝒜.Order 0) a) : Reduces (redMod θ).toSpec (𝒜.act a) (reduce θ (𝒜.act a)) := by
  have k : Keeps (redMod θ).toSpec .fst (𝒜.act a).graph := by
    have e : (lat (𝒜.act a).graph).map .fst = ball 0 := le_antisymm (map_le_ball _ (by simp)) fun x m =>
      ⟨Sum.elim x (ValuedField.sub.onMap (𝒜.act a) x), ⟨by simpa [Lin.Sub.Rel] using! (Lin.Map.rel_graph (f := ValuedField.sub.onMap (𝒜.act a)) (x := x)).2 rfl,
        mem_ball_iff.2 (Sum.rec (fun _ => m) fun _ => 𝒜.act_ball h ((mem_act _).2 ⟨x, m, rfl⟩))⟩, by simp⟩
    have := fibMod_map (θ := θ) .fst (lat_le_ball (𝒜.act a).graph)
    rw [e, ← lat_top, fibMod_lat, fibMod_lat] at this
    simp [Keeps, ← this]
  obtain ⟨u, r⟩ := k.reduces fun _ _ => Lin.Map.rel_graph
  rwa [reduce_eq (g := ⟨u, _, r.choose_spec.2⟩) r]

variable (θ) in
def mod : Acts (Width.N τ) (𝒜.Order 0) (K.Red θ) where
  act a := reduce θ (𝒜.act a)
  act_one := reduce_eq (by rw [𝒜.act_one]; exact .id)
  act_congr h e := by rw [𝒜.act_congr (h.mono fun _ => Order.adm) e]
  act_add h k := reduce_eq (by rw [𝒜.act_add (h.mono fun _ => Order.adm) (k.mono fun _ => Order.adm)]; exact (𝒜.reduces_act h).add (𝒜.reduces_act k))
  act_mul h k := reduce_eq (by rw [𝒜.act_mul (h.mono fun _ => Order.adm) (k.mono fun _ => Order.adm)]; exact (𝒜.reduces_act h).comp (𝒜.reduces_act k))

theorem reduces (h : IsOper (𝒜.Order 0) T) : Reduces (redMod θ).toSpec (𝒜.oper Unit Unit T) ((𝒜.mod θ).oper Unit Unit T) := by
  rw [oper_unit, oper_unit]; exact 𝒜.reduces_act (h.block.part ..)

theorem red_polys (z : 0 ≤ v) : redMod θ (𝒜.polys Unit v) = (𝒜.mod θ).polys Unit v := by
  refine (eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((𝒜.reduces (.jet .zero _)).mapsTo (X := ⊤)
    (fun x m => Lin.Map.mem_image.2 ⟨x, m, rfl⟩) x (by simp))) ?_).symm
  exact ((redMod θ).rk_eq _).trans_le ((𝒜.rk_polys_eq_min z).trans ((𝒜.mod θ).rk_polys_eq_min z).symm).le

theorem red_kernel (h : Powers (𝒜.Order 0) c) (z : 0 ≤ ε) (l : ε ≤ 1) : redMod θ (𝒜.kernel Unit 1 c ε) = (𝒜.mod θ).kernel Unit 1 c ε := by
  refine eq_of_le_of_rk_le (fun x m => ?_) (by rw [(redMod θ).rk_eq, Acts.rk_kernel _ h z l (by simp), Acts.rk_kernel _ (.adm c) z l (by simp)])
  rw [kernel_eq_ker] at m ⊢
  simpa using! (𝒜.reduces (.jet h _)).mapsTo (X := (𝒜.jet Unit c ε).ker) (fun x => Lin.Map.mem_preimage.1) x m

theorem stable_mod {A : K.Sub Unit} (h : On 𝒜.sitesᶜ A) : (𝒜.mod θ).Stable (redMod θ A) :=
  fun a e => (𝒜.reduces_act e).mapsTo (𝒜.stable h a (e.mono fun _ => Order.adm))

theorem red_sup {A : K.Sub Unit} (o : On 𝒜.sitesᶜ A) (h : Powers (𝒜.Order 0) c) (z : 0 ≤ ε) (l : ε ≤ 1) :
    redMod θ (𝒜.kernel Unit 1 c ε ⊔ A) = ((𝒜.mod θ).jet Unit c ε).preimage (redMod θ A) := by
  rw [redMod_sup ⟨_, 𝒜.on_kernel c ε, o⟩, 𝒜.red_kernel h z l]
  simpa [Acts.polys_eq_top] using ((𝒜.mod θ).polys_inf_preimage (κ := Unit) h z zero_le_one (𝒜.stable_mod o)).symm

theorem rk_sup {A : K.Sub Unit} (o : On 𝒜.sitesᶜ A) (z : 0 ≤ ε) (l : ε ≤ 1) : rk (𝒜.kernel Unit 1 c ε ⊔ A) = 1 - ε * (1 - rk A) := by
  rw [Indep.rk_sup ⟨_, 𝒜.on_kernel c ε, o⟩, Acts.rk_kernel _ (.adm c) z l (by simp), sub_sub_cancel]

theorem kills {q : Qbar} (a : 𝒜.abs q ≤ (p : ℝ)⁻¹) (z : 0 < θ) (l : θ < t) : (𝒜.mod θ).Kills fun i => q ^ (Width.N τ).len t i := by
  have o : (1 : ℝ) < p := mod_cast p.2.one_lt
  have d {s} (k : s ≤ θ) : 𝒜.Order s fun i => q ^ (Width.N τ).len t i := ⟨Powers.adm _ (Width.short_len ..), by
    filter_upwards [((Width.N τ).ratio_len (z.trans l).le).eventually_const_le (k.trans_lt l)] with i h
    grw [_root_.map_pow, a, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le o.le (neg_le_neg ((le_div_iff₀ (mod_cast τ.N_pos i)).1 h))⟩
  have e {s} (k : s ≤ θ) : Entries (𝒜.Order s) fun i => (q ^ (Width.N τ).len t i • 1 : Matrix (Fin (τ.N i)) (Fin (τ.N i)) Qbar) := fun x m =>
    (Ultrafilter.eventually_or.1 (m.mono fun i ⟨u, v, e⟩ => show _ = x i ∨ 0 = x i by by_cases h : u = v <;> [left; right] <;> simp [← e, h])).elim
      (SumClosed.congr (d k)) (SumClosed.congr SumClosed.zero)
  refine ⟨d z.le, reduce_eq (.of_rel (fun _ _ => Lin.Map.rel_graph) fun x => ?_)⟩
  refine (redMod_le_redMod_iff (A := (⊤ : K.Sub Unit).prod (⊥ : K.Sub Unit)) z).2 (fun y m => ?_) (by simp)
  obtain ⟨a, b⟩ : (fun i => y (.inl i)) ∈ (ball 0 : K.Mod Unit) ∧ (fun i => y (.inr i)) = 0 := by simpa using m
  let f := 𝒜.act fun i => q ^ (Width.N τ).len t i • 1
  have k : f.act _ ≤ _ := 𝒜.act_ball (e le_rfl)
  refine Lin.Sub.mem_sup.2 ⟨Sum.elim (fun i => y (.inl i)) (ValuedField.sub.onMap f fun i => y (.inl i)),
    by simpa [Lin.Sub.Rel] using! (Lin.Map.rel_graph (f := ValuedField.sub.onMap f) (x := fun i => y (.inl i))).2 rfl,
    Sum.elim 0 (-ValuedField.sub.onMap f fun i => y (.inl i)),
    mem_ball_iff.2 (Sum.rec (fun _ => zero_mem _) fun _ => neg_mem (k ((mem_act _).2 ⟨_, a, rfl⟩))), funext (Sum.rec (by simp) fun i => by simp [congrFun b i])⟩

end Polys
end RankTwoForms.Congruence.Rows.Block
