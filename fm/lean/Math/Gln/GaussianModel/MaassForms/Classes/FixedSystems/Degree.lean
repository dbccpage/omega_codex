import Gln.GaussianModel.MaassForms.Classes.FixedSystems.Fixed
import Gln.GaussianModel.MaassForms.Classes.Variety
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

namespace Products
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] (𝓥 : Products Ω ι)
  {X Y : ∀ n, Sys (Ω n)} {N A : ∀ n, (Ω n).Sub Unit} {a : ι → ℝ} {k : I → ℕ}

def height (X : ∀ n, Sys (Ω n)) (i : ι) (n : I) : ℝ := ((𝓥.term n).var i).degree (X n) / 𝓥.unit n

structure Bounded (X : ∀ n, Sys (Ω n)) : Prop where
  fixed : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Fixed (X n)
  le (i) : ∃ C, ∀ᶠ n in 𝓥.𝒰, 𝓥.height X i n ≤ C

variable {𝓥}

theorem rational_iff_moves (o : 𝓥.out.Over fun n => sys (N n) (A n)) :
    (𝓥.out.Rational (fun n => sys (N n) (A n)) ∧ ∀ i, 𝓥.out.deg (fun n => sys (N n) (A n)) i ≤ a i) ↔ ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓥.𝒰,
      ∃ B, ((𝓥.term n).var i).Subbundle₃ B ∧ dist B (N n ⊓ A n) ≤ ε * exc (N n) (A n) ∧ (𝓥.term n).ht i B ≤ (a i + ε) * 𝓥.unit n * exc (N n) (A n) := by
  refine (Varieties.rational_iff_moves o).trans (forall₃_congr fun i ε _ => eventually_congr (o.mono fun n o => ?_))
  have v := (𝓥.term n).isVar i
  obtain ⟨c, f, -⟩ := Sys.over_sys.1 o
  have m := (𝓥.term n).field.inf ((𝓥.term n).const_le c) f
  refine ⟨fun ⟨B, b, d, h⟩ => ?_, fun ⟨B, b, d, h⟩ => ?_⟩
  · obtain ⟨B, f, rfl⟩ := v.surjective B
    exact ⟨B, (v.bdl_iff f).1 b, (((𝓥.term n).height i).emb.dist_eq f m).ge.trans d, (v.ht_eq f).ge.trans h⟩
  · have f : (𝓥.term n).field B := (𝓥.term n).var_field i ▸ b.1
    exact ⟨_, (v.bdl_iff f).2 b, (((𝓥.term n).height i).emb.dist_eq f m).le.trans d, (v.ht_eq f).le.trans h⟩

@[simp] theorem height_one (i) : 𝓥.height 1 i = fun _ => 0 := by ext; simp [height]

theorem height_mul {n} (x : (𝓥.term n).Fixed (X n)) (y : (𝓥.term n).Fixed (Y n)) (i) : 𝓥.height (X * Y) i n = 𝓥.height X i n + 𝓥.height Y i n := by
  simp [height, Product.degree_mul x y, add_div]

theorem height_pows {n} (x : (𝓥.term n).Fixed (X n)) (p : 0 < k n) (i) : (𝓥.scale k).height (fun n => X n ^ k n) i n = 𝓥.height X i n := by
  change ((𝓥.term n).var i).degree (X n ^ k n) / (𝓥.unit n * max (k n : ℝ) 1) = _ / _
  rw [Product.degree_pow x, max_eq_left (Nat.one_le_cast.2 p)]; field_simp

namespace Bounded

theorem tendsto (x : 𝓥.Bounded X) (i) : Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 (𝓥.out.lim (𝓥.height X i))) :=
  let ⟨_, l⟩ := x.le i
  𝓥.out.tendsto_lim ((x.fixed.mono fun n x => div_nonneg (x.degree_nonneg i) (𝓥.unit_pos n).le).and l)

theorem of_tendsto (f : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Fixed (X n)) (t : ∀ i, Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 (a i))) : 𝓥.Bounded X :=
  ⟨f, fun i => ⟨_, (t i).eventually_le_const (lt_add_one _)⟩⟩

private theorem spec (x : 𝓥.Bounded X) : 𝓥.out.Rational X ∧ ∀ i, 𝓥.out.deg X i ≤ 𝓥.out.lim (𝓥.height X i) := by
  have := rational_iff_moves (𝓥 := 𝓥) (N := fun n => (X n).source) (A := fun n => (X n).kernel) (a := fun i => 𝓥.out.lim (𝓥.height X i))
  simp only [Sys.sys_source] at this
  refine (this (x.fixed.mono fun _ x => x.over)).2 fun i ε e => ?_
  filter_upwards [x.fixed, (x.tendsto i).eventually_le_const (lt_add_of_pos_right _ e)] with n x l
  exact ⟨_, ((𝓥.term n).finiteHeight_iff₂.1 x.bdl).2 i, by simp [e], (div_le_iff₀ x.over.pos).1 ((div_le_iff₀ (𝓥.unit_pos n)).1 l)⟩

theorem rational (x : 𝓥.Bounded X) : 𝓥.out.Rational X := x.spec.1
theorem deg_le (x : 𝓥.Bounded X) (i) : 𝓥.out.deg X i ≤ 𝓥.out.lim (𝓥.height X i) := x.spec.2 i

theorem tendsto_mul (x : 𝓥.Bounded X) (y : 𝓥.Bounded Y) {i a b} (s : Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 a)) (t : Tendsto (𝓥.height Y i) 𝓥.𝒰 (𝓝 b)) :
    Tendsto (𝓥.height (X * Y) i) 𝓥.𝒰 (𝓝 (a + b)) :=
  (s.add t).congr' (by filter_upwards [x.fixed, y.fixed] with n x y using (height_mul x y i).symm)

@[simp] theorem one : 𝓥.Bounded 1 := ⟨by simp, fun _ => ⟨0, by simp⟩⟩

theorem mul (x : 𝓥.Bounded X) (y : 𝓥.Bounded Y) : 𝓥.Bounded (X * Y) :=
  of_tendsto (by filter_upwards [x.fixed, y.fixed] with n x y using x.mul y) fun i => x.tendsto_mul y (x.tendsto i) (y.tendsto i)

theorem pow (x : 𝓥.Bounded X) (m : ℕ) : 𝓥.Bounded (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem prod {α : Type*} {s : Finset α} {X : α → ∀ n, Sys (Ω n)} (x : ∀ a ∈ s, 𝓥.Bounded (X a)) : 𝓥.Bounded (∏ a ∈ s, X a) :=
  s.prod_induction X 𝓥.Bounded (fun _ _ => mul) one x

theorem pows (x : 𝓥.Bounded X) (p : ∀ n, 0 < k n) : (𝓥.scale k).Bounded fun n => X n ^ k n :=
  ⟨x.fixed.mono fun _ x => x.pow _, fun i => (x.le i).imp fun _ l => (x.fixed.and l).mono fun n h => (height_pows h.1 (p n) i).trans_le h.2⟩

end Bounded

namespace Tight

theorem bounded (x : 𝓥.Tight X) : 𝓥.Bounded X := .of_tendsto x.fixed x.tendsto
@[simp] theorem one : 𝓥.Tight 1 := ⟨by simp, by simp, by simp⟩

theorem mul (x : 𝓥.Tight X) (y : 𝓥.Tight Y) : 𝓥.Tight (X * Y) :=
  ⟨x.rational.mul y.rational, (x.bounded.mul y.bounded).fixed, fun i =>
    Varieties.deg_mul x.rational y.rational i ▸ x.bounded.tendsto_mul y.bounded (x.tendsto i) (y.tendsto i)⟩

theorem pow (x : 𝓥.Tight X) (m : ℕ) : 𝓥.Tight (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem slow (x : 𝓥.Tight X) : ∀ᶠ k in 𝓥.out.slow, (𝓥.scale k).Tight fun n => X n ^ k n := by
  filter_upwards [slow_pos, x.rational.slow] with k p e
  exact ⟨e.rational, (x.bounded.pows p).fixed, fun i => by
    rw [out_scale, e.deg_eq]; exact (x.tendsto i).congr' (x.fixed.mono fun n x => (height_pows x (p n) i).symm)⟩

end Tight
end Products

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X Y : Sys Ω}

theorem Fixed.bounded (x : V.Fixed X) : V.products.Bounded fun _ => X :=
  ⟨.of_forall fun _ => x, fun i => ⟨(V.var i).degree X / 1, .of_forall fun _ => le_rfl⟩⟩

private theorem of_rational (x : V.family.Rational fun _ => X) (i) :
    (V.var i).Subbundle₃ (X.source ⊓ X.kernel) ∧ V.ht i (X.source ⊓ X.kernel) ≤ V.family.deg (fun _ => X) i * X.rank := by
  have h := Products.rational_iff_moves (𝓥 := V.products) (N := fun _ => X.source) (A := fun _ => X.kernel) (a := V.family.deg fun _ => X)
  simp only [Sys.sys_source] at h
  have r := X.rank_le_size.trans X.size_le_one
  have (δ : ℝ) (d : 0 < δ) : (V.var i).Subbundle₃ (X.source ⊓ X.kernel) ∧ V.ht i (X.source ⊓ X.kernel) ≤ V.family.deg (fun _ => X) i * X.rank + δ := by
    refine ((V.var i).isClosed_ht_le _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
    obtain ⟨η, p, l⟩ := exists_between (lt_min e d)
    obtain ⟨_, B, b, c, m⟩ := ((h x.over).1 ⟨x, fun _ => le_rfl⟩ i η p).exists
    have s := lt_min_iff.1 ((mul_le_of_le_one_right p.le r).trans_lt l)
    exact ⟨B, ⟨b, m.trans (by change _ * 1 * X.rank ≤ _; linarith [s.2])⟩, dist_comm B _ ▸ c.trans_lt s.1⟩
  exact ⟨(this 1 one_pos).1, le_of_forall_pos_le_add fun δ d => (this δ d).2⟩

theorem Fixed.rational (x : V.Fixed X) : V.family.Rational fun _ => X := x.bounded.rational

theorem fixed_iff_rational : V.Fixed X ↔ V.family.Rational fun _ => X := ⟨Fixed.rational, fun x =>
  let ⟨_, o⟩ := x.over.exists
  ⟨o, V.finiteHeight_iff₂.2 ⟨V.field.inf (V.const_le o.source) o.kernel, fun i => (of_rational x i).1⟩⟩⟩

@[simp] theorem height_products (X : Sys Ω) (i) : V.products.height (fun _ => X) i = fun _ => (V.var i).degree X :=
  funext fun _ => div_one ((V.var i).degree X)

theorem Fixed.deg_eq (x : V.Fixed X) (i) : V.family.deg (fun _ => X) i = (V.var i).degree X := by
  refine le_antisymm (by simpa using x.bounded.deg_le i) ?_
  rw [Curve.Var.degree, div_le_iff₀ x.over.pos]; exact (of_rational x.rational i).2

theorem Fixed.tight (x : V.Fixed X) : V.products.Tight fun _ => X :=
  ⟨x.rational, x.bounded.fixed, fun i => show Tendsto (V.products.height (fun _ => X) i) _ _ by rw [height_products, x.deg_eq]; exact tendsto_const_nhds⟩

theorem degree_cls (x : V.Fixed X) (i) : V.family.degree i (V.cls X) = (V.var i).degree X :=
  have : Nonempty ι := ⟨i⟩; (Varieties.degree_cls x.rational i).trans (x.deg_eq i)

@[simp] theorem cls_one : V.cls 1 = 0 := Varieties.cls_one
theorem cls_mul (x : V.Fixed X) (y : V.Fixed Y) : V.cls (X * Y) = V.cls X + V.cls Y := Varieties.cls_mul x.rational y.rational
theorem cls_pow (x : V.Fixed X) (m : ℕ) : V.cls (X ^ m) = (m : ℝ) • V.cls X := Varieties.cls_pow x.rational m

theorem cls_prod {α : Type*} {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, V.Fixed (X a)) : V.cls (∏ a ∈ s, X a) = ∑ a ∈ s, V.cls (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => rw [Finset.forall_mem_cons] at x; rw [Finset.prod_cons, Finset.sum_cons, cls_mul x.1 (.prod x.2), h x.2]

theorem cls_mix {α : Type} [Fintype α] {p : α → ℝ} {Z : α → Sys Ω} (h : X.IsMix V.const p Z) (r : 0 < X.rank) (z : ∀ a, V.Fixed (Z a)) :
    V.cls X = ∑ a, p a • V.cls (Z a) := Varieties.cls_mix (fun a => (z a).rational) (.of_forall fun _ => h) tendsto_const_nhds

theorem Fixed.exists_smul (x : V.Fixed X) {t : ℝ} (h : 0 ≤ t) :
    ∃ Y, V.Fixed Y ∧ V.cls Y = t • V.cls X ∧ ∀ F, V.const ≤ F → X.Over V.const F → Y.Over V.const F := by
  obtain ⟨m, l⟩ := exists_nat_gt t
  obtain ⟨Y, y, e, -⟩ := x.exists_rpow h l
  refine ⟨Y, y, ?_, fun F l o => e.over l fun _ => o.pow _⟩
  rw [cls_mix e y.over.pos fun _ => x.pow _]; simp [cls_pow x, smul_smul, div_mul_cancel₀ _ (h.trans_lt l).ne']

end Product
end Maass
