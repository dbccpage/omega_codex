import Gln.GaussianModel.TensorProducts.LocalCalculus.Substitution

noncomputable section
namespace GaussianTensorProducts

section
variable {P : Type} (X : Loc P) (U : P → ℝ)
theorem integ_mul_poly (η) (h : Step X := by tame) : integ (X * poly η) = integ X * poly η := by simp only [integ_apply, h.total_mul, map_mul]
theorem integral_mul_divisor (h : Step X := by tame) : integ (X * dv U) = integ X * dv U := integ_mul_poly X _ h
end

namespace Theory
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {u v U V : ι → P → ℝ} {w : ι → P → ℂ} {c : ι → ℂ} {t : ι → ℝ} {X Y Z X' Y' C : ι → Loc P} {S T : ι → Set P}

protected theorem Faint.comp (h : 𝒯.Faint w) (e : κ → ι) : (𝒯.comp e).Faint fun k => w (e k) := let ⟨_, d, l⟩ := h; ⟨_, d.comp e, fun _ => l _⟩

theorem Keeps.faint {Φ : ι → Change P} (k : 𝒯.Keeps 𝒮 Φ) (h : 𝒯.Faint w) : 𝒮.Faint fun i p => (Φ i).scalar (w i ((Φ i).place p)) :=
  let ⟨_, d, l⟩ := h; ⟨_, d, fun i _ m => ((Φ i).norm _).trans_le (l i _ (k.mem i m))⟩

namespace Tame
theorem step (a : 𝒯.Tame X) (i) : Step (X i) := by
  induction a with
  | const => exact .algebraMap _
  | dv => exact .dv _
  | cut => exact .cut _
  | faint => exact .lab _
  | dead h => exact h i
  | add _ _ a b => exact (a i).add (b i)
  | mul _ _ a b => exact (a i).mul (b i)
  | sum_finset _ _ h => exact .sum fun a m => h ⟨i, a, m⟩
theorem of_zero (h : ∀ i, Step (X i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = 0) : 𝒯.Tame X := .dead h fun i => by ext p s; simp [Loc.pull_apply, e i p p.2]
protected theorem congr (a : 𝒯.Tame X) (e : ∀ i, X i = Y i) : 𝒯.Tame Y := funext e ▸ a
theorem congr_good (a : 𝒯.Tame X) (h : ∀ i, Step (Y i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = Y i p s) : 𝒯.Tame Y :=
  (a.add (of_zero (fun i => (h i).sub (a.step i)) fun i p m s => by simp [e i p m])).congr fun _ => add_sub_cancel ..
protected theorem zero : 𝒯.Tame fun _ => 0 := (Tame.const (.const 0)).congr fun _ => map_zero _
protected theorem one : 𝒯.Tame fun _ => 1 := (Tame.const (.const 1)).congr fun _ => map_one _
protected theorem natCast (k : ℕ) : 𝒯.Tame fun _ => k := (Tame.const (.const (k : ℂ))).congr fun _ => map_natCast ..
protected theorem ofNat (k : ℕ) [k.AtLeastTwo] : 𝒯.Tame fun _ => ofNat(k) := .natCast k
protected theorem smul (a : 𝒯.Tame X) (b : Bounded R c) : 𝒯.Tame fun i => c i • X i := ((Tame.const b).mul a).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (a : 𝒯.Tame X) : 𝒯.Tame fun i => -X i := (a.smul (.const (-1))).congr fun _ => neg_one_smul ..
protected theorem sub (a : 𝒯.Tame X) (b : 𝒯.Tame Y) : 𝒯.Tame fun i => X i - Y i := (a.add b.neg).congr fun _ => (sub_eq_add_neg ..).symm
protected theorem pow (a : 𝒯.Tame X) (k : ℕ) : 𝒯.Tame fun i => X i ^ k := by
  induction k with
  | zero => simpa using Tame.one
  | succ k h => exact (h.mul a).congr fun _ => (pow_succ ..).symm
protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Tame (X j)) : 𝒯.Tame fun i => ∑ j ∈ s, X j i :=
  (sum_induction X 𝒯.Tame (fun _ _ => .add) .zero h).congr fun _ => sum_apply ..
protected theorem prod {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Tame (X j)) : 𝒯.Tame fun i => ∏ j ∈ s, X j i :=
  (prod_induction X 𝒯.Tame (fun _ _ => .mul) .one h).congr fun _ => prod_apply ..
protected theorem divisorCondition (a : 𝒯.GoodComplex w) : 𝒯.Tame fun i => divisorCondition (w i) := ((Tame.dv a.re).add ((Tame.dv a.im).smul (.const _))).congr fun _ => (dvc_eq_dv_re_add_I_smul_dv_im _).symm
protected theorem comp (a : 𝒯.Tame X) (e : κ → ι) : (𝒯.comp e).Tame fun k => X (e k) := by
  induction a generalizing κ with
  | const b => exact .const (b.comp e)
  | dv g => exact .dv (g.comp e)
  | cut g => exact .cut (g.comp e)
  | faint h => exact .faint (h.comp e)
  | dead h d => exact .dead (fun _ => h _) fun _ => d _
  | add _ _ a b => exact (a e).add (b e)
  | mul _ _ a b => exact (a e).mul (b e)
  | @sum_finset _ _ _ _ s _ b _ h => exact .sum_finset (b.comp e) (h fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
theorem carry {Φ : ι → Change P} (a : 𝒯.Tame X) (k : 𝒯.Carries 𝒮 Φ) : 𝒮.Tame fun i => (Φ i).loc (X i) := by
  induction a with try simp only [map_add, map_mul, map_sum, Change.loc_const, Change.loc_divisor, Change.loc_cut, Change.loc_label_eq_label_scalar]
  | const b => exact .const (b.mono fun i => ((Φ i).norm _).le)
  | dv g => exact .dv (k.keeps.good g)
  | cut g => exact (Tame.cut (k.keeps.slim g)).add ((Tame.cut k.keeps.low).mul ((Tame.cut (k.keeps.pull g)).sub .one))
  | faint h => exact .faint (k.keeps.faint h)
  | dead h d => exact .dead (fun i => (Φ i).step (h i)) fun i => (Φ i).dead (k.keeps.mem i) (d i)
  | add _ _ a b => exact (a k).add (b k)
  | mul _ _ a b => exact (a k).mul (b k)
  | sum_finset b _ h => exact .sum_finset b (h (k.comp Sigma.fst))
protected theorem full (a : 𝒯.Tame X) : 𝒯.full.Tame X := (a.carry carries_full :)
theorem le (a : 𝒯.Tame X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Tame X := (a.carry l.carries :)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.Tame X) : (𝒯.flow t).Tame fun i => Loc.pull (GaussianTensorProducts.flow (t i)) (X i) :=
  (a.carry (carries_flow b) :)
protected theorem conj (a : 𝒯.Tame X) : 𝒯.Tame fun i => Loc.conj (X i) := (a.carry carries_conj :)
end Tame

namespace Lives
theorem tame (a : 𝒯.Lives S X) : 𝒯.Tame X := by
  induction a with
  | dead h d => exact .dead h d
  | of_tame h => exact h
  | dv g => exact .dv g
  | mono _ _ h => exact h
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | sum_finset b _ h => exact .sum_finset b h
protected theorem congr (a : 𝒯.Lives S X) (e : ∀ i, X i = Y i) : 𝒯.Lives S Y := funext e ▸ a
theorem congr_good (a : 𝒯.Lives S X) (h : ∀ i, Step (Y i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = Y i p s) : 𝒯.Lives S Y :=
  (a.add (of_tame ((a.tame.congr_good h e).sub a.tame) fun i p m _ s => by simp [e i p m])).congr fun _ => add_sub_cancel ..
protected theorem zero : 𝒯.Lives S fun _ => 0 := of_tame .zero (by simp)
theorem mul_right (a : 𝒯.Lives S X) (b : 𝒯.Tame Y) : 𝒯.Lives S fun i => X i * Y i :=
  (a.mul (of_tame (S := fun _ => .univ) b (by simp))).mono fun _ _ _ => And.left
theorem mul_left (a : 𝒯.Lives S X) (b : 𝒯.Tame Y) : 𝒯.Lives S fun i => Y i * X i := (a.mul_right b).congr fun _ => mul_comm ..
protected theorem smul (a : 𝒯.Lives S X) (b : Bounded R c) : 𝒯.Lives S fun i => c i • X i := (a.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (a : 𝒯.Lives S X) : 𝒯.Lives S fun i => -X i := (a.smul (.const (-1))).congr fun _ => neg_one_smul ..
protected theorem sub (a : 𝒯.Lives S X) (b : 𝒯.Lives S Y) : 𝒯.Lives S fun i => X i - Y i := (a.add b.neg).congr fun _ => (sub_eq_add_neg ..).symm
protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Lives S (X j)) : 𝒯.Lives S fun i => ∑ j ∈ s, X j i :=
  (sum_induction X (𝒯.Lives S) (fun _ _ => .add) .zero h).congr fun _ => sum_apply ..
protected theorem prod {s : Finset J} {X : J → ι → Loc P} {S : J → ι → Set P} (h : ∀ j ∈ s, 𝒯.Lives (S j) (X j)) :
    𝒯.Lives (fun i => {p | ∀ j ∈ s, p ∈ S j i}) fun i => ∏ j ∈ s, X j i := by
  induction s using cons_induction with
  | empty => exact of_tame .one (by simp)
  | cons j s _ ih => exact (((h j (by simp)).mul (ih fun k m => h k (by simp [m]))).mono (by simp +contextual)).congr (by simp)
protected theorem cut (a : 𝒯.Slim U) : 𝒯.Lives (fun i => {p | 0 < U i p}) fun i => GaussianTensorProducts.cut (U i) :=
  of_tame (.cut a) fun _ _ _ h s => ite_eq_right fun l => h (s.2.trans_lt l)
theorem layer (a : 𝒯.Slim U) (b : 𝒯.Slim V) : 𝒯.Lives (fun i => {p | U i p ≠ V i p}) fun i => GaussianTensorProducts.cut (U i) - GaussianTensorProducts.cut (V i) :=
  of_tame ((Tame.cut a).sub (.cut b)) (by simp +contextual [GaussianTensorProducts.cut])
theorem signed (a : 𝒯.Good u) (b : 𝒯.Vertical fun i p => min (u i p) 0) : 𝒯.Lives (fun i => {p | u i p ≠ 0}) fun i => GaussianTensorProducts.dv (u i) := by
  have m := a.min .zero b
  refine (((Lives.dv (a.sub m) (by simp)).mono ?_).sub ((Lives.dv m.neg (by simp)).mono ?_)).congr fun _ => by simp [divisor_sub₂, divisor_neg₂]
  all_goals exact fun i p _ => mt fun e : u i p = 0 => by simp [e]
theorem vertical (a : 𝒯.Good u) (b : 𝒯.Vertical u) : 𝒯.Lives (fun i => {p | u i p ≠ 0}) fun i => GaussianTensorProducts.dv (u i) := signed a (b.min .zero)
protected theorem divisorCondition (a : 𝒯.GoodComplex w) (b : 𝒯.Vertical fun i p => ‖w i p‖) : 𝒯.Lives (fun i => {p | w i p ≠ 0}) fun i => divisorCondition (w i) := by
  refine (((vertical a.re (b.of_le fun _ _ _ => Complex.abs_re_le_norm _)).mono ?_).add
    (((vertical a.im (b.of_le fun _ _ _ => Complex.abs_im_le_norm _)).mono ?_).smul (.const _))).congr fun _ => (dvc_eq_dv_re_add_I_smul_dv_im _).symm
  all_goals exact fun i p _ => mt fun e : w i p = 0 => by simp [e]
protected theorem comp (a : 𝒯.Lives S X) (e : κ → ι) : (𝒯.comp e).Lives (fun k => S (e k)) fun k => X (e k) := by
  induction a generalizing κ with
  | dead h d => exact .dead (fun _ => h _) fun _ => d _
  | of_tame h z => exact .of_tame (h.comp e) fun _ => z _
  | dv g z => exact .dv (g.comp e) fun _ => z _
  | mono _ l h => exact (h e).mono fun _ => l _
  | add _ _ a b => exact (a e).add (b e)
  | mul _ _ a b => exact (a e).mul (b e)
  | @sum_finset _ _ _ _ _ s _ b _ h => exact .sum_finset (b.comp e) (h fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
theorem carry {Φ : ι → Change P} (a : 𝒯.Lives S X) (k : 𝒯.Carries 𝒮 Φ) : 𝒮.Lives (fun i => (Φ i).place ⁻¹' S i) fun i => (Φ i).loc (X i) := by
  induction a with try simp only [map_add, map_mul, map_sum, Change.loc_divisor]
  | dead h d => exact .dead (fun i => (Φ i).step (h i)) fun i => (Φ i).dead (k.keeps.mem i) (d i)
  | of_tame h z => exact .of_tame (h.carry k) fun i p m o s => by simp [Change.loc_apply, z i _ (k.keeps.mem i m) o]
  | dv g z => exact .dv (k.keeps.good g) fun i _ m => z i _ (k.keeps.mem i m)
  | mono _ l h => exact (h k).mono fun i _ m => l i _ (k.keeps.mem i m)
  | add _ _ a b => exact (a k).add (b k)
  | mul _ _ a b => exact (a k).mul (b k)
  | sum_finset b _ h => exact .sum_finset b (h (k.comp Sigma.fst))
protected theorem full (a : 𝒯.Lives S X) : 𝒯.full.Lives S X := (a.carry carries_full :)
theorem le (a : 𝒯.Lives S X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Lives S X := (a.carry l.carries :)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.Lives S X) :
    (𝒯.flow t).Lives (fun i => GaussianTensorProducts.flow (t i) ⁻¹' S i) fun i => Loc.pull (GaussianTensorProducts.flow (t i)) (X i) := (a.carry (carries_flow b) :)
protected theorem conj (a : 𝒯.Lives S X) : 𝒯.Lives S fun i => Loc.conj (X i) := (a.carry carries_conj :)
theorem null (a : 𝒯.Lives S X) (h : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i) : 𝒯.Null X := .of_lives (a.mono h)
end Lives

namespace Null
theorem flat {y : ι → P → ℝ} (a : 𝒯.Slim U) (f : 𝒯.Flat U y) : 𝒯.Null fun i => cut (U i) * dv (y i) := by simpa using flat_layer a .zero (y := y) (by simpa)
theorem tame (a : 𝒯.Null X) : 𝒯.Tame X := by
  induction a with
  | of_lives h => exact h.tame
  | faint h => exact .faint h
  | idle h => exact .dv (.good_of_isNegligibleAtGoodPlaces h)
  | layer a b => exact (Tame.cut a).sub (.cut b)
  | unit m b => exact .dv (Actual.unit m b).good
  | flat_layer a b f => exact ((Tame.cut a).sub (.cut b)).mul (.dv f.good)
  | flat_dv a _ f => exact (Tame.dv a).mul (.dv f.good)
  | add _ _ a b => exact a.add b
  | mul _ b a => exact a.mul b
  | sum_finset b _ h => exact .sum_finset b h
protected theorem congr (a : 𝒯.Null X) (e : ∀ i, X i = Y i) : 𝒯.Null Y := funext e ▸ a
theorem of_zero (h : ∀ i, Step (X i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = 0) : 𝒯.Null X := .of_lives (.of_tame (.of_zero h e) fun i p m _ => e i p m)
theorem congr_good (a : 𝒯.Null X) (h : ∀ i, Step (Y i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = Y i p s) : 𝒯.Null Y :=
  (a.add (of_zero (fun i => (h i).sub (a.tame.step i)) fun i p m s => by simp [e i p m])).congr fun _ => add_sub_cancel ..
protected theorem zero : 𝒯.Null fun _ => 0 := .of_lives .zero
theorem mul_left (a : 𝒯.Null X) (b : 𝒯.Tame Y) : 𝒯.Null fun i => Y i * X i := (a.mul b).congr fun _ => mul_comm ..
protected theorem smul (a : 𝒯.Null X) (b : Bounded R c) : 𝒯.Null fun i => c i • X i := (a.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
theorem small (a : 𝒯.Tame X) (b : Negligible R c) : 𝒯.Null fun i => c i • X i :=
  ((Null.faint (w := fun i _ => c i) ⟨_, b.norm, fun _ _ _ => le_rfl⟩).mul a).congr fun i => (Algebra.smul_def (c i) (X i)).symm
protected theorem neg (a : 𝒯.Null X) : 𝒯.Null fun i => -X i := (a.smul (.const (-1))).congr fun _ => neg_one_smul ..
protected theorem sub (a : 𝒯.Null X) (b : 𝒯.Null Y) : 𝒯.Null fun i => X i - Y i := (a.add b.neg).congr fun _ => (sub_eq_add_neg ..).symm
protected theorem symm (a : 𝒯.Null fun i => X i - Y i) : 𝒯.Null fun i => Y i - X i := a.neg.congr fun _ => neg_sub ..
protected theorem trans (a : 𝒯.Null fun i => X i - Y i) (b : 𝒯.Null fun i => Y i - Z i) : 𝒯.Null fun i => X i - Z i :=
  (a.add b).congr fun _ => sub_add_sub_cancel ..
protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Null (X j)) : 𝒯.Null fun i => ∑ j ∈ s, X j i :=
  (sum_induction X 𝒯.Null (fun _ _ => .add) .zero h).congr fun _ => sum_apply ..
theorem near (a : 𝒯.Near u v) : 𝒯.Null fun i => dv (u i) - dv (v i) := (idle a).congr fun _ => divisor_sub₂ ..
protected theorem divisorCondition (a : NegligibleOn R 𝒯.good w) : 𝒯.Null fun i => divisorCondition (w i) :=
  ((idle (a.of_le fun _ _ _ => Complex.abs_re_le_norm _)).add ((idle (a.of_le fun _ _ _ => Complex.abs_im_le_norm _)).smul (.const _))).congr fun i => (dvc_eq_dv_re_add_I_smul_dv_im (w i)).symm
theorem prod_sub {s : Finset J} {X Y : J → ι → Loc P} (a : ∀ j ∈ s, 𝒯.Tame (X j)) (h : ∀ j ∈ s, 𝒯.Null fun i => X j i - Y j i) :
    𝒯.Null fun i => ∏ j ∈ s, X j i - ∏ j ∈ s, Y j i := by
  induction s using cons_induction with
  | empty => simpa using Null.zero
  | cons j s _ ih =>
    rw [forall_mem_cons] at a h
    exact ((h.1.mul (.prod a.2)).add ((ih a.2 h.2).mul (a.1.sub h.1.tame))).congr fun _ => by simp only [prod_cons]; ring
theorem apart {s : Finset J} {u : J → ι → P → ℝ} (a : 𝒯.Slim U) (b : 𝒯.Slim V) (g : ∀ j ∈ s, 𝒯.Good (u j))
    (z : ∀ j ∈ s, ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u j i p) (e : 𝒯.IsNegligibleAtGoodPlaces v) (h : ∀ i, ∀ p ∈ 𝒯.good i, |U i p - V i p| ≤ v i p ∨ ∃ j ∈ s, u j i p ≤ v i p) :
    𝒯.Null fun i => (cut (U i) - cut (V i)) * ∏ j ∈ s, dv (u j i) := by
  classical
  have close {x y : ι → P → ℝ} : 𝒯.Near (fun i p => if |x i p - y i p| ≤ v i p then x i p else y i p) y := e.of_le fun i p _ => by grind
  have k : 𝒯.Slim fun i p => if |U i p - V i p| ≤ v i p then U i p else V i p :=
    ⟨b.good.near close, b.vertical.near close, fun i p m => by split_ifs; exacts [a.nonneg i p m, b.nonneg i p m]⟩
  have g' (j m) := (g j m).near (close (x := fun _ _ => 0))
  have x := ((Lives.layer a k).mul (Lives.prod fun j m => .dv (g' j m) fun i p o => by split_ifs; exacts [le_rfl, z j m i p o])).null fun i p o ⟨x, y⟩ => by
    obtain l | ⟨j, m, l⟩ := h i p o
    exacts [x (ite_eq_left l).symm, y j m (ite_eq_left (by simpa [abs_of_nonneg (z j m i p o)]))]
  have y := prod_sub (fun j m => .dv (g' j m)) fun j _ => near (close (x := fun _ _ => 0) (y := u j))
  exact ((x.add ((layer k b close).mul (.prod fun j m => .dv (g' j m)))).sub (y.mul ((Tame.cut a).sub (.cut b)))).congr fun i => by ring
theorem lower (a : 𝒯.Null fun i => cut (U i) * X i) (b : 𝒯.Slim V) (h : ∀ i, Step (X i)) (l : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ U i p) :
    𝒯.Null fun i => cut (V i) * X i :=
  (a.mul_left (.cut b)).congr_good (fun i => (Step.cut _).mul (h i)) fun i p m s => by rw [← mul_assoc, ← cut_min]; simp [cut, l i p m]
protected theorem comp (a : 𝒯.Null X) (e : κ → ι) : (𝒯.comp e).Null fun k => X (e k) := by
  induction a generalizing κ with
  | of_lives h => exact .of_lives (h.comp e)
  | faint h => exact .faint (h.comp e)
  | idle h => exact .idle (h.comp e)
  | layer a b h => exact .layer (a.comp e) (b.comp e) (h.comp e)
  | unit m b => exact .unit (fun _ => m _) (b.comp e)
  | flat_layer a b f => exact .flat_layer (a.comp e) (b.comp e) (f.comp e)
  | flat_dv a z f => exact .flat_dv (a.comp e) (fun _ => z _) (f.comp e)
  | add _ _ a b => exact (a e).add (b e)
  | mul _ b a => exact (a e).mul (b.comp e)
  | @sum_finset _ _ _ _ s _ b _ h => exact .sum_finset (b.comp e) (h fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)
theorem carry {Φ : ι → Change P} (a : 𝒯.Null X) (k : 𝒯.Carries 𝒮 Φ) : 𝒮.Null fun i => (Φ i).loc (X i) := by
  induction a with try simp only [map_add, map_sub, map_mul, map_sum, Change.loc_divisor, Change.loc_cut, Change.loc_label_eq_label_scalar]
  | of_lives h => exact .of_lives (h.carry k)
  | faint h => exact .faint (k.keeps.faint h)
  | idle h => exact .idle (k.keeps.idle h)
  | layer a b h =>
    have k := k.keeps
    exact ((layer (k.slim a) (k.slim b) (k.near h)).add ((layer (k.pull a) (k.pull b) (k.idle h)).mul (.cut k.low))).congr fun _ => by ring
  | unit m b => exact .unit (fun i => k.keeps.unit i (m i)) (k.keeps.size b)
  | flat_layer a b f =>
    have k := k.keeps
    exact ((flat_layer (k.slim a) (k.slim b) ((k.flat f).mono (k.below _ _))).add
      ((flat_layer (k.pull a) (k.pull b) (k.flat f)).mul (.cut k.low))).congr fun _ => by ring
  | flat_dv a z f => exact .flat_dv (k.keeps.good a) (fun i _ m => z i _ (k.keeps.mem i m)) (k.keeps.flat f)
  | add _ _ a b => exact (a k).add (b k)
  | mul _ b a => exact (a k).mul (b.carry k)
  | sum_finset b _ h => exact .sum_finset b (h (k.comp Sigma.fst))
theorem by_cases (q : ι → Prop) (a : (𝒯.comp (Subtype.val (p := q))).Null (X ·)) (b : (𝒯.comp (Subtype.val (p := (¬q ·)))).Null (X ·)) : 𝒯.Null X := by
  classical
  have key (q : ι → Prop) (a : (𝒯.comp (Subtype.val (p := q))).Null (X ·)) : 𝒯.Null fun i => ∑ _ : Unit with q i, X i :=
    .sum_finset (.of_le_const 1 fun i => by by_cases h : q i <;> simp [h]) (a.comp fun x : Σ i, univ.filter (fun _ : Unit => q i) => ⟨x.1, (mem_filter.1 x.2.2).2⟩)
  exact ((key _ a).add (key _ b)).congr fun i => by by_cases h : q i <;> simp [h]
protected theorem full (a : 𝒯.Null X) : 𝒯.full.Null X := (a.carry carries_full :)
theorem le (a : 𝒯.Null X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Null X := (a.carry l.carries :)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.Null X) : (𝒯.flow t).Null fun i => Loc.pull (GaussianTensorProducts.flow (t i)) (X i) :=
  (a.carry (carries_flow b) :)
protected theorem conj (a : 𝒯.Null X) : 𝒯.Null fun i => Loc.conj (X i) := (a.carry carries_conj :)
end Null

variable (𝒯) in
structure Cong (C X Y : ι → Loc P) : Prop where
  left : 𝒯.Tame X
  right : 𝒯.Tame Y
  null : 𝒯.Null fun i => C i * (X i - Y i)

namespace Cong
protected theorem refl (a : 𝒯.Tame X) : 𝒯.Cong C X X := ⟨a, a, by simpa using Null.zero⟩
protected theorem symm (a : 𝒯.Cong C X Y) : 𝒯.Cong C Y X := ⟨a.2, a.1, a.3.neg.congr fun _ => by ring⟩
protected theorem trans (a : 𝒯.Cong C X Y) (b : 𝒯.Cong C Y Z) : 𝒯.Cong C X Z := ⟨a.1, b.2, (a.3.add b.3).congr fun _ => by ring⟩
protected theorem add (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : 𝒯.Cong C (fun i => X i + Y i) fun i => X' i + Y' i :=
  ⟨a.1.add b.1, a.2.add b.2, (a.3.add b.3).congr fun _ => by ring⟩
protected theorem sub (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : 𝒯.Cong C (fun i => X i - Y i) fun i => X' i - Y' i :=
  ⟨a.1.sub b.1, a.2.sub b.2, (a.3.sub b.3).congr fun _ => by ring⟩
protected theorem neg (a : 𝒯.Cong C X X') : 𝒯.Cong C (fun i => -X i) fun i => -X' i := ⟨a.1.neg, a.2.neg, a.3.neg.congr fun _ => by ring⟩
protected theorem mul (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : 𝒯.Cong C (fun i => X i * Y i) fun i => X' i * Y' i :=
  ⟨a.1.mul b.1, a.2.mul b.2, ((a.3.mul b.1).add (b.3.mul a.2)).congr fun _ => by ring⟩
protected theorem smul (a : 𝒯.Cong C X X') (b : Bounded R c) : 𝒯.Cong C (fun i => c i • X i) fun i => c i • X' i := by
  simpa only [Algebra.smul_def] using (Cong.refl (.const b)).mul a
protected theorem pow (a : 𝒯.Cong C X X') (k : ℕ) : 𝒯.Cong C (fun i => X i ^ k) fun i => X' i ^ k := by
  induction k with
  | zero => simpa using Cong.refl .one
  | succ k h => simpa only [pow_succ] using h.mul a
protected theorem sum {s : Finset J} {X Y : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Cong C (X j) (Y j)) :
    𝒯.Cong C (fun i => ∑ j ∈ s, X j i) fun i => ∑ j ∈ s, Y j i := by
  induction s using cons_induction with
  | empty => exact .refl .zero
  | cons j s _ ih => simpa only [sum_cons] using (h j (by simp)).add (ih fun k m => h k (by simp [m]))
protected theorem prod {s : Finset J} {X Y : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Cong C (X j) (Y j)) :
    𝒯.Cong C (fun i => ∏ j ∈ s, X j i) fun i => ∏ j ∈ s, Y j i := by
  induction s using cons_induction with
  | empty => exact .refl .one
  | cons j s _ ih => simpa only [prod_cons] using (h j (by simp)).mul (ih fun k m => h k (by simp [m]))
end Cong

end Theory
end GaussianTensorProducts
