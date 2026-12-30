import Gln.GaussianModel.SteinbergForms.Canonical.Forms.FormAxioms

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent

set_option linter.unusedSectionVars false

class Common (A : Type) {m : outParam ℕ} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] where
  R : Type
  [ring : Ring R]
  [sited : Sited R]
  emb : A →+* R
  injective : Function.Injective emb
  emb_smul (g : Laurent.Sym) (x : A) : emb (g • x) = g • emb x
  eq_zero {x : A} : γ x ≤ 0 → x = 0
  isUnit {x : A} : 1 ≤ γ x → IsUnit (emb x)
  inverse {x : A} : x ∈ form 0 → 1 ≤ γ x → ∃ y ∈ form 0, x * y = 1 ∧ y * x = 1
  rat : Subring R
  smul_rat (g : Laurent.Sym) {x : R} : x ∈ rat → g • x ∈ rat
  const_rat {x : A} : x ∈ const → emb x ∈ rat
  inv_rat {x y : R} : x ∈ rat → x * y = 1 → y ∈ rat
  flip {I : Type} [Finite I] (g : Laurent.Sym) {h : I → R} : (∀ i, h i ∈ rat) → ∃ c ∈ const, 1 ≤ γ c ∧ ∀ i, emb c * h i = g • h i * emb c
  kernel {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (v : c → Width) (X : Matrix a b R) {f : Matrix a c A} {g : Matrix b c A} :
    X * g.map emb = f.map emb → ℓ.len v f ≤ ℓ.len v g
  loss {b : Type} [Fintype b] (v : Width) {w : Width} {s t : b → A} {y : A} (q : Rˣ) : (∀ i, s i ∈ form w ∧ t i ∈ form w ∧ emb (t i) = q * emb y * q⁻¹.1 * emb (s i)) →
    ℓ.row v s ≤ ℓ.row v t + vol m (v + w) * (1 - γ y)
  lim : Filter ((ℝ → R) → R)
  [neBot : lim.NeBot]
  [countable : CountableInterFilter lim]
  lim_add (x y : ℝ → R) : ∀ᶠ Λ in lim, Λ (x + y) = Λ x + Λ y
  lim_mul (x y : ℝ → R) : ∀ᶠ Λ in lim, Λ (x * y) = Λ x * Λ y
  lim_const {x : ℝ → R} {y : R} : (∀ᶠ ε in 𝓝[>] 0, x ε = y) → ∀ᶠ Λ in lim, Λ x = y
  lim_rat {x : ℝ → R} : (∀ ε > 0, x ε ∈ rat) → ∀ᶠ Λ in lim, Λ x ∈ rat
  lim_lies {x : ℝ → R} {S : Set Site} : (∀ᶠ ε in 𝓝[>] 0, Lies S (x ε)) → ∀ᶠ Λ in lim, Lies S (Λ x)
  lim_form {a b : Type} [Fintype a] [Fintype b] {x : ℝ → Matrix a b A} {w : Width} (v : b → Width) : (∀ ε > 0, ∀ i j, x ε i j ∈ form (w + dg ε)) →
    ∀ᶠ Λ in lim, ∃ y : Matrix a b A, (∀ i j, y i j ∈ form w ∧ emb (y i j) = Λ (emb <| x · i j)) ∧ MapClusterPt (ℓ.len v y) (𝓝[>] 0) (ℓ.len v <| x ·)

attribute [instance_reducible, instance] Common.ring Common.sited
attribute [instance] Common.neBot Common.countable
attribute [simp] Common.emb_smul
export Common (R emb rat lim)

scoped instance {R : Type} [Ring R] [Sited R] : MulDistribMulAction Laurent.Sym Rˣ := Units.mulDistribMulActionRight

section
variable {R : Type} [Ring R] [Sited R] (g : Laurent.Sym) (q : Rˣ) {S : Set Site}

@[simp] theorem smul_val : (g • q).1 = g • q.1 := rfl
@[simp] theorem smul_inv_val : (g • q)⁻¹.1 = g • q⁻¹.1 := rfl
@[simp] theorem lies_val : Lies S q.1 ↔ Lies S q := by simp [Lies, Units.ext_iff]
instance instNominalUnits : Nominal Rˣ := ⟨fun q => (lies_val q).1 (Nominal.lies _)⟩

variable {q} {e : Rˣ}

theorem lies_inv (h : Lies S q) : Lies S q⁻¹ := h.of (by simp +contextual [smul_inv'])
theorem lies_mul (h : Lies S q) (k : Lies S e) : Lies S (q * e) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual)

end

variable {m : ℕ} {A a b : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Fintype a] [Fintype b] {S : Set Site} {v w : Width}

def ratio (q e : (R A)ˣ) : AddSubgroup A := rat.toAddSubgroup.comap (.mk' (e⁻¹.1 * emb · * q.1) (by simp [mul_add, add_mul]))

section
variable {q q' e e' : (R A)ˣ} {x y : A}

theorem mem_ratio : x ∈ ratio q e ↔ e⁻¹.1 * emb x * q.1 ∈ rat := .rfl
theorem one_ratio : 1 ∈ ratio q q := by simp [mem_ratio]
theorem mul_ratio (h : x ∈ ratio q' e) (k : y ∈ ratio q q') : x * y ∈ ratio q e := by simpa [mem_ratio, mul_assoc] using rat.mul_mem (mem_ratio.1 h) (mem_ratio.1 k)
theorem smul_ratio (g : Laurent.Sym) (h : x ∈ ratio q e) : g • x ∈ ratio (g • q) (g • e) := by simpa [mem_ratio] using Common.smul_rat g (mem_ratio.1 h)
theorem const_ratio (h : x ∈ const) : x ∈ ratio (1 : (R A)ˣ) 1 := by simpa [mem_ratio] using Common.const_rat h

theorem inv_ratio (h : x ∈ ratio q e) (i : x * y = 1) : y ∈ ratio e q :=
  mem_ratio.2 (Common.inv_rat (mem_ratio.1 h) (by simp [mul_assoc]; simp [← mul_assoc (emb x), ← map_mul, i]))

theorem lies_emb (h : Lies S x) : Lies S (emb x) := h.of fun _ e => by rw [← Common.emb_smul, e]

theorem twist_ratio (h : x ∈ ratio q q') (l : Lies S x) (k : Lies Sᶜ e) : x ∈ ratio (e * q) (e * q') := by
  simpa [mem_ratio, mul_assoc, (commute_of (lies_emb l) ((lies_val e).2 k)).left_comm] using h

theorem units_comm (h : Lies S q) (k : Lies Sᶜ e) : q * e = e * q := Units.ext (commute_of ((lies_val q).2 h) ((lies_val e).2 k))

theorem tensor_ratio (h : x ∈ ratio q q') (k : y ∈ ratio e e') (p : (x, q, q') ⫫ (y, e, e')) : x * y ∈ ratio (q * e) (q' * e') := by
  obtain ⟨S, l, r⟩ := p
  simp only [lies_prod] at l r
  refine mul_ratio ?_ (twist_ratio k r.1 (by simp [l]))
  rw [units_comm l.2.1 r.2.2, units_comm l.2.2 r.2.2]; exact twist_ratio h l.1 r.2.2

def sec (q : (R A)ˣ) (w : Width) : AddSubgroup A := ratio 1 q ⊓ form w

theorem smul_sec (g : Laurent.Sym) (h : x ∈ sec q w) : g • x ∈ sec (g • q) w := ⟨smul_one (N := (R A)ˣ) g ▸ smul_ratio g h.1, smul_form g h.2⟩

theorem dot_sec {s c : b → A} (h : ∀ i, s i ∈ sec q w) (k : ∀ i, c i ∈ const) : s ⬝ᵥ c ∈ sec q w :=
  sum_mem fun i _ => ⟨mul_ratio (h i).1 (const_ratio (k i)), mul_form (h i).2 (const_form (k i))⟩

theorem mul_sec (h : x ∈ sec q w) (k : y ∈ sec e v) (l : Lies S x) (r : Lies Sᶜ e) : x * y ∈ sec (e * q) (v + w) :=
  ⟨mul_ratio (by simpa using twist_ratio h.1 l r) k.1, mul_form h.2 k.2⟩

end

theorem exists_turn {I J : Type} [Finite I] [Finite J] {h : I → R A} (r : ∀ i, h i ∈ rat) (s : S.Countable) (o : Lies Sᶜ h) (u : J → A) :
    ∃ c ∈ const, ∃ d ∈ form 0, c * d = 1 ∧ Lies Sᶜ c ∧ Lies Sᶜ d ∧ ∀ i j, Commute (h i) (emb (d * u j * c)) := by
  obtain ⟨g, o', far⟩ := exists_off s h (emb <| u ·)
  obtain ⟨c, hc, full, e⟩ := Common.flip g r
  obtain ⟨p, fix, off⟩ := (lies_prod.2 ⟨o, o'⟩).exists_copy s (Nominal.lies c)
  obtain ⟨d, hd, x, y⟩ := Common.inverse (const_form (smul_const p hc)) (by simpa)
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at fix
  refine ⟨_, smul_const p hc, d, hd, x, off, off.of fun g e => left_inv_eq_right_inv (by rw [← e, ← smul_mul', y, smul_one]) x, fun i j => ?_⟩
  have e : SemiconjBy (Units.map emb.toMonoidHom ⟨_, _, x, y⟩).1 (h i) (g • h i) := by simpa [SemiconjBy, fix] using congr(p • $(e i))
  rw [map_mul, map_mul]; exact ((e.units_inv_symm_left.mul_left (Sited.commute ((far.apply i).symm.apply j))).mul_left e).symm

theorem rel_le_gauss {c a' b' d : Type} [Fintype c] [Fintype a'] [Fintype b'] [Fintype d] {v u} {f : Matrix a b A} {g : Matrix a' b' A} {h : Matrix c b A} {k : Matrix d b' A}
    (X : Matrix a' a A) (C : Matrix b b' A) (B : Matrix c d (R A)) (p : Maps u v C) (e : X * (f * C) = g) (z : B * k.map emb = (h * C).map emb) : ℓ.rel u g k ≤ ℓ.rel v f h := by
  classical
  exact le_trans (sub_le_sub (ℓ.sub (Sum.map id .inl) id (by simp)) (Common.kernel u (fromRows 1 B) (by simp [fromRows_map, z])))
    (ℓ.rel_le (k := fromRows k (h * C)) X C (fromCols 0 1) p e (by simp [fromCols_mul_fromRows]))

open Classical in
def limUnit (Λ : (ℝ → R A) → R A) (q : ℝ → (R A)ˣ) : (R A)ˣ := Function.invFun Units.val (Λ (q ·))

def limForm (Λ : (ℝ → R A) → R A) (x : ℝ → A) : A := Function.invFun emb (Λ (emb <| x ·))

namespace Lim
variable {x y : ℝ → A} {q e : ℝ → (R A)ˣ} {f : ℝ → ℝ}

theorem const (z : R A) : ∀ᶠ Λ in lim, Λ (fun _ => z) = z := Common.lim_const (by simp)

theorem pos {P : ℝ → Prop} (h : ∀ ε > 0, P ε) : ∀ᶠ ε in 𝓝[>] 0, P ε := eventually_mem_nhdsWithin.mono h

theorem val (q : ℝ → (R A)ˣ) : ∀ᶠ Λ in lim, Λ (q ·) = limUnit Λ q := by
  have k (q : ℝ → (R A)ˣ) : ∀ᶠ Λ in lim, Λ (q · |>.1) * Λ (q⁻¹ · |>.1) = 1 := by
    filter_upwards [Common.lim_mul (q · |>.1) (q⁻¹ · |>.1), const (1 : R A)] with Λ h k; rw [← h]; simpa [Pi.mul_def]
  filter_upwards [k q, k q⁻¹] with Λ h k using (Function.invFun_eq (f := Units.val) ⟨⟨_, _, h, k⟩, rfl⟩).symm

theorem unit_mul (q e : ℝ → (R A)ˣ) : ∀ᶠ Λ in lim, limUnit Λ (fun ε => q ε * e ε) = limUnit Λ q * limUnit Λ e := by
  filter_upwards [val q, val e, val fun ε => q ε * e ε, Common.lim_mul (q · |>.1) (e · |>.1)] with Λ a b c d
  exact Units.ext (c.symm.trans (d.trans congr($a * $b)))

theorem unit_const (q : (R A)ˣ) : ∀ᶠ Λ in lim, limUnit Λ (fun _ => q) = q := by
  filter_upwards [val fun _ => q, const q.1] with Λ a b using Units.ext (a.symm.trans b)

theorem unit_lies (h : ∀ ε > 0, Lies S (q ε)) : ∀ᶠ Λ in lim, Lies S (limUnit Λ q) := by
  filter_upwards [val q, Common.lim_lies (pos fun ε p => (lies_val _).2 (h ε p))] with Λ a b; simpa [a] using b

theorem limForm_eq {Λ} {z : A} (h : emb z = Λ (emb <| x ·)) : limForm Λ x = z := by rw [limForm, ← h, Function.leftInverse_invFun Common.injective]

protected theorem form (h : ∀ ε > 0, x ε ∈ form (w + dg ε)) : ∀ᶠ Λ in lim, limForm Λ x ∈ form w ∧ Λ (emb <| x ·) = emb (limForm Λ x) :=
  (Common.lim_form (x := fun ε (_ _ : Unit) => x ε) 0 fun ε p _ _ => h ε p).mono fun _ ⟨_, h, _⟩ => limForm_eq (h () ()).2 ▸ (h () ()).imp_right .symm

theorem len {x : ℝ → Matrix a b A} (h : ∀ ε > 0, ∀ i j, x ε i j ∈ form (w + dg ε)) (v) :
    ∀ᶠ Λ in lim, MapClusterPt (ℓ.len v (of fun i j => limForm Λ (x · i j))) (𝓝[>] 0) (ℓ.len v <| x ·) :=
  (Common.lim_form v h).mono fun _ ⟨_, h, k⟩ => by simp only [limForm_eq (h _ _).2]; exact k

theorem _root_.MapClusterPt.above {g : ℝ → ℝ} {r} (h : MapClusterPt r (𝓝[>] 0) g) (l : ∀ᶠ ε in 𝓝[>] 0, f ε ≤ g ε) (c : ContinuousAt f 0 := by fun_prop) : f 0 ≤ r :=
  have ⟨_, u, t⟩ := mapClusterPt_iff_ultrafilter.1 h; le_of_tendsto_of_tendsto (c.mono_left (u.trans nhdsWithin_le_nhds)) t (u l)

theorem _root_.MapClusterPt.below {g : ℝ → ℝ} {r} (h : MapClusterPt r (𝓝[>] 0) g) (l : ∀ᶠ ε in 𝓝[>] 0, g ε ≤ f ε) (c : ContinuousAt f 0 := by fun_prop) : r ≤ f 0 :=
  have ⟨_, u, t⟩ := mapClusterPt_iff_ultrafilter.1 h; le_of_tendsto_of_tendsto t (c.mono_left (u.trans nhdsWithin_le_nhds)) (u l)

theorem full (h : ∀ ε > 0, x ε ∈ form (w + dg ε)) (l : ∀ ε > 0, 1 - ε ≤ γ (x ε)) : ∀ᶠ Λ in lim, 1 ≤ γ (limForm Λ x) := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => len (x := fun ε => of fun _ _ : Unit => x ε) (fun ε p _ _ => h ε p) fun _ => dg n + 0] with Λ k
  refine ge_of_tendsto ((tendsto_γ _ 0).comp tendsto_natCast_atTop_atTop) ((eventually_gt_atTop 0).mono fun n p => (one_le_div (vol_pos (by simpa))).2 ?_)
  simpa using (k n).above (pos fun ε p => (mul_le_mul_of_nonneg_left (l ε p) (vol_nonneg ..)).trans (Space.le_row ..))

theorem wide {z : A} (h : z ∈ form w) {ε : ℝ} (p : 0 < ε) : z ∈ form (w + dg ε) := widen h

theorem form_const (z : A) : ∀ᶠ Λ in lim, limForm Λ (fun _ => z) = z := (const (emb z)).mono fun _ h => limForm_eq h.symm

theorem lies (h : ∀ ε > 0, x ε ∈ form (w + dg ε)) (z : A) (l : ∀ᶠ ε in 𝓝[>] 0, Lies S (x ε - z)) : ∀ᶠ Λ in lim, Lies S (limForm Λ x - z) := by
  filter_upwards [Lim.form h, Common.lim_lies (l.mono fun _ => lies_emb), Common.lim_add (emb <| x ·) fun _ => -emb z, const (-emb z)] with Λ a b c d
  simp only [map_sub] at b; simp only [Pi.add_def, a.2, d, ← sub_eq_add_neg] at c
  exact b.of fun _ e => Common.injective (by simpa [c] using e)

protected theorem ratio (h : ∀ ε > 0, x ε ∈ form (w + dg ε)) (k : ∀ ε > 0, x ε ∈ ratio (q ε) (e ε)) : ∀ᶠ Λ in lim, limForm Λ x ∈ ratio (limUnit Λ q) (limUnit Λ e) := by
  filter_upwards [Lim.form h, val q, val e, Common.lim_rat fun ε p => mem_ratio.1 (k ε p), Common.lim_mul (emb <| x ·) (q ·),
    Common.lim_mul (e · |>.1) fun ε => (e ε)⁻¹.1 * emb (x ε) * q ε] with Λ a b c d i j
  rw [mem_ratio, mul_assoc, ← a.2, ← b, ← i]
  simp only [Pi.mul_def, mul_assoc, Units.mul_inv_cancel_left] at j d ⊢; simpa [j, c]

protected theorem sec (h : ∀ ε > 0, x ε ∈ sec (q ε) (w + dg ε)) : ∀ᶠ Λ in lim, limForm Λ x ∈ sec (limUnit Λ q) w := by
  filter_upwards [Lim.form (h · · |>.2), Lim.ratio (h · · |>.2) (h · · |>.1), unit_const (1 : (R A)ˣ)] with Λ a b c using ⟨c ▸ b, a.1⟩

theorem sum {ι : Type} (s : Finset ι) (x : ι → ℝ → R A) : ∀ᶠ Λ in lim, Λ (∑ i ∈ s, x i) = ∑ i ∈ s, Λ (x i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons i s _ h => filter_upwards [h, Common.lim_add (x i) (∑ i ∈ s, x i)] with Λ a b; simp only [sum_cons, a, b]

theorem equation {s u : ℝ → b → A} {w₁ w₂} (hx : ∀ ε > 0, x ε ∈ form (w + dg ε)) (hy : ∀ ε > 0, y ε ∈ form (v + dg ε)) (hs : ∀ ε > 0, ∀ i, s ε i ∈ form (w₁ + dg ε))
    (hu : ∀ ε > 0, ∀ i, u ε i ∈ form (w₂ + dg ε)) (e : ∀ ε > 0, x ε * y ε = s ε ⬝ᵥ u ε) :
    ∀ᶠ Λ in lim, limForm Λ x * limForm Λ y = ∑ i, limForm Λ (s · i) * limForm Λ (u · i) := by
  let X := (emb <| x ·) * (emb <| y ·)
  let Y i := (emb <| s · i) * (emb <| u · i)
  filter_upwards [Lim.form hx, Lim.form hy, eventually_all.2 fun i => Lim.form (hs · · i), eventually_all.2 fun i => Lim.form (hu · · i), sum univ Y,
    Common.lim_mul (emb <| x ·) (emb <| y ·), eventually_all.2 fun i => Common.lim_mul (emb <| s · i) (emb <| u · i), Common.lim_add (X - ∑ i, Y i) (∑ i, Y i),
    Common.lim_const (x := X - ∑ i, Y i) (y := 0) (pos fun ε p => by simpa [X, Y, dotProduct, sub_eq_zero] using congr(emb $(e ε p)))] with Λ a b c d f g h i j
  rw [sub_add_cancel, j, f, g] at i
  exact Common.injective (by simpa [Y, h, a, b, c, d] using i)

theorem closed {X Ω : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] {l : Filter Ω} [CountableInterFilter l] {P : Ω → X → Prop}
    (h : ∀ x, ∀ᶠ Λ in l, P Λ x) (c : ∀ Λ, IsClosed {x | P Λ x}) : ∀ᶠ Λ in l, ∀ x, P Λ x :=
  have ⟨_, s, d⟩ := TopologicalSpace.exists_countable_dense X
  ((eventually_countable_ball s).2 fun x _ => h x).mono fun Λ k => d.induction k (c Λ)

end Lim
end SteinbergForms.Canonical.Forms
