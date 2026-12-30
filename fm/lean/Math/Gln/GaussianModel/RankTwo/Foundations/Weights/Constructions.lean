import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Weight
open Filter
open scoped NNReal

variable {P Q α : Type*} (w v : Weight P) (f : P → ℝ) (s t : Set P) {c : ℝ}

instance instZero : Zero (Weight P) := ⟨0, by simp⟩
instance instAdd : Add (Weight P) := ⟨fun w v => ⟨w.1 + v.1, fun _ b p => add_nonneg (w.nonneg p b) (v.nonneg p b)⟩⟩

def scale (c : ℝ) (h : 0 ≤ c := by positivity) : Weight P := ⟨c • w.1, fun _ b p => mul_nonneg h (w.nonneg p b)⟩

@[simp] theorem zero_apply : (0 : Weight P) f = 0 := rfl
@[simp] theorem add_apply : (w + v) f = w f + v f := rfl
@[simp] theorem scale_apply (h) : w.scale c h f = c * w f := rfl

instance instSMulNat : SMul ℕ (Weight P) := ⟨fun n w => w.scale n⟩

instance instAddCommMonoid : AddCommMonoid (Weight P) := DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ => rfl) fun w n => funext fun f => (nsmul_eq_mul n (w f)).symm

@[simp] theorem sum_apply (u : Finset α) (w : α → Weight P) : (∑ k ∈ u, w k) f = ∑ k ∈ u, w k f := by induction u using Finset.cons_induction <;> simp [*]

@[simp] theorem mass_zero : (0 : Weight P).mass = 0 := rfl
@[simp] theorem mass_add : (w + v).mass = w.mass + v.mass := rfl
@[simp] theorem mass_scale (h) : (w.scale c h).mass = c * w.mass := rfl
@[simp] theorem mass_sum (u : Finset α) (w : α → Weight P) : (∑ k ∈ u, w k).mass = ∑ k ∈ u, (w k).mass := sum_apply ..
@[simp] theorem prob_zero : (0 : Weight P).prob s = 0 := rfl
@[simp] theorem prob_add : (w + v).prob s = w.prob s + v.prob s := rfl
@[simp] theorem prob_scale (h) : (w.scale c h).prob s = c * w.prob s := rfl
@[simp] theorem prob_sum (u : Finset α) (w : α → Weight P) : (∑ k ∈ u, w k).prob s = ∑ k ∈ u, (w k).prob s := sum_apply ..

theorem ae_add_iff {p : P → Prop} : (∀ᶠ z in (w + v).ae, p z) ↔ (∀ᶠ z in w.ae, p z) ∧ ∀ᶠ z in v.ae, p z := by simp [ae_iff, add_eq_zero_iff_of_nonneg]

instance : Preorder (Weight P) where
  le w v := ∀ f, Bdd f → (∀ z, 0 ≤ f z) → w f ≤ v f
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h k f b p := (h f b p).trans (k f b p)

section
variable {w v f s t}

theorem apply_le (h : w ≤ v) (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : w f ≤ v f := h f b p
@[gcongr] theorem mass_le (h : w ≤ v) : w.mass ≤ v.mass := apply_le h fun _ => zero_le_one
theorem prob_le (h : w ≤ v) (s : Set P) : w.prob s ≤ v.prob s := apply_le h (Set.indicator_nonneg (by simp))

theorem ae_le_of_le_scale {p} (h : w ≤ v.scale c p) : w.ae ≤ v.ae := fun _ m => (prob_le h _).trans (mul_nonpos_of_nonneg_of_nonpos p m)
theorem ae_le (h : w ≤ v) : w.ae ≤ v.ae := fun _ m => (prob_le h _).trans m

theorem apply_le_add (h : w ≤ v) (le : ∀ z, f z ≤ c) (b : Bdd f := by fun_prop) : v f ≤ w f + (v.mass - w.mass) * c := by
  have := apply_le h fun z => sub_nonneg.2 (le z)
  simp only [map_sub, const] at this; linarith

theorem exists_add_of_le (h : w ≤ v) : ∃ u, v = w + u := ⟨⟨v.1 - w.1, fun f b p => sub_nonneg.2 (h f b p)⟩, ext fun f => (add_sub_cancel (w f) (v f)).symm⟩

end

instance : IsOrderedAddMonoid (Weight P) where
  add_le_add_left _ _ h _ f b p := by simpa using h f b p

@[simp] protected theorem zero_le : 0 ≤ w := fun _ b p => w.nonneg p b

@[simp] theorem restrict_univ : w.restrict .univ = w := ext fun _ => by simp [restrict_apply]
@[simp] theorem restrict_empty : w.restrict ∅ = 0 := ext fun _ => by simp [restrict_apply]
@[simp] theorem restrict_restrict : (w.restrict s).restrict t = w.restrict (s ∩ t) := ext fun _ => by simp only [restrict_apply, Set.indicator_indicator]

theorem restrict_union {s t : Set P} (h : Disjoint s t) : w.restrict (s ∪ t) = w.restrict s + w.restrict t :=
  ext fun _ => by simp only [add_apply, restrict_apply, Set.indicator_union_of_disjoint h, map_add]

@[simp] theorem restrict_add_compl : w.restrict s + w.restrict sᶜ = w := by simp [← w.restrict_union disjoint_compl_right]

theorem restrict_le : w.restrict s ≤ w := (le_add_of_nonneg_right (Weight.zero_le _)).trans_eq (w.restrict_add_compl s)

@[gcongr] theorem restrict_le_restrict {s t : Set P} (h : s ⊆ t) : w.restrict s ≤ w.restrict t := by
  simpa [Set.inter_eq_right.2 h] using (w.restrict t).restrict_le s

theorem restrict_map (e : P → Q) (s : Set Q) : (w.map e).restrict s = (w.restrict (e ⁻¹' s)).map e := rfl
@[simp] theorem map_map (e : P → Q) (e' : Q → α) : (w.map e).map e' = w.map fun z => e' (e z) := rfl
@[simp] theorem map_id : (w.map fun z => z) = w := rfl

def normalize : Weight P := w.scale w.mass⁻¹ (inv_nonneg.2 w.mass_nonneg)

def cond : Weight P := (w.restrict s).normalize

theorem normalize_apply : w.normalize f = w f / w.mass := inv_mul_eq_div ..
theorem cond_apply : w.cond s f = w.restrict s f / w.prob s := by rw [cond, normalize_apply, mass_restrict]
theorem prob_cond : (w.cond s).prob t = w.prob (s ∩ t) / w.prob s := by rw [← prob_restrict]; exact cond_apply ..

variable {s}

theorem isMean_normalize (h : 0 < w.mass) : w.normalize.IsMean := ⟨inv_mul_cancel₀ h.ne'⟩
theorem isMean_cond (h : 0 < w.prob s) : (w.cond s).IsMean := isMean_normalize _ (by simpa)

theorem cond_le (s : Set P) : w.cond s ≤ w.scale (w.prob s)⁻¹ (by simp) := fun f b p => by
  rw [cond_apply, scale_apply, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (w.restrict_le s f b p) (by simp)

theorem ae_cond_iff (h : 0 < w.prob s) {p : P → Prop} : (∀ᶠ z in (w.cond s).ae, p z) ↔ ∀ᶠ z in w.ae, z ∈ s → p z := by
  rw [← ae_restrict_iff]; simp [ae_iff, prob_cond, h.ne']

def dirac (z : P) : Weight P := ⟨.proj z, fun _ _ p => p z⟩

@[simp] theorem dirac_apply (z : P) : dirac z f = f z := rfl

instance (z : P) : (dirac z).IsMean := ⟨rfl⟩

def ofFinset (u : Finset P) (c : P → ℝ) (h : ∀ z ∈ u, 0 ≤ c z := by intros; positivity) : Weight P :=
  ⟨∑ z ∈ u, c z • .proj z, fun _ _ p => by simpa using Finset.sum_nonneg fun z m => mul_nonneg (h z m) (p z)⟩

@[simp] theorem ofFinset_apply (u : Finset P) (c h) : ofFinset u c h f = ∑ z ∈ u, c z * f z := LinearMap.sum_apply ..
@[simp] theorem mass_ofFinset (u : Finset P) (c h) : (ofFinset u c h).mass = ∑ z ∈ u, c z := by simp only [mass, ofFinset_apply, mul_one]

theorem prob_ofFinset (u : Finset P) (c h) (p : P → Prop) [DecidablePred p] : (ofFinset u c h).prob {z | p z} = ∑ z ∈ u with p z, c z := by
  simp [prob, Set.indicator_apply, Finset.sum_filter]

theorem ae_ofFinset_iff (u : Finset P) (c h) {p : P → Prop} : (∀ᶠ z in (ofFinset u c h).ae, p z) ↔ ∀ z ∈ u, c z ≠ 0 → p z := by
  classical
  rw [ae_iff, prob_ofFinset, Finset.sum_eq_zero_iff_of_nonneg fun z m => h z (Finset.mem_filter.1 m).1]; simp [not_imp_comm]

variable (P) in
def uniform [Fintype P] : Weight P := ofFinset .univ fun _ => (Fintype.card P : ℝ)⁻¹

theorem uniform_apply [Fintype P] : uniform P f = (∑ z, f z) / Fintype.card P := by rw [uniform, ofFinset_apply, ← Finset.mul_sum, inv_mul_eq_div]

instance [Fintype P] [Nonempty P] : (uniform P).IsMean := ⟨by simp [uniform]⟩

@[fun_prop] theorem bdd_mass (v : P → Weight Q) [∀ z, (v z).IsMean] : Bdd fun z => (v z).mass := by simpa using Bdd.const 1
@[fun_prop] theorem bdd_prob (v : Weight Q) (s : P → Set Q) : Bdd fun z => v.prob (s z) := .of_mem fun _ => ⟨v.prob_nonneg _, v.prob_le_mass _⟩
@[fun_prop] theorem bdd_prob' (v : P → Weight Q) [∀ z, (v z).IsMean] (s : P → Set Q) : Bdd fun z => (v z).prob (s z) :=
  .of_mem fun _ => ⟨prob_nonneg .., prob_le_one ..⟩

theorem bdd_apply_of_mass (v : P → Weight Q) {f : P → Q → ℝ} (m : Bdd fun z => (v z).mass) (b : Bdd fun y : P × Q => f y.1 y.2) : Bdd fun z => v z (f z) :=
  b.elim fun C b => .of_abs_le (fun z => (v z).abs_le_mass_mul fun y => b (z, y)) (m.mul (.const C))

theorem bdd_apply (v : Weight Q) {f : P → Q → ℝ} (b : Bdd fun y : P × Q => f y.1 y.2) : Bdd fun z => v (f z) :=
  bdd_apply_of_mass (fun _ => v) (.const _) b

theorem bdd_apply' (v : P → Weight Q) [∀ z, (v z).IsMean] {f : P → Q → ℝ} (b : Bdd fun y : P × Q => f y.1 y.2) : Bdd fun z => v z (f z) :=
  bdd_apply_of_mass v (bdd_mass v) b

class KeepsBounds (F : (Q → ℝ) → ℝ) : Prop where
  out : ∃ v : Weight Q, F = v

instance (v : Weight Q) : KeepsBounds v := ⟨v, rfl⟩

@[fun_prop] theorem bdd_comp (F : (Q → ℝ) → ℝ) (f : P → Q → ℝ) [h : KeepsBounds F] (b : Bdd fun y : P × Q => f y.1 y.2) : Bdd fun z => F (f z) := by
  obtain ⟨v, rfl⟩ := h; exact v.bdd_apply b

class KeepsBounds₂ (F : α × (Q → ℝ) → ℝ) : Prop where
  out (a f C) : (∀ y, |f y| ≤ C) → |F (a, f)| ≤ C

instance (v : α → Weight Q) [∀ a, (v a).IsMean] : KeepsBounds₂ fun y => v y.1 y.2 := ⟨fun a _ _ => (v a).abs_le_const⟩

@[fun_prop] theorem bdd_comp₂ (F : α × (Q → ℝ) → ℝ) (f : P → α × (Q → ℝ)) [h : KeepsBounds₂ F] (b : Bdd fun y : P × Q => (f y.1).2 y.2) :
    Bdd fun z => F (f z) := b.imp fun _ b z => h.out _ _ _ fun y => b (z, y)

attribute [fun_prop] bdd_apply bdd_apply'

def bind (v : P → Weight Q) (m : Bdd fun z => (v z).mass := by fun_prop) : Weight Q :=
  ⟨w.1 ∘ₗ .pi fun z => (v z).1, fun _ b p => w.nonneg (fun z => (v z).nonneg p b) (bdd_apply_of_mass v m (b.comp _))⟩

@[simp] theorem bind_apply (v : P → Weight Q) (m f) : w.bind v m f = w fun z => v z f := rfl
theorem prob_bind (v : P → Weight Q) (m s) : (w.bind v m).prob s = w fun z => (v z).prob s := rfl

instance [w.IsMean] (v : P → Weight Q) [∀ z, (v z).IsMean] (m) : (w.bind v m).IsMean := ⟨show (w fun z => (v z).mass) = 1 by simp⟩

theorem ae_bind {v : P → Weight Q} {m} {p : Q → Prop} (h : ∀ᶠ z in w.ae, ∀ᶠ y in (v z).ae, p y) : ∀ᶠ y in (w.bind v m).ae, p y :=
  (ae_iff _).2 ((w.congr_ae (h.mono fun z => (v z).ae_iff.1) (.of_le (by simp) (fun _ => prob_le_mass ..) m)).trans (by simp))

def prod (v : Weight Q) : Weight (P × Q) := w.bind (fun z => v.map (z, ·)) (.const v.mass)

@[simp] theorem prod_apply (v : Weight Q) (f) : w.prod v f = w fun z => v fun y => f (z, y) := rfl
@[simp] theorem mass_prod (v : Weight Q) : (w.prod v).mass = w.mass * v.mass := w.const v.mass

instance [w.IsMean] (v : Weight Q) [v.IsMean] : (w.prod v).IsMean := ⟨by simp⟩

theorem prod_fst (v : Weight Q) [v.IsMean] : (w.prod v).map Prod.fst = w := ext (by simp)
theorem prod_snd [w.IsMean] (v : Weight Q) : (w.prod v).map Prod.snd = v := ext (by simp)

def pow : ∀ n, Weight (Fin n → P)
  | 0 => dirac Fin.elim0
  | n + 1 => (w.prod (pow n)).map fun y => Fin.cons y.1 y.2

@[simp] theorem pow_zero_apply (f) : w.pow 0 f = f Fin.elim0 := rfl
theorem pow_succ_apply (n f) : w.pow (n + 1) f = w fun z => w.pow n fun y => f (Fin.cons z y) := rfl

theorem pow_succ_apply' (n f) : w.pow (n + 1) f = w.pow n fun y => w fun z => f (Fin.snoc y z) := by
  induction n with
  | zero => exact w.congr fun z => congrArg f (funext fun k => by rw [Subsingleton.elim (α := Fin 1) k 0]; rfl)
  | succ n h => rw [pow_succ_apply, w.pow_succ_apply n]; simp only [h, Fin.cons_snoc_eq_snoc_cons]

theorem pow_prod {n} (f : Fin n → P → ℝ) : (w.pow n fun y => ∏ k, f k (y k)) = ∏ k, w (f k) := by
  induction n with
  | zero => rfl
  | succ n h => simp only [pow_succ_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, const_mul, mul_const, h]

@[simp] theorem mass_pow (n) : (w.pow n).mass = w.mass ^ n := by simpa using w.pow_prod (n := n) fun _ _ => 1

variable [w.IsMean] {n : ℕ}

instance : (w.pow n).IsMean := ⟨by simp⟩

theorem pow_prod_finset (u : Finset (Fin n)) (f : Fin n → P → ℝ) : (w.pow n fun y => ∏ k ∈ u, f k (y k)) = ∏ k ∈ u, w (f k) := by
  simpa [apply_ite w, ite_apply] using w.pow_prod fun k => if k ∈ u then f k else fun _ => 1

theorem pow_eval (k : Fin n) : (w.pow n fun y => f (y k)) = w f := by simpa using w.pow_prod_finset {k} fun _ => f

@[simp] theorem map_pow_eval (k : Fin n) : (w.pow n).map (· k) = w := ext fun f => w.pow_eval f k

theorem pow_mul_eval (g : P → ℝ) {j k : Fin n} (h : j ≠ k) : (w.pow n fun y => f (y j) * g (y k)) = w f * w g := by
  simpa [Finset.prod_pair h, h.symm] using w.pow_prod_finset {j, k} fun i => if i = j then f else g

theorem ae_pow {p : P → Prop} (h : ∀ᶠ z in w.ae, p z) : ∀ᶠ y in (w.pow n).ae, ∀ k, p (y k) :=
  eventually_all.2 fun k => by rwa [← w.map_pow_eval k] at h

end RankTwoForms.Weight
