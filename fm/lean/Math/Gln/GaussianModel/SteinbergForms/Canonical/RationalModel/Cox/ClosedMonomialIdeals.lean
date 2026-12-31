import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.ConvergentOrders

namespace SteinbergForms.Filling.Cox

open Poles Lifting Finset Filter Topology Submodule
open AddMonoidAlgebra (single lsingle single_mul_single)
open Exp (order term)
open scoped NNReal NNRat

noncomputable section

variable {n q : ℕ} {M M' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M'] {sec : Poles n → Submodule ℚ M} {sec' : Poles n → Submodule ℚ M'}
  {D E : Poles n} {φ ψ : Val n → ℝ≥0} {w : Weight}

abbrev Loss := Set.Iio (1 : ℚ≥0)

instance : Inhabited Loss := ⟨0, by simp⟩

structure Within (D : Poles n) (φ : Val n → ℝ≥0) (e : Exp n) : Prop where
  deg : 0 ≤ deg (D - ofExp e)
  le : φ ≤ order fun _ : Unit => e

variable (sec D φ) in
def above : Submodule ℚ M := ⨆ e : Subtype (Within D φ), sec (D - ofExp e.1)

variable (sec D φ) in
def closure : Submodule ℚ M := ⨅ κ : Loss, above sec D ((κ.1 : ℝ≥0) • φ)

theorem mem_closure {a} : a ∈ closure sec D φ ↔ ∀ κ : Loss, a ∈ above sec D ((κ.1 : ℝ≥0) • φ) := mem_iInf _

theorem le_above {e} (h : Within D φ e) : sec (D - ofExp e) ≤ above sec D φ := le_iSup_of_le ⟨e, h⟩ le_rfl

theorem above_anti : Antitone (above sec D) := fun _ _ l => iSup_le fun e => le_above ⟨e.2.1, l.trans e.2.2⟩

theorem closure_anti : Antitone (closure sec D) := fun _ _ l => iInf_mono fun _ => above_anti (smul_le_smul_of_nonneg_left l zero_le)

theorem loss_le (κ : Loss) : (κ.1 : ℝ≥0) • φ ≤ φ := fun _ => mul_le_of_le_one_left zero_le (show (κ.1 : ℝ≥0) ≤ 1 from mod_cast (Set.mem_Iio.1 κ.2).le)

theorem above_le_closure : above sec D φ ≤ closure sec D φ := le_iInf fun κ => above_anti (loss_le κ)

theorem le_above_zero (h : 0 ≤ deg D) : sec D ≤ above sec D 0 := by simpa using le_above (sec := sec) (D := D) (e := 0) ⟨by simpa, zero_le⟩

theorem ofExp_nonneg (e : Exp n) : 0 ≤ ofExp e := fun k i => (e k i).2

theorem above_le (h : Monotone sec) : above sec D φ ≤ sec D := iSup_le fun _ => h (sub_le_self _ (ofExp_nonneg _))

theorem closure_le (h : Monotone sec) : closure sec D φ ≤ sec D := iInf_le_of_le default (above_le h)

theorem map_above (f : M →+ M') (h : ∀ D, ∀ a ∈ sec D, f a ∈ sec' D) {a} (m : a ∈ above sec D φ) : f a ∈ above sec' D φ :=
  iSup_le (a := (above sec' D φ).comap f.toRatLinearMap) (fun (e : Subtype (Within D φ)) a (m : a ∈ sec _) => mem_comap.2 (le_above e.2 (h (D - ofExp e.1) a m))) m

theorem map_closure (f : M →+ M') (h : ∀ D, ∀ a ∈ sec D, f a ∈ sec' D) {a} (m : a ∈ closure sec D φ) : f a ∈ closure sec' D φ :=
  mem_closure.2 fun κ => map_above f h (mem_closure.1 m κ)

theorem exists_finset (D : Poles n) (φ) (κ : Loss) : ∃ s : Finset (Exp n), (∀ f ∈ s, Within D ((κ.1 : ℝ≥0) • φ) f) ∧ ∀ e, Within D φ e → ∃ f ∈ s, f ≤ e := by
  classical
  have lt : (κ.1 : ℝ≥0) < 1 := mod_cast Set.mem_Iio.1 κ.2
  have round (x : ℝ≥0) : ∃ r : ℚ≥0, κ.1 * x ≤ r ∧ ∀ᶠ y in 𝓝 x, (r : ℝ≥0) ≤ y := by
    obtain rfl | p := eq_zero_or_pos x; · exact ⟨0, by simp⟩
    obtain ⟨r, a, b⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (mul_lt_of_lt_one_left p lt))
    lift r to ℚ≥0 using Rat.cast_nonneg.1 ((NNReal.coe_nonneg _).trans a.le)
    exact ⟨r, NNReal.coe_le_coe.1 a.le, eventually_ge_nhds (NNReal.coe_lt_coe.1 b)⟩
  choose r le near using round
  have c : IsCompact (Set.Icc 0 (fun k _ => Real.toNNReal (deg D k)) ∩ ⋂ v, {x : Fin 2 → Fin n → ℝ≥0 | φ v ≤ ∑ k, ∑ i, x k i * v.1 k i}) :=
    isCompact_Icc.inter_right (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨t, m, cover⟩ := c.elim_nhds_subcover (fun x => {y | ∀ k i, r (x k i) ≤ y k i}) fun x _ => eventually_all.2 fun k => eventually_all.2 fun i =>
    ((continuous_apply_apply k i).tendsto x).eventually (near _)
  have mono {e f : Exp n} (l : f ≤ e) (h : 0 ≤ deg (D - ofExp e)) : 0 ≤ deg (D - ofExp f) := h.trans fun k => by
    simp only [deg_apply, Pi.sub_apply, ofExp_apply]; gcongr; exact l ..
  refine ⟨{f ∈ t.image fun x k i => r (x k i) | Within D _ f}, fun _ h => (mem_filter.1 h).2, fun e h => ?_⟩
  obtain ⟨x, i, l⟩ := Set.mem_iUnion₂.1 (@cover (e · ·) ⟨⟨zero_le, fun k i => Real.le_toNNReal_iff_coe_le (r := e k i) (Rat.cast_nonneg.2 <|
    (e.deg k).2.trans (by simpa using h.1 k)) |>.2 (Rat.cast_le (K := ℝ) (p := e k i).2 <| le_trans (b := (e.deg k : ℚ)) (NNRat.coe_le_coe.2
      (single_le_sum (f := e k) (fun _ _ => zero_le) (mem_univ i))) (by simpa using h.1 k))⟩, Set.mem_iInter.2 fun v => (h.2 v).trans ciInf_const.le⟩)
  replace l : (fun k i => r (x k i)) ≤ e := fun k i => NNRat.cast_le.1 (l k i)
  refine ⟨_, mem_filter.2 ⟨mem_image_of_mem _ i, mono l h.1, fun v => le_trans ?_ ciInf_const.ge⟩, l⟩
  refine (mul_le_mul_right (Set.mem_iInter.1 (m x i).2 v) _).trans ?_
  simp only [mul_sum, ← mul_assoc]; gcongr; exact le _

theorem exists_finset_loss (mono : Monotone sec) (D : Poles n) (φ) (κ : Loss) : ∃ (μ : Loss) (s : Finset (Exp n)), (∀ f ∈ s, Within D ((κ.1 : ℝ≥0) • φ) f) ∧
    ∀ ν : Loss, ∀ a ∈ above sec D ((ν.1 : ℝ≥0) • φ), ∃ y : s → M, (∀ e : s, y e ∈ sec (D - ofExp e.1)) ∧ (μ ≤ ν → ∑ e, y e = a) := by
  obtain ⟨μ, a, b⟩ := exists_between (Set.mem_Iio.1 κ.2)
  obtain ⟨s, within, cover⟩ := exists_finset D ((μ : ℝ≥0) • φ) ⟨_, (div_lt_one (pos_of_gt a)).2 a⟩
  refine ⟨⟨μ, b⟩, s, by simpa only [smul_smul, ← NNRat.cast_mul, div_mul_cancel₀ _ (pos_of_gt a).ne'] using within, fun ν x m => ?_⟩
  by_cases le : μ ≤ ν; swap; exact ⟨0, fun _ => zero_mem _, (le · |>.elim)⟩
  have : above sec D ((ν.1 : ℝ≥0) • φ) ≤ ⨆ e : s, sec (D - ofExp e.1) := iSup_le fun e => by
    obtain ⟨f, i, k⟩ := cover e.1 ⟨e.2.1, le_trans (fun v => mul_le_mul_left (NNRat.cast_le (K := ℝ≥0).2 le) (φ v)) e.2.2⟩
    exact le_iSup_of_le ⟨f, i⟩ (mono (sub_le_sub_left (show ofExp f ≤ ofExp e.1 from fun a b => NNRat.coe_le_coe.2 (k a b)) D))
  obtain ⟨y, k, e⟩ := (mem_iSup_iff_exists_finsupp ..).1 (this m)
  exact ⟨y, k, fun _ => by rwa [Finsupp.sum_fintype _ _ (by simp)] at e⟩

variable {A : Cox n} {a b : A.R} {V V' V'' : Poles n → Submodule ℚ A.R}

theorem above_mul (h : a ∈ above A.sec D φ) (k : b ∈ above A.sec E ψ) : a * b ∈ above A.sec (D + E) (φ + ψ) := by
  refine mul_le.1 ?_ _ h _ k
  simp only [above, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun f e => ?_
  have s : D + E - ofExp (e.1 + f.1) = D - ofExp e.1 + (E - ofExp f.1) := by rw [map_add]; abel
  exact le_iSup_of_le ⟨e.1 + f.1, by rw [s, map_add]; exact add_nonneg e.2.1 f.2.1, order_add e.1 f.1 ▸ add_le_add e.2.2 f.2.2⟩
    (s.symm ▸ mul_le.2 fun _ h _ => A.mul_mem h)

theorem closure_mul (h : a ∈ closure A.sec D φ) (k : b ∈ closure A.sec E ψ) : a * b ∈ closure A.sec (D + E) (φ + ψ) :=
  mem_closure.2 fun κ => smul_add (κ.1 : ℝ≥0) φ ψ ▸ above_mul (mem_closure.1 h κ) (mem_closure.1 k κ)

theorem single_of_above (d : ∀ k, deg D k = w k) (m : a ∈ above A.sec D φ) : single D a ∈ A.form w φ :=
  iSup_le (a := (A.form w φ).comap (lsingle D)) (fun e _ m => single_mem_form e.1 m (fun k => by simpa [d] using e.2.1 k) d e.2.2) m

theorem coeff_mem {s} (m : s ∈ A.form w φ) (D) : s.coeff D ∈ above A.sec D φ := by
  induction m using span_induction with
  | zero => simp
  | add _ _ _ _ h k => simpa using add_mem h k
  | smul c _ _ h => simpa using smul_mem _ c h
  | mem _ m =>
    obtain ⟨E, e, a, m, p, -, o, rfl⟩ := m
    obtain rfl | z := eq_or_ne (E + ofExp e) D
    · exact le_above (e := e) ⟨by simpa, o⟩ (by simpa)
    · simp [z]

variable [NeZero n] in
theorem exists_above {N M : ℕ} (P : Fin (N + 1) → Exp n) (Q : Fin (M + 1) → Exp n) {d} (hP : ∀ j, (P j).deg = d) (hQ : ∀ j k, (Q j).deg k < w k)
    (hD : ∀ k, deg D k = (w + (N + 2) • d) k) (m : a ∈ closure A.sec D (order Q + (N + 2) • order P)) (κ : Loss) :
    ∃ t : _ → A.R, (∀ j, t j ∈ above A.sec (D - ofExp (P j)) ((κ.1 : ℝ≥0) • (order Q + (N + 1) • order P))) ∧ ∑ j, t j = a := by
  obtain ⟨t, h, e⟩ := (Canonical.Limit.closed A).generates P Q hP hQ ↑(fun _ : ℕ => (single D a : A.Sum))
    ((mem_iInf _).2 fun κ => Canonical.Limit.mem_eventualSubmodule.2 (.of_forall fun _ => single_of_above hD (mem_closure.1 m κ)))
  choose s z k using fun j => (mem_iInf _).1 (h j) κ
  obtain rfl := funext z
  obtain ⟨i, e, h⟩ := ((Germ.coe_eq.1 (e.trans (Canonical.Limit.coe_sum ..))).and (eventually_all.2 k)).exists
  exact ⟨_, fun j => coeff_mem (h j) _, by simpa [neg_add_eq_sub] using congr(AddMonoidAlgebra.coeff $e.symm D)⟩

variable (w V) in
def graded : Submodule ℚ A.Sum := ⨆ D : {D : Poles n // ∀ k, deg D k = w k}, (V D).map (lsingle D.1)

theorem single_total {ι : Type} (s : Finset ι) (t : ι → A.R) : single D (∑ i ∈ s, t i) = ∑ i ∈ s, single D (t i) := map_sum (lsingle (R := ℚ) D) t s

theorem single_graded (d : ∀ k, deg D k = w k) (m : a ∈ V D) : single D a ∈ graded w V := mem_iSup_of_mem ⟨D, d⟩ ⟨a, m, rfl⟩

theorem graded_le {T : Submodule ℚ A.Sum} (h : ∀ D, (∀ k, deg D k = w k) → ∀ a ∈ V D, single D a ∈ T) : graded w V ≤ T :=
  iSup_le fun D => map_le_iff_le_comap.2 (h D D.2)

@[elab_as_elim] theorem graded_induction {p : A.Sum → Prop} {s} (m : s ∈ graded w V) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (h : ∀ D, ∀ a ∈ V D, p (single D a)) : p s := iSup_induction _ (motive := p) m (by rintro D _ ⟨a, m, rfl⟩; exact h D.1 a m) zero add

theorem graded_mono (h : ∀ D, 0 ≤ deg D → V D ≤ V' D) : graded w V ≤ graded w V' :=
  graded_le fun D d _ m => single_graded d (h D (fun k => d k ▸ (w k).2) m)

theorem graded_mul {v s t} (h : ∀ {D E a b}, a ∈ V D → b ∈ V' E → a * b ∈ V'' (D + E)) (p : s ∈ graded w V) (k : t ∈ graded v V') : s * t ∈ graded (w + v) V'' :=
  graded_le (T := (graded _ V'').comap (.mulRight ℚ t)) (fun D d a x => graded_le (T := (graded _ V'').comap (.mulLeft ℚ (single D a)))
    (fun E e b y => by simpa using single_graded (w := w + v) (by simp [d, e]) (h x y)) k) p

attribute [irreducible] above closure graded

theorem deg_term (t : ℚ≥0) (i : Fin n) : (t • term q i).deg = t • ![(q : ℚ≥0), 1] := by ext k; fin_cases k <;> simp [Exp.deg, term, ← mul_sum]

def Incidence {R : Type} [Ring R] [Algebra ℚ R] (sec : Poles n → Submodule ℚ R) (form : Poles n → (Val n → ℝ≥0) → Submodule ℚ R) (low : Bool → ℚ≥0 → R → Prop)
    (q N : ℕ) (δ : ℚ≥0) (i : Fin n) : Prop := letI F := ofExp (((N + 1) * δ) • term q i)
  ∃ (c : Fin n → R) (σ : Bool → R), (∀ k, c k ∈ form (F - ofExp (δ • term q k)) (order fun j => (N * δ) • term q j)) ∧
    (∀ p, σ p ∈ sec F ∧ low p (q * (N + 1) * δ) (σ p)) ∧ ∑ k ∈ {i}ᶜ, c k + ∑ p, σ p = 1

variable (A q) in
structure Sides where
  mono : Monotone A.sec
  skoda {N M : ℕ} (P : Fin (N + 1) → Exp n) (Q : Fin (M + 1) → Exp n) {d w : Weight} {D : Poles n} : (∀ j, (P j).deg = d) → (∀ j k, (Q j).deg k < w k) →
    (∀ k, deg D k = (w + (N + 2) • d) k) → ∀ a ∈ closure A.sec D (order Q + (N + 2) • order P),
      ∃ t : _ → A.R, (∀ j, t j ∈ closure A.sec (D - ofExp (P j)) (order Q + (N + 1) • order P)) ∧ ∑ j, t j = a
  low : Bool → ℚ≥0 → Submodule ℚ A.R
  low_zero (p D) : A.sec D ≤ low p 0
  low_anti (p) : Antitone (low p)
  low_mul {p s t} {a b : A.R} : a ∈ low p s → b ∈ low p t → a * b ∈ low p (s + t)
  ϖ : A.R
  ϖ_mem : ϖ ∈ A.sec 0
  ϖ_comm (a : A.R) : Commute ϖ a
  divide {D : Poles n} {a : A.R} : a ∈ A.sec D → (∀ p, a ∈ low p 1) → ∃ b ∈ A.sec D, ϖ * b = a
  N : ℕ
  incidence : ∀ ε > 0, ∃ δ : ℚ≥0, 0 < δ ∧ δ < ε ∧ ∀ i, Incidence A.sec (closure A.sec) (fun p t => (· ∈ low p t)) q N δ i

namespace Sides

variable (γ : A.Sides q)

include γ in
theorem closure_zero (h : 0 ≤ deg D) : closure A.sec D 0 = A.sec D := (closure_le γ.mono).antisymm ((le_above_zero h).trans above_le_closure)

variable [NeZero n]

abbrev scheme : Scheme n := { A.scheme with
  form w φ := graded w (closure A.sec · φ)
  form_anti _ _ _ l := graded_mono fun _ _ => closure_anti l
  mul_mem := graded_mul closure_mul
  mono_mem e := single_graded (by simp) (above_le_closure (le_above (e := e) ⟨by simp, le_rfl⟩ (by simpa using A.one_mem)))
  generates {N _} P Q d w hP hQ s m := by
    suffices h : graded _ _ ≤ (Submodule.pi .univ fun _ => graded (w + (N + 1) • d) (closure A.sec · (order Q + (N + 1) • order P))).map
        (∑ j, LinearMap.mulLeft ℚ (single (ofExp (P j)) 1 : A.Sum) ∘ₗ .proj j) from
      let ⟨t, a, e⟩ := h m; ⟨t, fun j => a j trivial, by simpa using e.symm⟩
    refine graded_le fun D hD a m => ?_
    obtain ⟨t, h, rfl⟩ := γ.skoda P Q hP hQ hD a m
    exact ⟨fun j => single (D - ofExp (P j)) (t j), fun j _ => single_graded (fun k => by simp [hD, hP]; ring) (h j),
      by simp [single_total]⟩ }

@[simp] theorem sec_eq (w) : γ.scheme.sec w = A.form w 0 := by
  change graded w (closure A.sec · 0) = _
  refine le_antisymm (graded_le fun D d a m => single_mem (closure_le (sec := A.sec) (D := D) γ.mono m) d) (span_le.2 ?_)
  rintro _ ⟨D, e, a, m, p, d, o, rfl⟩
  exact single_graded d (above_le_closure (le_above (e := e) ⟨by simpa, o⟩ (by simpa)))

abbrev cut : γ.scheme.Cut q where
  ϖ := single 0 γ.ϖ
  ϖ_mem := (γ.sec_eq 0).ge (single_mem γ.ϖ_mem (by simp))
  ϖ_comm := AddMonoidAlgebra.single_commute (fun _ => .all ..) γ.ϖ_comm
  ideal p t w := graded w (A.sec · ⊓ γ.low p t)
  ideal_zero p _ := le_antisymm (graded_mono (V := (A.sec · ⊓ γ.low p 0)) (V' := (closure A.sec · 0)) fun _ h => inf_le_left.trans (γ.closure_zero h).ge)
    (graded_mono (V' := (A.sec · ⊓ γ.low p 0)) (V := (closure A.sec · 0)) fun D h => (γ.closure_zero h).trans_le (le_inf le_rfl (γ.low_zero p D)))
  ideal_anti p _ _ _ l := graded_mono fun _ _ => inf_le_inf_left _ (γ.low_anti p l)
  mul_mem h k := by refine graded_mul ?_ h k; exact fun h k => ⟨A.mul_mem h.1 k.1, γ.low_mul h.2 k.2⟩
  cover {p w v _ _} h k := by
    refine (graded_le (V := fun D => A.sec D ⊓ ⨅ p, γ.low p 1) (T := (γ.scheme.sec (w + v)).map (.mulLeft ℚ (single 0 γ.ϖ))) (fun D d a m => ?_)
      (graded_mul (V := (A.sec · ⊓ γ.low p 1)) (V' := (A.sec · ⊓ γ.low (!p) 1)) (fun h k => ⟨A.mul_mem h.1 k.1, (mem_iInf _).2 fun r => ?_⟩) h k)).imp fun _ => And.imp_right .symm
    · obtain ⟨b, i, rfl⟩ := γ.divide m.1 ((mem_iInf _).1 m.2)
      exact ⟨_, (γ.sec_eq _).ge (single_mem i d), by simp⟩
    · obtain rfl | rfl := Bool.eq_or_eq_not r p
      · simpa using γ.low_mul h.2 (γ.low_zero _ _ k.1)
      · simpa using γ.low_mul (γ.low_zero _ _ h.1) k.2
  incidence := ⟨γ.N, fun ε p => (γ.incidence ε p).imp fun δ h => ⟨h.1, h.2.1, fun i => by
    obtain ⟨c, σ, m, k, e⟩ := h.2.2 i
    have d (t : ℚ≥0) : t • (term q i).deg = (t • term q i).deg := by ext; simp [Exp.deg, Finset.mul_sum]
    simp only [d]
    generalize z : ofExp (((γ.N + 1) * δ) • term q i) = F at m k
    refine ⟨fun k => single (F - ofExp (δ • term q k)) (c k), fun k => single_graded (fun _ => by simp [← z, deg_term, -Matrix.smul_cons]; ring) (m k), ?_⟩
    convert sum_mem (t := univ) fun p _ => mem_iSup_of_mem (p := fun p => graded _ (A.sec · ⊓ γ.low p _)) p
      (single_graded (D := F) (w := (((γ.N + 1) * δ) • term q i).deg) (by simp [← z]) (k p)) using 1
    rw [sub_eq_iff_eq_add']
    exact (congrArg (single F) e.symm).trans ((AddMonoidAlgebra.single_add ..).trans (congrArg₂ _ ((single_total ..).trans
      (sum_congr rfl fun _ _ => by simp)) (single_total ..)))⟩⟩

end Sides

end

end SteinbergForms.Filling.Cox
