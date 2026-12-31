import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.AlgebraicLimits
import Gln.GaussianModel.SteinbergForms.Local.Residue.Main

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {S T α μ κ : Type} {A : Subalgebra Cl (S → Cl)} {Y : Set S} {u : α → S → Cl} {ε B N : ℝ}

variable (μ) in
def cube : Set (μ → Cl) := {x | ∀ j, ‖x j‖ ≤ 1}

variable (μ) in
def tate : Subalgebra Cl ((μ → Cl) → Cl) := closed (cube μ) (ring fun j x => x j)

variable (u μ) in
def amb (j : μ ⊕ α) (p : S × (μ → Cl)) : Cl := Sum.elim p.2 (u · p.1) j

variable (Y u μ) in
def fam : Subalgebra Cl (S × (μ → Cl) → Cl) := regular (Y ×ˢ cube μ) (amb μ u)

theorem coord_mem (j) : (fun x => x j) ∈ tate μ := closed.of_mem (Algebra.subset_adjoin ⟨j, rfl⟩) fun _ m => m j

theorem eval_mem (p : MvPolynomial μ Cl) : (eval · p) ∈ tate μ := eval_mem_alg coord_mem p

theorem tate_near {f} (h : f ∈ tate μ) (p : 0 < ε) : ∃ g : MvPolynomial μ Cl, ∀ x ∈ cube μ, ‖eval x g - f x‖ ≤ ε := by
  obtain ⟨g, m, k⟩ := closed.near h p
  obtain ⟨F, e⟩ := exists_of_mem_ring m
  exact ⟨F, fun x m => e x ▸ k x m⟩

abbrev spec (u : α → S → Cl) (y : S) : MvPolynomial μ (MvPolynomial α Cl) →+* MvPolynomial μ Cl := map (eval (u · y))

theorem eval_spec (y x) (F : MvPolynomial (μ ⊕ α) Cl) : eval x (spec u y (sumAlgEquiv Cl μ α F)) = eval (Sum.elim x (u · y)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ j a => simp only [map_mul, a]; cases j <;> simp

theorem fam_near {f} (h : f ∈ fam μ Y u) (p : 0 < ε) : ∃ F, ∀ y ∈ Y, ∀ x ∈ cube μ, ‖eval x (spec u y F) - f (y, x)‖ ≤ ε := by
  obtain ⟨g, m, k⟩ := closed.near (regular.closed h) p
  obtain ⟨F, e⟩ := exists_of_mem_ring m
  exact ⟨sumAlgEquiv Cl μ α F, fun y a x b => by rw [eval_spec]; have := k (y, x) ⟨a, b⟩; rwa [← e] at this⟩

theorem fam_fibre {f y} (h : f ∈ fam μ Y u) (m : y ∈ Y) : (fun x => f (y, x)) ∈ tate μ :=
  closed.comp (regular.closed h) (fun _ k => ⟨m, k⟩) (Sum.rec coord_mem fun a => closed.const (u a y))

theorem fam_coord (j) : (fun p => p.2 j) ∈ fam μ Y u := regular.gen (u := amb μ u) (a := .inl j) fun _ m => m.2 j

theorem ring_le_fam (h : Saturated Y u) : ring (amb μ u) ≤ fam μ Y u := ring_le_regular (Sum.rec (fun j _ m => m.2 j) fun a _ m => h.le a _ m.1)

def value (u : α → S → Cl) (s) (y : S) : polysIn u s →+* Cl := (Pi.evalRingHom _ y).comp (polysIn u s).val.toRingHom

@[simp] theorem value_apply (s y f) : value u s y f = f.1 y := rfl

theorem fam_over {f} (h : f ∈ fam μ Y u) : ∀ᶠ s in atTop, ∀ ε > 0, ∃ F, ∀ y ∈ Y, ∀ x ∈ cube μ, ‖eval x (map (value u s y) F) - f (y, x)‖ ≤ ε := by
  obtain ⟨t, h⟩ := Eventually.exists h
  filter_upwards [eventually_ge_atTop (t.1, t.2.toRight)] with s l ε p
  obtain ⟨g, m, k⟩ := h.2 ε p
  suffices ∃ F, ∀ y x, eval x (map (value u s y) F) = g (y, x) from let ⟨F, e⟩ := this; ⟨F, fun y a x b => e y x ▸ k _ ⟨a, b⟩⟩
  clear k
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨j | a, m, rfl⟩ := m
    exacts [⟨X j, by simp [amb]⟩, ⟨C ⟨u a, Algebra.subset_adjoin ⟨a, l.2 (by simpa), rfl⟩⟩, by simp [amb]⟩]
  | algebraMap r => exact ⟨C (algebraMap s.1.field _ ⟨r, l.1 r.2⟩), fun _ _ => by rw [map_C, eval_C]; rfl⟩
  | add _ _ _ _ a b => exact a.elim fun F a => b.elim fun G b => ⟨F + G, fun _ _ => by simp only [map_add, a, b]; rfl⟩
  | mul _ _ _ _ a b => exact a.elim fun F a => b.elim fun G b => ⟨F * G, fun _ _ => by simp only [map_mul, a, b]; rfl⟩

open Topology in
theorem fam_unif {f} (s : Saturated Y u) (h : f ∈ fam μ Y u) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ cube μ, ∀ x' ∈ cube μ, (∀ j, ‖x j - x' j‖ ≤ δ) → ‖f (y, x) - f (y, x')‖ ≤ ε := by
  obtain ⟨g, m, k⟩ := closed.near (regular.closed h) p
  obtain ⟨F, e⟩ := exists_of_mem_ring m
  obtain ⟨t, L, q, l⟩ := exists_lipschitz F
  filter_upwards [Ioo_mem_nhdsGT (div_pos p q)] with δ o y m x a x' b d
  refine near_trans (norm_sub_rev (g _) _ ▸ k (y, x) ⟨m, a⟩) (near_trans ?_ (k (y, x') ⟨m, b⟩))
  rw [← e, ← e]
  exact ((l _ (Sum.rec b (s.le · y m))).2 _ (Sum.rec a (s.le · y m)) δ o.1.le (Sum.rec (fun j _ => d j) (by simp [amb, o.1.le]))).trans ((le_div_iff₀' q).1 o.2.le)

def Small (U : Set (μ → Cl)) (B : ℝ) (f : MvPolynomial μ Cl) : Prop := ∀ x ∈ U, ‖eval x f‖ ≤ B

def zone (e : κ → (μ → Cl) → Cl) : Set (μ → Cl) := {x ∈ cube μ | ∀ j, ‖e j x‖ ≤ 1}

variable {f : MvPolynomial μ Cl}

theorem Small.nonneg (h : Small (cube μ) N f) : 0 ≤ N := (norm_nonneg _).trans (h 0 fun _ => by simp)

theorem Small.mono {U} (h : Small U N f) (l : N ≤ B) : Small U B f := fun x m => (h x m).trans l

theorem eventually_small (f : MvPolynomial μ Cl) : ∀ᶠ N in atTop, Small (cube μ) N f := closed.bdd (eval_mem f)

theorem norm_aeval (x : μ → Cl) (f : MvPolynomial μ Cl) : ‖aeval (algebraMap Cl ℂ_[ℓ] ∘ x) f‖ = ‖eval x f‖ := by
  rw [aeval_algebraMap_apply, norm_algebraMap']; rfl

theorem continuous_aeval' (f : MvPolynomial μ Cl) : Continuous fun x : μ → ℂ_[ℓ] => aeval x f := by
  simpa [aeval_def] using continuous_eval (map (algebraMap Cl ℂ_[ℓ]) f)

variable [Finite μ] [Finite κ]

theorem dense_zone (E : κ → MvPolynomial μ Cl) {K : Set (μ → ℂ_[ℓ])} (c : IsClosed K) (h : ∀ x ∈ zone fun j x => eval x (E j), algebraMap Cl _ ∘ x ∈ K)
    {x} (a : ∀ j, ‖x j‖ ≤ 1) (b : ∀ j, ‖aeval x (E j)‖ ≤ 1) : x ∈ K := by
  by_contra n
  have o {f : (μ → ℂ_[ℓ]) → ℂ_[ℓ]} (c : Continuous f) (l : ‖f x‖ ≤ 1) : ∀ᶠ x in nhds x, ‖f x‖ ≤ 1 :=
    ((c.sub (continuous_const (y := f x))).norm.tendsto' x 0 (by simp)).eventually_le_const one_pos |>.mono fun _ k => le_of_near k l
  obtain ⟨y, n, a, b⟩ := (DenseRange.piMap fun _ : μ => Leaf.InC.dense (K := Cl)).mem_nhds <| (c.isOpen_compl.eventually_mem n).and <|
    (eventually_all.2 fun j => o (continuous_apply j) (a j)).and (eventually_all.2 fun j => o (continuous_aeval' _) (b j))
  exact n (h y ⟨fun j => norm_toC (y j) ▸ a j, fun j => norm_aeval y (E j) ▸ b j⟩)

theorem Small.dense {E : κ → MvPolynomial μ Cl} (h : Small (zone fun j x => eval x (E j)) B f) {x : μ → ℂ_[ℓ]} (a : ∀ j, ‖x j‖ ≤ 1)
    (b : ∀ j, ‖aeval x (E j)‖ ≤ 1) : ‖aeval x f‖ ≤ B :=
  dense_zone E (isClosed_le (continuous_aeval' f).norm continuous_const) (fun x m => (norm_aeval x f).trans_le (h x m)) a b

variable {R : Type} [CommRing R] {χ : R →+* Cl}

omit [Finite μ] in
theorem exists_primitive (s : ∀ c, ‖c‖ ≤ 1 → ∃ r, χ r = c) (f : MvPolynomial μ Cl) : ∃ d g, f = f.coeff d • map χ g := by
  obtain rfl | z := eq_or_ne f 0; · exact ⟨0, 0, by simp⟩
  obtain ⟨d, m, l⟩ := f.support.exists_max_image (‖f.coeff ·‖) (by simpa)
  obtain ⟨g, e⟩ : (f.coeff d)⁻¹ • f ∈ range (map χ) := mem_range_map_iff_coeffs_subset.2 fun c k => by
    obtain ⟨j, o, rfl⟩ := mem_coeffs_iff.1 k
    exact s _ (by simpa using inv_mul_le_one_of_le₀ (l j (support_smul o)) (norm_nonneg _))
  exact ⟨d, g, by rw [e, smul_inv_smul₀ (mem_support_iff.1 m)]⟩

omit [Finite μ] in
open Residue in
theorem eval_map_integers_eq_aeval {ψ : R →+* ValuationIntegers} (e : ∀ r, ι₀ (ψ r) = algebraMap Cl _ (χ r)) (x : μ → ValuationIntegers) (g) :
    ι₀ (eval x (map ψ g)) = aeval (fun j => ι₀ (x j)) (map χ g) := by
  induction g using MvPolynomial.induction_on <;> simp [*, -eval_map]

theorem Small.exists_smul (h : Small (cube μ) N f) (b : ∀ r, ‖χ r‖ ≤ 1) (s : ∀ c, ‖c‖ ≤ 1 → ∃ r, χ r = c) : ∃ t g, ‖t‖ ≤ N ∧ f = (t : Cl) • map χ g := by
  obtain ⟨d, g, e⟩ := exists_primitive s f
  refine ⟨_, g, le_of_not_gt fun l => ?_, e⟩
  have p := h.nonneg.trans_lt l
  obtain ⟨ψ, k⟩ := Residue.ValuationIntegers.exists_hom χ b
  obtain ⟨c, c₀, c₁⟩ := Residue.exists_norm_between (lt_max_of_lt_left one_half_pos) (max_lt one_half_lt_one ((div_lt_one p).2 l))
  obtain ⟨t, E⟩ := Residue.ValuationIntegers.exists_eq ((norm_toC c).trans_le c₁.le)
  have := Residue.ValuationIntegers.gauss (t := t) (map ψ g) (fun x => by
    rw [Residue.ValuationIntegers.dvd_iff, eval_map_integers_eq_aeval k, E, norm_toC]
    refine Small.dense (E := Empty.elim) (fun x m => ?_) (fun _ => Residue.ValuationIntegers.norm_le _) nofun
    refine le_trans ((le_div_iff₀' p).2 ?_) (le_of_max_le_right c₀.le)
    rw [← norm_mul, ← smul_eval, ← e]; exact h x m.1) d
  have o : χ (g.coeff d) = 1 := mul_left_cancel₀ (norm_pos_iff.1 p) (by simpa [coeff_map] using congr(($e).coeff d).symm)
  rw [Residue.ValuationIntegers.dvd_iff, coeff_map, k, o, E, norm_toC] at this
  exact c₁.not_ge (by simpa using this)

theorem Small.coeff (h : Small (cube μ) N f) (d) : ‖f.coeff d‖ ≤ N := by
  obtain ⟨t, g, l, rfl⟩ := h.exists_smul (χ := (Residue.under fun _ : Unit => .id Cl).subtype) (·.2 ()) fun c l => ⟨⟨c, fun _ => l⟩, rfl⟩
  rw [coeff_smul, coeff_map, norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) ((g.coeff d).2 ())).trans l

end SteinbergForms.Filling.Cells.Mass
