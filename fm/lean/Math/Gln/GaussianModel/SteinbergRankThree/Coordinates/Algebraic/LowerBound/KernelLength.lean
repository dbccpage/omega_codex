import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.SquareMatricesCost
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Ideals
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass RankTwoForms Half ValuedField Lin.Sub Lam Many.Length Matrix MulOpposite
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Finite α] {Y : α → K.Sub Unit} {p : α → Bop K} {t r : ℝ}

theorem exists_proj_mem {I : Submodule (Bop K)ᵐᵒᵖ (Bop K)} (l : r < realModuleDim₂ I) : ∃ e ∈ I, ‖e‖ ≤ 1 ∧ e * e = e ∧ r < e.rank := by
  rw [realModuleDim₂, dim_eq_rk_opSpan, ENNReal.toReal_ofReal (rk_nonneg _)] at l
  obtain ⟨q, a, -, k⟩ := exists_projection (opSpan I)
  obtain ⟨X, x, h⟩ := le_opSpan_iff.1 a.le _ (sub_pos.2 l)
  obtain ⟨e, n, i, b⟩ := Bop.exists_proj (X ⊓ opSpan I)
  refine ⟨e, k e (b ▸ inf_le_right) ▸ h e (b ▸ inf_le_left), n, i, ?_⟩
  rw [Bop.rank, b]; linarith [rk_sup_add_inf X (opSpan I), rk_le_one (X ⊔ opSpan I)]

theorem opLen_le {c : α → Bop K} {I : Submodule (Bop K)ᵐᵒᵖ (Bop K)} (y : ∀ a, p a * p a = p a ∧ (p a).val.ker = Y a) (n : 0 < t)
    (l : ∀ a, ‖c a‖ ≤ (ℓ : ℝ) ^ t) (h : ∀ x ∈ I, ‖x‖ ≤ 1 → ∀ a, ‖p a * (c a * x)‖ ≤ 1) : opLen Y c ≤ t * (1 - realModuleDim₂ I) := by
  rw [← div_le_iff₀' n, le_sub_comm]
  refine le_of_forall_lt fun r k => ?_
  obtain ⟨e, m, b, i, k⟩ := exists_proj_mem k
  have a : e.lattice ≤ passes Y c := (le_passes ..).2 fun a => by
    rw [← Bop.lattice_mul, ← sub_add_cancel (c a * e) (p a * (c a * e))]
    refine (Bop.lattice_add_le ..).trans (sup_le_sup ?_ (Bop.norm_le_one_iff.1 (h e m b a)))
    rw [← span_le_iff, Bop.span_lattice, ← (y a).2, Lin.Map.ker, ← Lin.Map.image_le_iff, ← Bop.range_mul, mul_sub,
      ← mul_assoc (p a) (p a), (y a).1]
    simp
  have b' : ‖1 - e‖ ≤ 1 := by simpa [b, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max 1 (-e)
  have := len_le_mul_rk (Y := (1 - e).lattice) (Z := passes Y c) n.le
    (by grw [Bop.norm_le_one_iff.1 b']; simpa using ball_le_passes Y c l)
  rw [Bop.span_lattice, ← Bop.rank, Bop.rank_one_sub i] at this
  refine k.trans_le (le_sub_comm.1 ((div_le_iff₀' n).2 (le_trans ?_ this)))
  have s : ball 0 = (1 - e).lattice ⊔ e.lattice :=
    le_antisymm (le_trans (by rw [sub_add_cancel, Bop.lattice_one]) (Bop.lattice_add_le ..)) (sup_le (Bop.norm_le_one_iff.1 b') (Bop.norm_le_one_iff.1 b))
  rw [opLen, s, len_sup_of_le a]

variable [AdicField σ K] [Fintype β] [DecidableEq β] (R' : Chart fun _ : σ => β)

variable (K) in
def unitOp (k l : β) : Bop K := ordOp K R' fun _ => single k l 1

theorem unitOp_mul (k l l' m : β) : unitOp K R' k l * unitOp K R' l' m = if l = l' then unitOp K R' k m else 0 := by
  rw [unitOp, unitOp, ← ordOp_mul R' (.const _) (.const _)]
  split <;> simp [*, unitOp]

theorem sum_unitOp (o : ordMap K R' (fun _ => 1) = 1) : ∑ k, unitOp K R' k k = 1 := by
  simp only [unitOp]; rw [← ordOp_sum R' fun _ _ => .const _, ← ordOp_eq_one.2 o, sum_single_one]

theorem norm_unitOp (k l : β) : ‖unitOp K R' k l‖ ≤ 1 :=
  norm_ordOp_le_one R' (C := 1) (.of_forall fun _ u v => by rw [single_apply]; split <;> simp)

theorem exists_units (A : Submodule (Bop K)ᵐᵒᵖ (β → Bop K)) (o : β) {S : Set Site} (c : S.Countable) (l : r < realModuleDim₂ A) :
    ∃ R' : Chart fun _ : σ => β, Disjoint S R'.sites ∧ ordMap K R' (fun _ => 1) = 1 ∧
      ∃ I : Submodule (Bop K)ᵐᵒᵖ (Bop K), r < card β * realModuleDim₂ I ∧ ∀ b ∈ I, (fun k => unitOp K R' o k * b) ∈ A := by
  obtain ⟨_, le, ⟨s, rfl⟩, l⟩ : ∃ B ≤ A, B.FG ∧ r < realModuleDim₂ B := by
    by_contra! h
    have n : 0 ≤ r := by simpa using h ⊥ bot_le Submodule.fg_bot
    refine l.not_ge (ENNReal.toReal_le_of_le_ofReal n (dim_le_of_fg fun B b f => ?_))
    rw [← ofReal_realModuleDim (dim_ne_top_of_fg f)]; exact ENNReal.ofReal_le_ofReal (h B b f)
  obtain ⟨T, t, on⟩ := Bop.exists_on_family fun x : s × β => x.1.1 x.2
  obtain ⟨R', d, one⟩ := exists_chart_one (K := K) (ι := fun _ : σ => β) (.const _) (.of_forall fun _ => ⟨o⟩) (c.union t)
  rw [Set.disjoint_union_left] at d
  let B := Submodule.span (Bop K)ᵐᵒᵖ (s : Set (β → Bop K))
  let I := A.comap (LinearMap.pi fun k => unitOp K R' o k • (LinearMap.id : Bop K →ₗ[(Bop K)ᵐᵒᵖ] _))
  refine ⟨R', d.1, one, I, l.trans_le ?_, fun _ h => h⟩
  have st (l) : B ≤ B.comap (unitOp K R' o l • LinearMap.id) := Submodule.span_le.2 fun x m => by
    have : unitOp K R' o l • x = op (unitOp K R' o l) • x := funext fun k => ((on (⟨x, m⟩, k)).commute_ordOp R' d.2 _).symm
    change unitOp K R' o l • x ∈ B
    exact this ▸ B.smul_mem _ (Submodule.subset_span m)
  let Φ : (β → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] β → Bop K := .pi fun l => ∑ k, unitOp K R' k l • .proj k
  have e (x j k l) : unitOp K R' j k * Φ x l = unitOp K R' j l * x k := by simp [Φ, Finset.mul_sum, ← mul_assoc, unitOp_mul]
  have : dim B ≤ dim (Submodule.pi .univ fun _ : β => I) := by
    rw [← dim_map_eq (f := Φ) fun x _ h => funext fun k => ?_]
    · refine dim_mono (Submodule.map_le_iff_le_comap.2 fun x m l _ => ?_)
      change (fun k => unitOp K R' o k * Φ x l) ∈ A
      simp only [e]; exact le (st l m)
    · rw [← one_mul (x k), ← sum_unitOp R' one, Finset.sum_mul]; simp [← e, h]
  rw [dim_pi] at this
  simpa [realModuleDim₂] using ENNReal.toReal_mono (by simp [dim_eq_rk_opSpan, ENNReal.mul_eq_top]) this

variable {ι : σ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

def block (c : ∀ i, Matrix (β × ι i) (β × ι i) Cl) (k l : β) (i : σ) : Matrix (ι i) (ι i) Cl := (c i).submatrix (k, ·) (l, ·)

theorem ordOp_tens (R : Chart ι) (d) {c : ∀ i, Matrix (β × ι i) (β × ι i) Cl} (h : Ordinary c) :
    ordOp K (R'.tens R d) c = ∑ k, ∑ l, unitOp K R' k l * ordOp K R (block c k l) := by
  have b (k l) : Ordinary (block c k l) := h.submatrix _ _
  simp only [unitOp, ← ordOp_kronecker R' R d (.const _) (b _ _), ← Fintype.sum_prod_type']
  rw [← ordOp_sum (a := fun (x : β × β) i => single x.1 x.2 1 ⊗ₖ block c x.1 x.2 i) _ fun _ _ => .kronecker (.const _) (b _ _)]
  congr; ext i ⟨k, u⟩ ⟨l, v⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, single_apply, ite_and, block]

theorem cost_colength_le_of_kernel [Nonempty β] {R : Chart ι} (s : IsSpace fun i => β × ι i) (one : ordMap K R (fun _ => 1) = 1) {S : Set Site} {θ : Bop K}
    (cS : S.Countable) (d : Disjoint S R.sites) (on : θ.On S) (b : ‖θ‖ ≤ 1) (i : θ * θ = θ) (off : ∀ a, On (S ∪ R.sites)ᶜ (Y a))
    (y : ∀ a, p a * p a = p a ∧ (p a).val.ker = Y a) {c : α → ∀ i, Matrix (β × ι i) (β × ι i) Cl} (oc : ∀ a, Ordinary (c a)) (n : 0 < t)
    (l : ∀ a, ∀ᶠ i in σ.𝒰, ∀ u v, ‖c a i u v‖ ≤ ℓ * ((ℓ : ℝ) ^ t) ^ σ.N i) {A : Submodule (Bop K)ᵐᵒᵖ (β → Bop K)}
    (h : ∀ x ∈ A, (∀ k, ‖x k‖ ≤ 1) → ∀ a k, ‖∑ l, ordOp K R (block (c a) k l) * (p a * (θ * x l))‖ ≤ 1)
    (com : ∀ a q, Commute (ordOp K R q) (p a)) : card β * θ.rank * cost Y c ≤ t * (card β - realModuleDim₂ A) := by
  rw [← div_le_iff₀' n, le_sub_comm]
  refine le_of_forall_lt fun r k => ?_
  obtain ⟨o⟩ := ‹Nonempty β›
  obtain ⟨T, cT, op⟩ := Bop.exists_on_family p
  obtain ⟨R', d', one', I, k, m⟩ := exists_units A o ((cS.union cT).union R.sites.countable_toSet) k
  simp only [Set.disjoint_union_left, Finset.disjoint_coe] at d'
  obtain ⟨⟨dS, dT⟩, dR⟩ := d'
  have oY (a) : On T (Y a) := by have := op a; rw [← (y a).2]; sites
  have key := opLen_le (c := fun a => ordOp K (R'.tens R dR.symm) (c a) * θ) (I := I) y n
    (fun a => by grw [norm_mul_le, b, mul_one]; exact norm_ordOp_le_of_mul _ (by positivity) _ (l a)) fun x mx nx a => by
      rw [ordOp_tens _ _ _ (oc a), Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
      have := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_unitOp (K := K) R' k o)).trans
        (h _ (m x mx) (fun k => by grw [norm_mul_le, norm_unitOp, nx, mul_one]) a k))
      convert this using 2
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; congr! 1 with l
      have c₁ (k l) : Commute (p a) (unitOp K R' k l) := (op a).commute_ordOp R' dT _
      have c₂ : Commute θ (unitOp K R' o l) := on.commute_ordOp R' dS _
      have c₃ (q) : Commute (ordOp K R q) (unitOp K R' o l) := commute_ordOp R R' dR _ _
      rw [c₂.left_comm, (c₁ ..).left_comm, (c₁ ..).left_comm, (c₃ _).left_comm, ← mul_assoc (unitOp K R' k o), unitOp_mul, ite_eq_left rfl,
        (com ..).left_comm]
  rw [opLen_mul_proj Y _ (S := S) (fun a => by have := off a; sites) (fun a => by sites) on b i,
    opLen_ordOp Y s (fun a => by have := off a; have := oY a; sites) oc, ordOp_eq_one.2 (chart_one_tens one' one _), Bop.rank_one, one_mul] at key
  refine k.trans_le (le_sub_comm.1 ((div_le_iff₀' n).2 ?_))
  linear_combination (card β : ℝ) * key

end SteinbergRankThree.Coordinates.Lower
