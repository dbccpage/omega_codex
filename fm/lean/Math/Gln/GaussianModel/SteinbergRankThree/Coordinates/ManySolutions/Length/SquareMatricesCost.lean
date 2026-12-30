import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Operators
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Matrix
open Fintype (card)
open Maass.Adic (incl)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

variable (ι) in
structure IsSpace : Prop where
  poly : σ.Poly fun i => card (ι i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (ι i)

theorem IsSpace.prod (h : IsSpace ι) (k : IsSpace κ) : IsSpace fun i => ι i × κ i :=
  ⟨by simpa using h.poly.mul k.poly, by simpa using And.intro h.nonempty k.nonempty⟩

theorem IsSpace.sum (h : IsSpace ι) (k : IsSpace κ) : IsSpace fun i => ι i ⊕ κ i :=
  ⟨by simpa using h.poly.add k.poly, h.nonempty.mono fun _ _ => inferInstance⟩

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Finite α] (Y : α → K.Sub Unit) {𝕜 : Coef} {R : Chart ι}
  {c c₁ c₂ : α → ∀ i, Matrix (ι i) (ι i) Cl} {p t : ℝ}

open Classical in
def cost (c : α → ∀ i, Matrix (ι i) (ι i) Cl) : ℝ :=
  if h : ∃ R : Chart ι, ordMap K R (fun _ => 1) = 1 ∧ ∀ a, On (↑R.sites)ᶜ (Y a) then opLen Y fun a => ordOp K h.choose (c a) else 0

omit [∀ i, Fintype (ι i)] in
theorem cost_markedLength_nonneg : 0 ≤ cost Y c := by unfold cost; split_ifs; exacts [len_nonneg .., le_rfl]

omit [∀ i, Fintype (ι i)] in
theorem norm_of_entries (R : Chart ι) {u : ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (u i)) : ‖ordOp K R u‖ ≤ 1 :=
  norm_ordOp_le_one R (h.mono fun _ h => h.norm_le)

theorem IsSpace.exists_chart [∀ i, DecidableEq (ι i)] (h : IsSpace ι) (S : Finset Site := ∅) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ ordMap K R (fun _ => 1) = 1 ∧ ∀ a, On (↑R.sites)ᶜ (Y a) := by
  obtain ⟨T, t, o⟩ := exists_on_family Y
  obtain ⟨R, d, e⟩ := exists_chart_one K h.poly h.nonempty (S.countable_toSet.union t)
  rw [Set.disjoint_union_left, Finset.disjoint_coe] at d
  exact ⟨R, d.1, e, fun a => On.compl (o a) d.2.symm⟩

theorem rank_mul_opLen_le [∀ i, DecidableEq (ι i)] {R' : Chart ι} (d : Disjoint R.sites R'.sites) (o : ∀ a, On (↑R.sites)ᶜ (Y a))
    (o' : ∀ a, On (↑R'.sites)ᶜ (Y a)) (h : ∀ a, Ordinary (c a)) :
    (ordOp K R fun _ => 1).rank * (opLen Y fun a => ordOp K R' (c a)) ≤ (ordOp K R' fun _ => 1).rank * opLen Y fun a => ordOp K R (c a) := by
  have k {R R' : Chart ι} (d : Disjoint R'.sites R.sites) (o : ∀ a, On (↑R'.sites)ᶜ (Y a)) := opLen_mul_proj Y (fun a => ordOp K R (c a)) o
    (fun a => (on_ordOp R _).mono (Finset.disjoint_coe.2 d).subset_compl_left) (on_ordOp R' fun _ => 1)
    (norm_of_entries (𝕜 := ⊥) R' (.of_forall fun _ => .one)) (by simp)
  let w (i) : Matrix (ι i × ι i) (ι i × ι i) Cl := submatrix 1 id Prod.swap
  have ow : Ordinary w := Ordinary.one.submatrix ..
  rw [← k d o, ← k d.symm o']
  refine le_of_eq_of_le (congrArg _ (funext fun a => ?_)) (opLen_conj_le Y _ (fun a => by simpa using On.inter (o a) (o' a)) (on_ordOp (R.tens R' d) w)
    (norm_of_entries (𝕜 := ⊥) _ (.of_forall fun _ _ _ => Entries.one ..)))
  have := h a
  rw [← (commute_ordOp R R' d ..).eq, ← ordOp_kronecker R R' d, ← ordOp_kronecker R R' d, ← ordOp_mul _, ← ordOp_mul _]
  congr 1; ext i ⟨u, v⟩ ⟨x, y⟩
  simp [w, mul_apply, Fintype.sum_prod_type, one_apply, ite_and]

theorem opLen_ordOp [∀ i, DecidableEq (ι i)] (s : IsSpace ι) (o : ∀ a, On (↑R.sites)ᶜ (Y a)) (h : ∀ a, Ordinary (c a)) :
    (opLen Y fun a => ordOp K R (c a)) = (ordOp K R fun _ => 1).rank * cost Y c := by
  obtain ⟨R', e', o', k⟩ : ∃ R : Chart ι, ordMap K R (fun _ => 1) = 1 ∧ (∀ a, On (↑R.sites)ᶜ (Y a)) ∧ cost Y c = opLen Y fun a => ordOp K R (c a) := by
    obtain ⟨R, -, e, o⟩ := s.exists_chart Y
    unfold cost; split_ifs with h
    · exact ⟨_, by convert h.choose_spec.1, h.choose_spec.2, rfl⟩
    · exact (h ⟨R, by convert e, o⟩).elim
  obtain ⟨T, d, e, t⟩ := s.exists_chart Y (R.sites ∪ R'.sites)
  rw [Finset.disjoint_union_left] at d
  have x := (rank_mul_opLen_le Y d.1 o t h).antisymm (rank_mul_opLen_le Y d.1.symm t o h)
  have y := (rank_mul_opLen_le Y d.2 o' t h).antisymm (rank_mul_opLen_le Y d.2.symm t o' h)
  simp only [ordOp_eq_one.2 e, ordOp_eq_one.2 e', Bop.rank_one, one_mul] at x y
  rw [k, ← x, y]

theorem IsSpace.cost_exists_chart_markedLength_eq [∀ i, DecidableEq (ι i)] (s : IsSpace ι) : ∃ R : Chart ι, ordMap K R (fun _ => 1) = 1 ∧ (∀ a, On (↑R.sites)ᶜ (Y a)) ∧
    ∀ {c}, (∀ a, Ordinary (c a)) → cost Y c = opLen Y fun a => ordOp K R (c a) :=
  let ⟨R, _, e, o⟩ := s.exists_chart Y
  ⟨R, e, o, fun h => by simp [opLen_ordOp Y s o h, ordOp_eq_one.2 e]⟩

theorem cost_colength_one_kronecker [∀ i, DecidableEq (κ i)] (s : IsSpace ι) (s' : IsSpace κ) (h : ∀ a, Ordinary (c a)) :
    (cost Y fun a i => (1 : Matrix (κ i) (κ i) Cl) ⊗ₖ c a i) = cost Y c := by
  classical
  obtain ⟨R, e, o, k⟩ := s.cost_exists_chart_markedLength_eq Y
  obtain ⟨R', d, e', o'⟩ := s'.exists_chart Y R.sites
  have := opLen_ordOp Y (R := R'.tens R d.symm) (s'.prod s) (fun a => by simpa using On.inter (o' a) (o a)) fun a => Ordinary.one.kronecker (h a)
  simpa [ordOp_eq_one.2 (chart_one_tens e' e _), ordOp_one_kronecker e' _ (h _), k h] using this.symm

theorem cost_tendsto_colength_incl [∀ i, DecidableEq (κ i)] (s : IsSpace ι) (s' : IsSpace κ) (f : ∀ i, ι i ↪ κ i) (h : ∀ a, Ordinary (c a)) :
    Tendsto (fun i => card (ι i) / card (κ i) * cost Y c) σ.𝒰 (𝓝 (cost Y fun a i => incl Cl (f i) * c a i * (incl Cl (f i))ᵀ)) := by
  classical
  obtain ⟨R, e, o, k⟩ := s'.cost_exists_chart_markedLength_eq Y
  rw [k fun a => by fun_prop]
  simp only [← ordOp_comap R f (h _), opLen_ordOp Y (R := R.comap f) s o h]
  have := (adic K ⊥).tendsto_top_comap R f
  rw [adic_top, adic_top, e] at this
  exact .mul_const _ (by simpa [Bop.rank] using this)

theorem exists_factor {l m n : Type} [Fintype m] [Fintype n] {a : Matrix m n Cl} {b : Matrix l n Cl} (k : Entries 𝕜 a)
    (h : ∀ x ∈ 𝕜.cube n 1, a *ᵥ x ∈ 𝕜.cube m 1 → b *ᵥ x ∈ 𝕜.cube l 1) :
    ∃ (u : Matrix l m Cl) (v : Matrix l n Cl), Entries 𝕜.int u ∧ Entries 𝕜.int v ∧ b = u * a + v := by
  classical
  have key {j : Type} {x : Matrix n j Cl} (i : Entries 𝕜.int x) (i' : Entries 𝕜.int (a * x)) : Entries 𝕜.int (b * x) := fun u v => by
    simp only [mem_cube, norm_one, ← mem_int'] at h
    exact h (x · v) (i · v) (i' · v) u
  obtain ⟨d, i, da, ad, e⟩ := Coef.exists_threshold k
  exact ⟨b * d, b * (1 - d * a), key i ad, key (Entries.one.sub da) (by simpa [Matrix.mul_sub, Matrix.mul_assoc] using e),
    by simp [Matrix.mul_sub, Matrix.mul_assoc]⟩

theorem le_passes_of_controls {X : K.Mod Unit} (o : ∀ a, On (↑R.sites)ᶜ (Y a)) (h₁ : ∀ a, OrdOver 𝕜 (c₁ a)) (h₂ : ∀ a, OrdOver 𝕜 (c₂ a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, c₁ a i *ᵥ x ∈ 𝕜.cube _ 1 → c₂ a i *ᵥ x ∈ 𝕜.cube _ 1 → c a i *ᵥ x ∈ 𝕜.cube _ 1) (l : X ≤ ball 0)
    (l₁ : X ≤ passes Y fun a => ordOp K R (c₁ a)) (l₂ : X ≤ passes Y fun a => ordOp K R (c₂ a)) : X ≤ passes Y fun a => ordOp K R (c a) := by
  have k (a) : ∀ᶠ i in σ.𝒰, ∃ u v w : Matrix (ι i) (ι i) Cl, Entries 𝕜.int u ∧ Entries 𝕜.int v ∧ Entries 𝕜.int w ∧ c a i = u * c₁ a i + v * c₂ a i + w := by
    filter_upwards [h a, (h₁ a).coef, (h₂ a).coef] with i h h₁ h₂
    obtain ⟨u, w, hu, hw, e⟩ := exists_factor (a := fromRows (c₁ a i) (c₂ a i)) (Sum.rec h₁ h₂) fun x m k => h x m (k <| .inl ·) (k <| .inr ·)
    exact ⟨u.toCols₁, u.toCols₂, w, fun _ _ => hu .., fun _ _ => hu .., hw, by rwa [← fromCols_mul_fromRows, fromCols_toCols]⟩
  simp only [Filter.skolem, eventually_and] at k
  choose u v w hu hv hw e using k
  replace e (a) : ordOp K R (c a) = ordOp K R (u a) * ordOp K R (c₁ a) + ordOp K R (v a) * ordOp K R (c₂ a) + ordOp K R (w a) := by
    have := (OrdOver.of_int (hu a)).ordinary; have := (OrdOver.of_int (hv a)).ordinary; have := (OrdOver.of_int (hw a)).ordinary
    have := (h₁ a).ordinary; have := (h₂ a).ordinary
    rw [ordOp_congr R (e a), ordOp_add R, ordOp_add R, ordOp_mul R, ordOp_mul R]
  simp only [e]
  exact passes_add Y _ _ (passes_add Y _ _ (l₁.trans (passes_le_mul Y _ o (fun _ => on_ordOp R _) fun a => norm_of_entries R (hu a)))
    (l₂.trans (passes_le_mul Y _ o (fun _ => on_ordOp R _) fun a => norm_of_entries R (hv a))))
    (l.trans (ball_le_passes Y (fun a => ordOp K R (w a)) fun a => by simpa using norm_of_entries R (hw a)))

theorem cost_colength_le_colength_of_square (s : IsSpace ι) {θ : ∀ i, Matrix (ι i) (ι i) Cl} (n : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (θ i)) (hc : ∀ a, Ordinary (c a))
    (h₁ : ∀ a, OrdOver 𝕜 (c₁ a)) (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, c₁ a i *ᵥ θ i *ᵥ x ∈ 𝕜.cube _ 1 → c a i *ᵥ x ∈ 𝕜.cube _ 1) :
    cost Y c ≤ cost Y c₁ := by
  classical
  obtain ⟨R, -, o, k⟩ := s.cost_exists_chart_markedLength_eq Y
  have m (a) := (h₁ a).mul (.of_int n)
  rw [k hc, k fun a => (h₁ a).ordinary]
  refine le_trans ?_ (opLen_mul_le Y _ (norm_of_entries R n))
  simp only [← ordOp_mul R (h₁ _).ordinary (OrdOver.of_int n).ordinary]
  exact (len_mono_right _ (le_passes_of_controls Y o m m (fun a => (h a).mono fun i h x m k _ => h x m (by simpa using k)) inf_le_left inf_le_right
    inf_le_right) (.inf .rfl (within_passes ..))).trans_eq (len_inf ..)

theorem extend_mem_cube {m n : Type} (e : m ↪ n) {x : m → Cl} : Function.extend e x 0 ∈ 𝕜.cube n 1 ↔ x ∈ 𝕜.cube m 1 := by
  refine ⟨fun h u => by simpa [e.injective.extend_apply] using h (e u), fun h u => ?_⟩
  obtain ⟨v, rfl⟩ | k := em (∃ v, e v = u)
  · simpa [e.injective.extend_apply] using h v
  · simp [Function.extend_apply' _ _ _ k]

theorem mul_length_le_length_of_integral_for_cost (s : IsSpace ι) (s' : IsSpace κ) (t : Tendsto (fun i => (card (ι i) / card (κ i) : ℝ)) σ.𝒰 (𝓝 p)) {θ : ∀ i, Matrix (κ i) (ι i) Cl}
    {d : α → ∀ i, Matrix (κ i) (κ i) Cl} (n : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (θ i)) (hc : ∀ a, Ordinary (c a)) (hd : ∀ a, OrdOver 𝕜 (d a))
    (h : ∀ a, ∀ᶠ i in σ.𝒰, ∀ x ∈ 𝕜.cube _ 1, d a i *ᵥ θ i *ᵥ x ∈ 𝕜.cube _ 1 → c a i *ᵥ x ∈ 𝕜.cube _ 1) : p * cost Y c ≤ cost Y d := by
  classical
  let e (i) : ι i ↪ ι i ⊕ κ i := .inl
  let f (i) : κ i ↪ ι i ⊕ κ i := .inr
  have int {m n : Type} [DecidableEq n] (e : m ↪ n) : Entries 𝕜.int (incl Cl e) := fun _ _ => Entries.one ..
  have o : OrdOver 𝕜 fun i => incl Cl (f i) := .of_int (.of_forall fun _ => int _)
  have l := cost_colength_le_colength_of_square Y (s.sum s') (c := fun a i => incl Cl (e i) * c a i * (incl Cl (e i))ᵀ)
    (n.mono fun i n => ((int (f i)).mul n).mul (int (e i)).transpose) (fun a => by fun_prop) (fun a => (o.mul (hd a)).mul o.transpose)
    fun a => (h a).mono fun i h x m => by
      simpa only [← mulVec_mulVec, Adic.incl_mulVec, Adic.incl_transpose_mulVec, extend_mem_cube, (f i).injective.extend_apply]
        using h (fun u => x (e i u)) fun _ => m _
  have z : 0 < p + 1 := by linarith [show 0 ≤ p from ge_of_tendsto' t fun _ => by positivity]
  have x := tendsto_nhds_unique (cost_tendsto_colength_incl Y s (s.sum s') e hc) (((t.div (t.add_const 1) z.ne').congr'
    (s'.nonempty.mono fun i _ => by simp; field_simp)).mul_const _)
  have y := tendsto_nhds_unique (cost_tendsto_colength_incl Y s' (s.sum s') f fun a => (hd a).ordinary) ((((t.add_const 1).inv₀ z.ne').congr'
    (s'.nonempty.mono fun i _ => by simp; field_simp)).mul_const _)
  rw [x, y] at l
  field_simp at l
  exact l

end SteinbergRankThree.Coordinates.Many.Length
