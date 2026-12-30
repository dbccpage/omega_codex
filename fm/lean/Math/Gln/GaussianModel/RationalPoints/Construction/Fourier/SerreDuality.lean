import Gln.GaussianModel.RationalPoints.Construction.Fourier.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Herm
variable {k : Type} [Field k] {F G X Y : Type}

theorem finrank_composed {U : Submodule k (X → k)} {z : F → X} (h : ∀ f ∈ U, (∀ i, f (z i) = 0) → f = 0) : finrank k (composed z U) = finrank k U := by
  rw [composed, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (h f f.2 (congrFun e)))

theorem mem_scaled_iff {U : Submodule k (X → k)} {w f : X → k} (n : ∀ i, w i ≠ 0) : f ∈ scaled w U ↔ (fun i => f i / w i) ∈ U :=
  mem_scaled.trans ⟨by rintro ⟨g, m, rfl⟩; simpa [n], fun h => ⟨_, h, funext fun i => mul_div_cancel₀ _ (n i)⟩⟩

def byRows (A : G → Submodule k (F → k)) : Submodule k (F × G → k) := ⨅ b, (A b).comap (.funLeft k k (·, b))

@[simp] theorem mem_byRows {A : G → Submodule k (F → k)} {v} : v ∈ byRows A ↔ ∀ b, (fun a => v (a, b)) ∈ A b := Submodule.mem_iInf _

theorem byRows_eq (A : G → Submodule k (F → k)) : byRows A = composed Prod.swap (familySum₂ A) := by
  ext v; rw [mem_byRows, mem_composed]; exact ⟨fun h => ⟨v ∘ Prod.swap, mem_piSubmodule.2 h, rfl⟩, by rintro ⟨g, h, rfl⟩; exact mem_piSubmodule.1 h⟩

variable [Fintype F] [Fintype G]

theorem finrank_byRows (A : G → Submodule k (F → k)) : finrank k (byRows A) = ∑ b, finrank k (A b) := by
  rw [byRows_eq, finrank_composed fun f _ h => funext fun i => h i.swap, finrank_piSubmodule]

theorem perp_piSubmodule (A : G → Submodule k (F → k)) : perp (familySum₂ A) = familySum₂ fun b => perp (A b) := by
  symm
  refine (Submodule.eq_of_le_of_finrank_eq (fun w h => mem_perp.2 fun v m => (Fintype.sum_prod_type _).trans <|
    Finset.sum_eq_zero fun b _ => mem_perp.1 (mem_piSubmodule.1 h b) _ (mem_piSubmodule.1 m b)) (add_left_cancel (a := finrank k (familySum₂ A)) ?_))
  rw [finrank_add_perp]; simp [← Finset.sum_add_distrib, finrank_add_perp]

theorem perp_byRows (A : G → Submodule k (F → k)) : perp (byRows A) = byRows fun b => perp (A b) := by
  symm
  refine (Submodule.eq_of_le_of_finrank_eq (fun w h => mem_perp.2 fun v m => (Fintype.sum_prod_type_right _).trans <|
    Finset.sum_eq_zero fun b _ => mem_perp.1 (mem_byRows.1 h b) _ (mem_byRows.1 m b)) (add_left_cancel (a := finrank k (byRows A)) ?_))
  rw [finrank_add_perp]; simp [finrank_byRows, ← Finset.sum_add_distrib, finrank_add_perp, mul_comm]

theorem perp_sup' (A B : Submodule k (F → k)) : perp (A ⊔ B) = perp A ⊓ perp B := by
  ext w; rw [← A.span_eq, ← B.span_eq, ← Submodule.span_union, mem_perp_span]; simp [or_imp, forall_and]

variable [Ground k] [Variety k X] [Variety k Y] {ξ : LineBundle (M k)} {f : M k → k} (z : F ↪ M k) (z' : G ↪ M k)

@[simp] theorem _root_.GaussianFoundations.Points.Construction.LineBundle.pull_point (q : X) (ξ) : pull (fun _ : Y => q) (.const q) ξ = 1 := ext_at fun p =>
  let ⟨c, a, n⟩ := ξ.exists_at q; ⟨fun _ => c q, n q, a.pull (φ := fun _ => q) _, const_mem _ p⟩

theorem eq_zero_of_values (l : ξ.deg < Fintype.card F) (h : f ∈ ξ.sec) (e : ∀ i, f (z i) = 0) : f = 0 :=
  ξ.isSystem.determined (S := Finset.univ.map z) (by simpa) f h (by simpa)

theorem finrank_values (pos : 0 < ξ.deg) (l : ξ.deg < Fintype.card F) : finrank k (composed z ξ.sec) = ξ.deg := by
  rw [finrank_composed fun _ => eq_zero_of_values z l, ξ.isSystem.finrank_eq pos]

def ofGrid : LineBundle (M k) := ofDiv (divOf (Finset.univ.map z))

@[simp] theorem deg_ofGrid : (ofGrid z).deg = Fintype.card F := by simp [ofGrid]

theorem exists_weights : ∃ w : F → k, (∀ i, w i ≠ 0) ∧ ∀ f ∈ (ofGrid z).sec, ∑ i, f (z i) * w i = 0 := by
  classical
  obtain _ | _ := isEmpty_or_nonempty F
  · simp
  obtain ⟨v, n⟩ : ∃ v : M k → k, (fun i => v (z i)) ∉ composed z (ofGrid z).sec := by
    by_contra! h
    exact (interpolates_sec_iff degree_divOf (Finset.univ_nonempty.map (f := z))).1 (fun v => by simpa [mem_composed, ofGrid, funext_iff] using h v) divSum_divOf
  rw [mem_iff_perp] at n; push Not at n
  obtain ⟨w, m, n⟩ := n
  have s (f) (h : f ∈ (ofGrid z).sec) : ∑ i, f (z i) * w i = 0 := mem_perp.1 m _ (mem_composed.2 ⟨f, h, rfl⟩)
  refine ⟨w, fun i e => n (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ?_ _), s⟩
  obtain ⟨f, h, q⟩ := (ofGrid z).isSystem.interpolates (S := (Finset.univ.erase i).map z) (by simp [Fintype.card_pos]) (Pi.single (z j) 1)
  rw [← s f h, ← Fintype.sum_ite_eq' j w]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain rfl | n := eq_or_ne l i
  exacts [by simp [e], by simp [q (z l) (by simpa), Pi.single_apply]]

def weight : F → k := (exists_weights z).choose

@[simp] theorem weight_ne (i) : weight z i ≠ 0 := (exists_weights z).choose_spec.1 i
theorem sum_weight (h : f ∈ (ofGrid z).sec) : ∑ i, f (z i) * weight z i = 0 := (exists_weights z).choose_spec.2 f h

theorem perp_values (pos : 0 < ξ.deg) (l : ξ.deg < Fintype.card F) : perp (composed z ξ.sec) = scaled (weight z) (composed z (ofGrid z / ξ).sec) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨_, ⟨g, h, rfl⟩, rfl⟩; rw [mem_perp]; rintro _ ⟨f, m, rfl⟩
    exact (Finset.sum_congr rfl fun i _ => by simp; ring).trans (sum_weight z (mem_cast (g := fun p => g p * f p) (mul_mem h m) (div_mul_cancel ..)))
  · have a := finrank_add_perp (composed z ξ.sec); have b := finrank_values z pos l
    have c := finrank_values z (ξ := ofGrid z / ξ) (by simpa) (by simpa)
    rw [← (scaledEquiv _ (weight_ne z)).finrank_eq]; rw [deg_div, deg_ofGrid] at c; rw [Nat.card_eq_fintype_card] at a; omega

variable (ξ : LineBundle (Fin 2 → M k)) {η η' : LineBundle (M k)} {Q : Herm (Fin 2)} {a b : M k}

def box (η η' : LineBundle (M k)) : LineBundle (Fin 2 → M k) := pull (· 0) (.apply 0) η * pull (· 1) (.apply 1) η'

@[simp] theorem row_box : row b (box η η') = η := by simp [row, box]
@[simp] theorem column_box : column a (box η η') = η' := by simp [column, box]

theorem hasMatrix_box {d : Fin 2 → ℤ} (h : η.deg = 2 * d 0) (h' : η'.deg = 2 * d 1) : (box η η').HasMatrix (diag d) :=
  ((HasMatrix.of_deg h 0).mul (.of_deg h' 1)).cast (by simp [diag_eq])

def rows : Submodule k (F × G → k) := byRows fun b => composed z (row (z' b) ξ).sec
def columns : Submodule k (F × G → k) := familySum₂ fun a => composed z' (column (z a) ξ).sec
def dual : LineBundle (Fin 2 → M k) := box (ofGrid z) (ofGrid z') / ξ
def weights (i : F × G) : k := weight z i.1 * weight z' i.2

theorem weights_ne (i) : weights z z' i ≠ 0 := by simp [weights]

theorem weights_injective : Function.Injective (LinearMap.mulLeft k (weights z z')) := fun _ _ e =>
  funext fun i => mul_left_cancel₀ (weights_ne z z' i) (congrFun e i)

variable {ξ}

theorem perp_rows (h : ξ.HasMatrix Q) (pos : 0 < (Q 0 0).re) (l : 2 * (Q 0 0).re < Fintype.card F) :
    perp (rows z z' ξ) = scaled (weights z z') (rows z z' (dual z z' ξ)) := by
  ext v; simp only [rows, perp_byRows, mem_scaled_iff (weights_ne z z'), mem_byRows]
  refine forall_congr' fun b => ?_
  rw [perp_values z (by simpa [deg_row h]) (by rwa [deg_row h]), mem_scaled_iff (weight_ne z), ← Submodule.smul_mem_iff _ (inv_ne_zero (weight_ne z' b)),
    dual, map_div, row_box]
  congr! 1; ext; simp [weights]; ring

theorem perp_columns (h : ξ.HasMatrix Q) (pos : 0 < (Q 1 1).re) (l : 2 * (Q 1 1).re < Fintype.card G) :
    perp (columns z z' ξ) = scaled (weights z z') (columns z z' (dual z z' ξ)) := by
  ext v; simp only [columns, perp_piSubmodule, mem_scaled_iff (weights_ne z z'), mem_piSubmodule]
  refine forall_congr' fun a => ?_
  rw [perp_values z' (by simpa [deg_column h]) (by rwa [deg_column h]), mem_scaled_iff (weight_ne z'), ← Submodule.smul_mem_iff _ (inv_ne_zero (weight_ne z a)),
    dual, map_div, column_box]
  congr! 1; ext; simp [weights]; ring

theorem eq_zero_of_grid (h : ξ.HasMatrix Q) (l : 2 * (Q 0 0).re < Fintype.card F) (l' : 2 * (Q 1 1).re < Fintype.card G) (f) (m : f ∈ ξ.sec)
    (e : ∀ i : F × G, f ![z i.1, z' i.2] = 0) : f = 0 := by
  have r (b : G) := eq_zero_of_values z ((deg_row h _).trans_lt l) (comp_mem m (![·, z' b])) fun a => e (a, b)
  have c (a : M k) := eq_zero_of_values z' ((deg_column h _).trans_lt l') (comp_mem m (![a, ·])) fun b => congrFun (r b) a
  exact funext fun p => (congrArg f (by simp [funext_iff])).trans (congrFun (c (p 0)) (p 1))

end GaussianFoundations.Points.Construction.Fourier
