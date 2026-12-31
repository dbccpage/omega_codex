import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Window
import Gln.Reciprocity.FontaineMazur.Fibres.DivisibleValues
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Finset Real MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

open Bundle

section

variable {Λ : DepthSpace} {S W Q : Bundle Λ} (τ : Tensor S W Q) {X X' : Q.Sub} {δ δ' : Λ} {A : S.Sub} {a c : ℝ}
  {ι : Type*} {s : Finset ι} {C : ι → Q.Sub}

theorem finDeg_finsetInf (h : ∀ i ∈ s, (C i).FinDeg) : (s.inf C).FinDeg :=
  inf_induction (p := Sub.FinDeg) .top (fun _ h _ h' => h.inf h') h

theorem slopeExcess_finsetInf_le (f : Q.Sub → ℝ) [IsDegree f] (fin : X.FinDeg) (h : ∀ i ∈ s, (C i).FinDeg) (a : ℝ) :
    slopeExcess f (X ⊓ s.inf C) X a ≤ ∑ i ∈ s, slopeExcess f (X ⊓ C i) X a := by
  induction s using cons_induction with
  | empty => simpa using (SlopesLE.refl fin).slopeExcess_eq.le
  | cons i s hi ih =>
    rw [forall_mem_cons] at h
    rw [inf_cons, inf_inf_distrib_left, sum_cons]
    exact (slopeExcess_inf_le f ⟨inf_le_left, fin.inf h.1, fin⟩
      ⟨inf_le_left, fin.inf (finDeg_finsetInf h.2), fin⟩ a).trans (add_le_add le_rfl (ih h.2))

theorem sub_le_sum_slopeExcess (f : Q.Sub → ℝ) [IsDegree f] (fin : X.FinDeg) (h : ∀ i ∈ s, (C i).FinDeg)
    {e : ι → ℝ} (le : ∀ i ∈ s, slopeExcess f (X ⊓ C i) X a ≤ e i) :
    f X - f (X ⊓ s.inf C) - a * (val X - val (X ⊓ s.inf C)) ≤ ∑ i ∈ s, e i :=
  (le_slopeExcess f a fin inf_le_left le_rfl).trans ((slopeExcess_finsetInf_le f fin h a).trans (sum_le_sum le))

theorem slopeExcess_values_le {B : S.Sub} {Z : W.Lat} (fin : X.FinDeg) (le' : X' ≤ X) (le : X ≤ τ.left A)
    (h' : Maps τ X' B Z) (h : Maps τ X B (δ +ᵥ Z)) (hB : SlopesLE Sub.deg B A c) (a : ℝ) :
    slopeExcess (X'.red δ).deg (X ⊓ τ.left B) X a ≤ relVal A B * slopeExcess Z.deg ⊥ ⊤ (a - c) := by
  have maps : mapLength X (X'.red δ) (τ.left B) (τ.lat S.o Z) ≤ 0 := by
    rw [Maps, τ.lat_vadd, ← mapsInto_vadd (δ := -δ), neg_vadd_vadd] at h
    obtain ⟨Δ, ⟨e₁, e₂⟩, e₃, e₄⟩ := (((eventually_mapLength_eq Q.o (τ.lat S.o Z)).and
      (eventually_mapLength_eq (-δ +ᵥ Q.o) (τ.lat S.o Z))).and ((eventually_mapLength_eq (X'.red δ) (τ.lat S.o Z)).and
      (Sub.eventually_cut_eq Q.o (-δ +ᵥ Q.o)))).exists
    rw [Maps, ← mapLength_nonpos_iff, e₁, relVal_nonpos_iff] at h'
    rw [← mapLength_nonpos_iff, e₂, relVal_nonpos_iff, inf_comm] at h
    rw [e₃, relVal_nonpos_iff, Sub.red, e₄, inf_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (Sub.window_mono le' Δ))]
    exact sup_le h' h
  refine ((Morphism.of_relVal_cut_le maps).slopeExcess_le fin ⟨τ.left_mono hB.le, by fin_deg, by fin_deg⟩ le a).trans ?_
  simpa [hB.slopeExcess_eq, relVal_of_ge hB.le] using τ.slopeExcess_le Sub.deg Z.deg hB.finLE .bot_top c (a - c)

variable [W.IsNeutral]

theorem slopeExcess_condition_le {B B' : S.Sub} {Y : W.Sub} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (fin : X.FinDeg)
    (le : X ≤ τ.left A ⊓ (τ.left B' ⊔ τ.right Y)) (le' : X' ≤ τ.left A ⊓ (τ.left B ⊔ τ.right Y))
    (red : B'.red δ' ≤ B.red δ') (hB : SlopesLE Sub.deg B A a) (hY : Y.DegGE (-c)) :
    slopeExcess (X'.red δ).deg (X ⊓ (τ.left B ⊔ τ.right Y)) X (a - size (δ ⊔ δ')) ≤ relVal A B * c := by
  obtain ⟨finK, cost⟩ := slopeExcess_conditions_le τ {()} hB.finDeg_right (fun _ _ => hB) fun _ _ => hY
  rw [inf_singleton] at finK cost
  have red' : X.red δ' ≤ (τ.left A ⊓ (τ.left B ⊔ τ.right Y)).red δ' := by
    refine (Sub.red_mono le δ').trans ?_
    rw [τ.left_inf_sup, τ.left_inf_sup, τ.red_subquotientTensor hδ' inf_le_left, τ.red_subquotientTensor hδ' inf_le_left, inf_of_le_right hB.le]
    exact sup_le_sup_right (τ.red_left_le ((Sub.red_mono inf_le_right δ').trans red)) _
  have maps : X.cut (X'.red δ) (-(δ ⊔ δ') +ᵥ Q.o) ≤ (τ.left A ⊓ (τ.left B ⊔ τ.right Y)).red (δ ⊔ δ') := by
    rw [Sub.red_depth_sup]
    exact le_inf ((Sub.cut_le _ ((Lat.vadd_le_vadd (neg_le_neg le_sup_left) le_rfl).trans (Sub.le_red δ _))).trans
      (Sub.red_mono le' δ)) ((Sub.cut_mono le_rfl (Sub.red_le_o hδ _)
      (Lat.vadd_le_vadd (neg_le_neg le_sup_right) le_rfl)).trans red')
  have m := (Morphism.of_relVal_cut_le (relVal_nonpos_iff.2 maps)).shift (f' := (X'.red δ).deg) (g' := Sub.deg)
    (a := 0) (b := size (δ ⊔ δ')) (by simp) (by simp)
  have := m.slopeExcess_le fin ⟨inf_le_left, finK, by fin_deg⟩ (le.trans inf_le_left) (a - size (δ ⊔ δ'))
  rw [← inf_assoc, inf_of_le_left (le.trans inf_le_left)] at this
  exact this.trans (by simpa using cost)

theorem slopeExcess_chain_le {B : ℕ → S.Sub} {A' : S.Sub} {Y : ℕ → W.Sub} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (fin : X.FinDeg)
    (le : X ≤ τ.left A) (le' : X ≤ τ.left A') (zero : B 0 = A) (mono : Monotone Y) (hY : ∀ j, (Y j).DegGE (-c)) {q : ℕ}
    (h : ∀ j ∈ range q, X' ≤ τ.left A ⊓ (τ.left (B (j + 1)) ⊔ τ.right (Y j)) ∧
      (A' ⊓ B j).red δ' ≤ (B (j + 1)).red δ' ∧ SlopesLE Sub.deg (B (j + 1)) A a) :
    slopeExcess (X'.red δ).deg (X ⊓ (range q).inf fun j => τ.left (B (j + 1)) ⊔ τ.right (Y j)) X (a - size (δ ⊔ δ')) ≤
      ∑ j ∈ range q, relVal A (B (j + 1)) * c := by
  let V (k : ℕ) := X ⊓ (range k).inf fun j => τ.left (B (j + 1)) ⊔ τ.right (Y j)
  have succ (k) : V (k + 1) = V k ⊓ (τ.left (B (k + 1)) ⊔ τ.right (Y k)) := by
    simp only [V, range_add_one, inf_insert]; ac_rfl
  have finV {k} (hk : k ≤ q) : (V k).FinDeg := fin.inf (finDeg_finsetInf fun j hj =>
    (τ.finDeg_left (h j (range_mono hk hj)).2.2.finDeg_left).sup (τ.finDeg_right (hY j).1))
  have := slopeExcess_le_sum (X'.red δ).deg (A := V) (n := q)
    (fun k hk => ⟨succ k ▸ inf_le_left, finV hk, finV hk.le⟩) (a - size (δ ⊔ δ'))
  rw [show V 0 = X by simp [V]] at this
  refine this.trans (sum_le_sum fun k hk => ?_)
  rw [succ]
  refine slopeExcess_condition_le τ hδ hδ' (finV (mem_range.1 hk).le) (le_inf (inf_le_of_left_le le) ?_)
    (h k hk).1 (h k hk).2.1 (h k hk).2.2 (hY k)
  rw [τ.left_inf_sup_right]
  refine le_inf (le_sup_of_le_left (inf_le_of_left_le le')) ?_
  cases k with
  | zero => exact le_sup_of_le_left (inf_le_of_left_le (zero ▸ le))
  | succ k => exact (succ k).trans_le (inf_le_of_right_le (sup_le_sup_left (τ.right_mono (mono k.le_succ)) _))

end

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ} [W.IsNeutral]

theorem Setup.level (H : Setup J z centres x₀) (τ : Tensor S W Q) {x s α t : ℝ} {n : ℕ} (F : Window J x n s α)
    {new : Finset ℝ} (sub : new ⊆ centres) {Y : ℝ → K → ℕ → W.Sub} (mono : ∀ c κ, Monotone (Y c κ))
    (hY : ∀ c κ j, (Y c κ j).DegGE (-(b / θ))) (ht : t ∈ Set.Icc 0 (1 - 6 * θ - α)) (hα : 0 ≤ α) (hs : 0 ≤ s)
    {U N : Q.Sub} (hN : N = conditions J τ new Y 0)
    (hU : (τ.left (J.twist t) ⊓ U).DegGE (-(t * J.weight) * val (τ.left (J.twist t) ⊓ U) - b * (T + 1) / θ ^ 4))
    {δ δ' : Λ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (fermat : ∀ c ∈ new, ∀ κ, ∀ σ ≥ 0, σ + θ ≤ 1 →
      (J.jet t σ c (θ / 2 + 3 * θ ^ 2) κ ⊓ F.wide t).red δ' ≤ (J.jet t (σ + θ) c (θ / 2 + 3 * θ ^ 2) κ).red δ')
    {Z : ℕ → K → W.Lat} (maps' : ∀ k κ, Maps τ (τ.left (J.twist t) ⊓ U ⊓ N) (F.fine t k κ) (Z k κ))
    (maps : ∀ k κ, Maps τ (τ.left (J.twist t) ⊓ U) (F.fine t k κ) (δ +ᵥ Z k κ)) :
    ((1 - θ) * (b * s * θ ^ 2) * ∑ k ∈ range n, exp (x + k * θ ^ 2)) * val (τ.left (J.twist (t + α)) ⊓ U ⊓ N) +
      size (δ ⊔ δ') * relVal (τ.left (J.twist (t + α)) ⊓ U) N - size δ * relVal (τ.left (J.twist t) ⊓ U) N ≤
    2 * (b * (T + 1) / θ ^ 4) + s * θ ^ 2 * (1 + θ) * ∑ k ∈ range n, 𝔼 κ,
      slopeExcess (Z k κ).deg ⊥ ⊤ (-(b * ((1 - t + Γ * (s + θ)) * exp (x + k * θ ^ 2) + T))) := by
  have pos := H.pos; have hb := H.scale_pos; have hT := H.nonneg
  have level : t ∈ levels θ := ⟨ht.1, by linarith [ht.2]⟩
  have le₀ : τ.left (J.twist t) ⊓ U ≤ τ.left (J.twist t) := inf_le_left
  have next : τ.left (J.twist (t + α)) ⊓ U ≤ τ.left (J.twist t) ⊓ U ⊓
      (range n ×ˢ (univ : Finset K)).inf fun v => τ.left (F.fine t v.1 v.2) :=
    le_inf (inf_le_inf_right _ (τ.left_mono (J.twist_anti ht.1 (by linarith)))) (Finset.le_inf fun v hv =>
      inf_le_of_left_le (τ.left_mono (F.twist_le ht.1 _ (mem_range.1 (mem_product.1 hv).1) _)))
  generalize τ.left (J.twist t) ⊓ U = X₀ at *
  have infN {X} (le : X ≤ τ.left (J.twist t)) : X ⊓ N = X ⊓ conditions J τ new Y t := by
    rw [← inf_of_le_left le, inf_assoc, inf_assoc, hN, H.inf_conditions τ sub ht.1]
  have fine (v : ℕ × K) (_ : v ∈ range n ×ˢ univ) := τ.finDeg_left (F.slopes_fine level v.1 v.2).finDeg_left
  have h₁ := sub_le_sum_slopeExcess ((X₀ ⊓ N).red δ).deg hU.1 fine fun v _ =>
    (slopeExcess_values_le τ hU.1 inf_le_left le₀ (maps' v.1 v.2) (maps v.1 v.2) (F.slopes_fine level v.1 v.2)
      (-(t * J.weight))).trans (mul_le_mul_of_nonneg_right (F.relVal_le ht.1 _ _) slopeExcess_nonneg)
  have fin₁ := hU.1.inf (finDeg_finsetInf fine)
  have wide := τ.left_mono (F.inf_le ht.1)
  rw [map_inf, map_finset_inf, Function.comp_def] at wide
  replace wide := (inf_le_inf_right _ le₀).trans wide
  have le₁ := inf_le_of_left_le (b := (range n ×ˢ (univ : Finset K)).inf fun v => τ.left (F.fine t v.1 v.2)) le₀
  generalize (X₀ ⊓ (range n ×ˢ (univ : Finset K)).inf fun v => τ.left (F.fine t v.1 v.2)) = X₁ at *
  have slopes {v : ℝ × K} (hv : v ∈ new ×ˢ univ) {j} (hj : j ∈ range ⌊1 / θ⌋₊) :=
    H.slopes_centre level (H.order_mem hj) (sub (mem_product.1 hv).1) v.2
  have finC (v : ℝ × K) (hv : v ∈ new ×ˢ univ) := finDeg_finsetInf fun j hj =>
    (τ.finDeg_left (slopes hv hj).finDeg_left).sup (τ.finDeg_right (hY v.1 v.2 j).1)
  have h₂ := sub_le_sum_slopeExcess ((X₀ ⊓ N).red δ).deg fin₁ finC fun v hv =>
    (slopeExcess_chain_le τ (B := fun j => J.jet t (j * θ) v.1 (θ / 2 + 3 * θ ^ 2) v.2) (X' := X₀ ⊓ N) hδ hδ' fin₁ le₁ wide
      (by simp [J.jet_zero]) (mono v.1 v.2) (hY v.1 v.2) fun j hj =>
        ⟨(infN le₀).trans_le (inf_le_inf le₀ (inf_le (b := (v, j)) (mem_product.2 ⟨hv, hj⟩))), by
          have := (H.order_mem hj).2
          rw [Nat.cast_succ, add_one_mul] at this ⊢
          rw [inf_comm]
          exact fermat _ (mem_product.1 hv).1 _ _ (by positivity) this, slopes hv hj⟩).trans
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (H.relVal_centre ht.1 (H.order_mem hj) v.1 v.2)
      (div_pos hb pos).le)
  have fin₂ := fin₁.inf (finDeg_finsetInf finC)
  have eq := infN le₁
  rw [conditions, inf_product_left] at eq
  rw [← eq] at h₂ fin₂
  replace h₂ := h₂.trans ((sum_product _ _ _).symm.trans_le (H.cost_sum_conditions_le_div_pow_three sub))
  have h₃ := (τ.slopesLE_bot (F.slopes_wide ht) (.of_neutral .top)).bound fin₂ bot_le
    (inf_le_of_left_le (by simpa using wide))
  have h₄ := Lat.deg_mono (Sub.red_le_o hδ (X₀ ⊓ N)) (X₁ ⊓ N)
  have h₅ : ((X₀ ⊓ N).red δ).deg X₀ = X₀.deg - size δ * relVal X₀ N := by
    rw [Lat.deg, Sub.red_vol hδ, lengthMod_of_ge hδ inf_le_left]; rfl
  have h₆ := mul_le_mul_of_nonneg_left (relVal_mono next (le_refl N)) (size_nonneg (le_sup_of_le_left (b := δ') hδ))
  have : 0 ≤ 1 - θ := by linarith [H.tiny]
  have h₇ := mul_le_mul_of_nonneg_left (val_mono (inf_le_inf_right N next))
    (by positivity : 0 ≤ (1 - θ) * (b * s * θ ^ 2) * ∑ k ∈ range n, exp (x + k * θ ^ 2))
  have one : val X₁ - val (X₁ ⊓ N) ≤ 1 := by
    have := val_mono (le_top (a := X₁))
    rw [Bundle.val_top, τ.dim_eq, H.dim_eq, H.dim_curve] at this
    linarith [CompleteMetricLattice.val_nonneg (X₁ ⊓ N)]
  have h₈ := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ b * (1 / θ + T))
  simp only [show ∀ a c : ℝ, -a - (c - a) = -c from fun _ _ => by ring, ← mul_sum, sum_product] at h₁
  simp only [Sub.deg_bot, Bundle.val_bot, Lat.o_deg] at h₃ h₄
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [show relVal X₁ N = val X₁ - val (X₁ ⊓ N) from rfl] at h₆
  linear_combination h₁ + h₂ + h₃ + h₄ - h₅ + h₆ + h₇ + h₈ + hU.2 + H.mul_add_inv_pow_le_div_pow_four_for_cost + mul_nonneg hb.le hT

end FontaineMazurTheory.Fibres
