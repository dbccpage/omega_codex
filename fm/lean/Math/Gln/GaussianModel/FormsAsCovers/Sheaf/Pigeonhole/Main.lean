import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Descent
import Gln.GaussianModel.AllRanks.Variety.SolvingEquations

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Polynomial Filter Topology Pigeon
open scoped Pointwise

namespace Pigeon

variable {K E A B β : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Ring A] [Ring B] [Fintype β] {Y : Pads K E} {D : Val E → ℝ} {N W : Set Y.F}
  {U U₀ : Set (Set Y.F)} {δ ε ε' η : ℝ} {m R Z z₀ : ℕ} {T : Bool → Finset ℕ}

def poly (c : Fin (m + 1) → A) : A[X] := ∑ k, monomial k.1 (c k)

theorem coeff_poly (c : Fin (m + 1) → A) (k) : (poly c).coeff k = if h : k < m + 1 then c ⟨k, h⟩ else 0 := by
  rw [poly, finsetSum_coeff]
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨k, h⟩ : Fin (m + 1)) fun j n => coeff_monomial_of_ne _ (Fin.val_ne_of_ne n).symm]; simp
  · exact Finset.sum_eq_zero fun j _ => coeff_monomial_of_ne _ (by omega)

theorem map_poly (φ : A →+* B) (c : Fin (m + 1) → A) : (poly c).map φ = poly (φ <| c ·) := by simp [poly, Polynomial.map_sum]

theorem tendsto_terms (h : Y.Axioms) {S : Set (ℕ → Y.F)} (f : S.Finite) (k : ∀ s ∈ S, UltraPower.mk late s ∈ Y.𝒜 D) :
    Tendsto (fun n => (· n) '' S) late (Y.sections D) := by
  induction S, f using Set.Finite.induction_on with
  | empty => exact Y.tendsto_sections.2 ⟨by simp, fun _ _ _ p => by simp [Pads.defect, excess_eq_zero, p.le]⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert] at k
    simpa only [Set.image_insert_eq] using! Y.tendsto_union.comp ((h.mk_mem_iff.1 k.1).prodMk (ih k.2))

theorem exists_denominator (h : Y.Axioms) (narrow : Narrow Y D δ W) (f : W.Finite) (u : U ∈ Y.sections D) (p : 0 < δ) :
    ∃ τ y : Y.F, 1 - ‖τ‖ ≤ 2 * δ ∧ ‖y‖ ≤ 2 * δ ∧ ∀ x ∈ Submodule.span Kᵐᵒᵖ W, ∃ b, (∀ g : 𝔖, {g • b} ∈ U) ∧ y ∣ ev x * τ - b := by
  obtain ⟨τ, y, unit, small, k⟩ := narrow
  obtain ⟨τ, rfl⟩ := UltraPower.mk_surjective late τ
  obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
  choose! b mem c e using k
  choose c' lift using fun s => UltraPower.mk_surjective late (c s)
  have := tendsto_terms (D := D) h (f.image fun s => (fun _ => ev s) * (fun n => od (τ n)) - y * c' s) (Set.forall_mem_image.2 fun s m => by
    rw [map_sub, map_mul, map_mul, lift, ← e s m, ← ev_mk, ← oddEmbedding_mk]; exact (sub_sub_cancel _ (b s)).symm ▸ mem s m)
  obtain ⟨n, good, a, b⟩ := ((this.eventually (Y.eventually_span u)).and <|
    (((UltraPower.tendsto_rank late τ).const_sub 1).eventually_le_const (u := 2 * δ) (by simpa [isUnit_iff_rank.1 unit])).and
      ((UltraPower.tendsto_rank late y).eventually_le_const (u := 2 * δ) (by linarith))).exists
  refine ⟨od (τ n), y n, by rwa [rank_ringHom], b, fun x m => ?_⟩
  obtain ⟨v, m, w, k, e⟩ := Submodule.mem_sup.1 (ev_mul_mem (v := τ n) (Y := .span _ ((fun s => ev s * od (τ n) - y n * c' s n) '' W) ⊔ ideal K (y n))
    (fun s m => Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨s, m, rfl⟩, _, ⟨_, rfl⟩, sub_add_cancel ..⟩) m)
  exact ⟨v, fun g => good g⁻¹ _ (by simp) (by simpa [Set.image_image]), by simpa [← e] using k⟩

theorem exists_away {α γ : Type} [MulAction 𝔖 α] [MulAction 𝔖 γ] [Nominal γ] {x : α} {y : γ} (h : x ⫫ y) (w : Frame) :
    ∃ g : 𝔖, g • y = y ∧ Lies (Set.range w)ᶜ (g • x) := by
  obtain ⟨a, p, l⟩ := h.exists_frame
  obtain ⟨b, S, u, v⟩ := Frame.exists_fresh (y, w)
  obtain ⟨g, e, rfl⟩ := Frame.exists_perm₁ (b := b) p ⟨S, u, (lies_prod.1 v).1⟩
  have k : a ⫫ g⁻¹ • w := by simpa using Apart.smul (x := g • a) (y := w) g⁻¹ ⟨S, u, (lies_prod.1 v).2⟩
  exact ⟨g, e, Frame.apart_iff.1 (by simpa using (Apart.smul g ⟨_, l, Frame.apart_iff.1 k⟩).symm)⟩

theorem lies_limit {F : Type} [OpField F] {x : ℕ → F} {S} (h : ∀ᶠ n in late, Lies S (x n)) : Lies S (UltraPower.mk late x) := by
  classical
  convert UltraPower.lies_mk (S := S) late (x := fun n => if Lies S (x n) then x n else 0) fun n => by split; exacts [‹_›, (lying F S).zero_mem] using 1
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (h.mono fun n h => by simp [h])

theorem exists_index {F : Type} [OpField F] {d : β → (ℕ → F)[X]} {Λ σ}
    (h : ∀ η > 0, ∀ᶠ n in late, ∃ i : _ × _, Near (Pi.evalRingHom (fun _ => F) n) R Z ε η i.1 i.2 d Λ σ) : ∃ T z₀, Near (UltraPower.mk late) R Z ε 0 T z₀ d Λ σ := by
  let S := (Fintype.piFinset fun _ : Bool => (Finset.Icc 1 R).powerset) ×ˢ Finset.range Z
  by_contra! n
  have (i : _ × _) : ∃ η > 0, ∀ᶠ n in late, ¬Near (Pi.evalRingHom (fun _ => F) n) R Z ε η i.1 i.2 d Λ σ := by
    by_contra! k
    exact n i.1 i.2 ((near_limit (ψ := Pi.evalRingHom fun _ => F) (l := late.toFilter) (tendsto_rk_mk late)).2 k)
  choose η p n using this
  obtain ⟨t, p, le⟩ := (eventually_mem_nhdsWithin.and (S.eventually_all.2 fun i _ => Ioc_mem_nhdsGT (p i))).exists
  obtain ⟨j, ⟨i, near⟩, n⟩ := ((h t p).and (S.eventually_all.2 fun i _ => n i)).exists
  have m : i ∈ S := Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun b => Finset.mem_powerset.2 (near.index.2.1 b), Finset.mem_range.2 near.index.2.2⟩
  exact n i m (near.mono (le i m).2)

theorem exists_near_poly_lies_compl (h : Y.Axioms) (narrow : Narrow Y D δ W) (f : W.Finite) (u : U ∈ Y.sections D) (u₀ : U₀ ∈ Y.sections 0) (p : 0 < δ) {g} {d : β → Y.F[X]}
    {Λ : Bool → K} {σ} (near : Near (.id _) R Z ε η T z₀ (fun i => (d i).map (moveHom g)) (emb K Y.F ∘ Λ) σ) (off : Λ ⫫ fun i k => ((d i).map (moveHom g)).coeff k) (w : Frame)
    (ok : ∀ b, (σ b).natDegree ≤ m ∧ ∀ k, (σ b).coeff k ∈ Submodule.span Kᵐᵒᵖ (od '' W)) (l : ε + 2 * ((Fintype.card β + 1) * (2 * δ)) ≤ ε') :
    ∃ (Λ : Bool → Y.F) (c : Bool → Fin (m + 1) → Y.F), (∀ b, {Λ b} ∈ U₀) ∧ (∀ b, Lies (Set.range w)ᶜ (Λ b)) ∧ (∀ b k, {c b k} ∈ U) ∧ Near (.id _) R Z ε' η T z₀ d Λ (poly <| c ·) := by
  obtain ⟨τ, y, a, b, k⟩ := exists_denominator h narrow f u p
  obtain ⟨g₀, e₀⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd f.countable
  let N := Set.range fun p : β × ℕ => (d p.1).coeff p.2
  have mem i k : (d i).coeff k ∈ N := ⟨(i, k), rfl⟩
  have cN : N.Countable := Set.countable_range _
  obtain ⟨g₁, e₁, off⟩ : ∃ g₁ : 𝔖, (∀ s ∈ N, move g s = g₁ • s) ∧ Lies (Set.range w)ᶜ (g₁⁻¹ • Λ) := by
    obtain ⟨g₁, e₁⟩ := exists_move_on g cN
    rw [show (fun i k => ((d i).map (moveHom g)).coeff k) = g₁ • fun i k => (d i).coeff k from funext₂ fun i k => (coeff_map ..).trans (e₁ _ (mem i k))] at off
    obtain ⟨k, e, l⟩ := exists_away (off.smul g₁⁻¹) w
    rw [inv_smul_smul, ← eq_inv_smul_iff] at e
    exact ⟨g₁ * k⁻¹, Set.forall_mem_range.2 fun p => (e₁ _ (mem ..)).trans (by rw [mul_smul]; exact congrArg _ (congrFun₂ e p.1 p.2)), by simpa [mul_smul]⟩
  obtain ⟨g₂, e₂⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.even (((cN.image (g₁ • ·)).union (Set.countable_range (emb K Y.F ∘ Λ))).image (g₀⁻¹ • ·))
  let act := MulSemiringAction.toRingHom 𝔖 Y.F
  choose c late dvd using fun b j => k (g₀⁻¹ • (σ b).coeff j) <| Submodule.span_mono (by rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; show g₀⁻¹ • move _ s ∈ W; simpa [e₀ s m]) <|
    map_mem_span (MulSemiringAction.toRingHom 𝔖 K g₀⁻¹) (act g₀⁻¹).toAddMonoidHom (by simp [act]) ((ok b).2 j)
  have e x (m : x ∈ (g₁ • ·) '' N ∪ Set.range (emb K Y.F ∘ Λ)) : act (g₂ * g₀⁻¹ * g₁)⁻¹ (ev (act g₀⁻¹ x)) = g₁⁻¹ • x :=
    (congrArg _ (e₂ _ ⟨x, m, rfl⟩)).trans (by simp [act, mul_smul])
  refine ⟨fun b => g₁⁻¹ • emb K Y.F (Λ b), fun b j => act (g₂ * g₀⁻¹ * g₁)⁻¹ (c b j), fun b => Y.one_mem_sections (Y.eventually_span u₀) g₁ _ (by simp) ?_,
    fun b => by simpa using (emb K Y.F).lies_iff.2 (off.apply b), fun _ _ => late .., ?_⟩
  · simpa using Submodule.smul_mem (.span Kᵐᵒᵖ (1 : Set Y.F)) (MulOpposite.op (Λ b)) (Submodule.subset_span Set.one_mem_one)
  convert (((near.map (act g₀⁻¹)).map ev).move (σ' := fun b => poly fun j : Fin (m + 1) => c b j) a b (fun b j => ?_) l).map (act (g₂ * g₀⁻¹ * g₁)⁻¹) using 2 with i b
  · ext j
    simp only [coeff_map, show moveHom g _ = _ from e₁ _ (mem i j)]
    rw [e _ (.inl ⟨_, mem i j, rfl⟩), inv_smul_smul]
  · exact (e _ (.inr ⟨b, rfl⟩)).symm
  · exact (map_poly ..).symm
  rw [coeff_poly, coeff_map, coeff_map]
  split_ifs
  exacts [dvd b j, by simp [coeff_eq_zero_of_natDegree_lt ((ok b).1.trans_lt (show m < j by omega))]]

end Pigeon

theorem exists_matching_off (k : ℝ) (e : ℝ → ℕ) (β : Type) [Fintype β] (a Z : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ,
    ∀ {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {H : Val E → ℝ} {J : ℕ} (d : β → Y.Lim[X]) (w : Frame),
      RamanujanBound.HardWith (lin K) k → Y.Axioms → 0 ≤ H → Grows Y H e → R ≤ J → (∀ i j, (d i).coeff j ∈ Y.𝒜 (a • H)) →
      ∃ M : Matching R ε (Z * J) d, ∀ b, Lies (Set.range w)ᶜ (M.Λ b) ∧ M.Λ b ∈ Y.𝒜 0 ∧ (M.σ b).natDegree ≤ ε * J ∧ ∀ j, (M.σ b).coeff j ∈ Y.𝒜 (ε • H) := by
  obtain ⟨θ, hθ, θ₁, θ₂⟩ : ∃ θ > (0 : ℝ), θ ≤ 1 ∧ θ ≤ ε / 2 := ⟨min 1 (ε / 2), by positivity, by simp⟩
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hθ (8 * (Fintype.card β + 1))
  have pos := mul_nonneg (Fintype.card β).cast_nonneg hδ.le
  obtain ⟨l, R, near⟩ := exists_near k (e δ) a Z β hθ θ₁
  refine ⟨R, fun {K E} _ _ _ _ Y H J d w hard h hH grows big mem => ?_⟩
  obtain ⟨z, long, near⟩ := near J big
  obtain ⟨d, rfl⟩ := (map_surjective _ (UltraPower.mk_surjective (F := Y.F) late)).comp_left d
  have fin : (⋃ i : Option β, Set.range (i.elim 1 d).coeff).Finite := Set.finite_iUnion fun _ => finite_range_coeff _
  have rays := ((tendsto_power h _ l).comp (tendsto_terms (D := a • H) h fin <| by
    simp only [Set.mem_iUnion]
    rintro _ ⟨_ | i, j, rfl⟩
    · by_cases c : j = 0 <;> simp [coeff_one, c, -nsmul_eq_mul]
      simpa using Y.𝒜_mono (nsmul_nonneg hH a) (Y.const_mem 1)
    · simpa using mem i j)).eventually (mul_smul l a H ▸ grows δ hδ (l * a))
  obtain ⟨c, sec, lim⟩ := Pads.exists_limit (X := Y) (D := fun j : Bool ⊕ Bool × Fin (⌊θ * J⌋₊ + 1) => j.elim 0 fun _ => ε • H)
    (P := fun η n c => (∀ b, Lies (Set.range w)ᶜ (c (.inl b))) ∧
      ∃ i : _ × _, Near (.id _) R z ε η i.1 i.2 (fun i => (d i).map (Pi.evalRingHom (fun _ => Y.F) n)) (c <| .inl ·) fun b => poly fun k => c (.inr (b, k)))
    (fun l => And.imp_right <| .imp fun _ h => h.mono l) fun U u η hη => by
      filter_upwards [rays] with n ⟨μ, hμ, r, narrow, few⟩
      have coeff (i : Option β) k : (i.elim 1 fun i => (d i).map (Pi.evalRingHom (fun _ => Y.F) n)).coeff k ∈ (· n) '' ⋃ i : Option β, Set.range (i.elim 1 d).coeff :=
        ⟨_, Set.mem_iUnion.2 ⟨i, k, rfl⟩, (coeff_map (Pi.evalRingHom (fun _ => Y.F) n) k).symm.trans (by cases i <;> simp)⟩
      obtain ⟨g, T, z₀, Λ, σ, near, off, ok⟩ := near r hard hμ (by linarith) (fin.image _) coeff few hη
      obtain ⟨Λ, c, p, off, q, near⟩ := exists_near_poly_lies_compl (ε' := ε) h narrow (finite_ray r)
        (Y.sections_mono (smul_le_smul_of_nonneg_right (by linarith) hH) (iInter_mem.2 fun j => u (.inr j) : _ ∈ Y.sections (ε • H)))
        (iInter_mem.2 fun b => u (.inl b)) hδ near off w ok (by linarith)
      exact ⟨Sum.elim Λ fun j => c j.1 j.2, Sum.forall.2 ⟨fun b => Set.mem_iInter.1 (p b) b, fun j => Set.mem_iInter.1 (q j.1 j.2) j⟩, off, (T, z₀), near⟩
  obtain ⟨T, z₀, near⟩ := exists_index (R := R) (Z := z) (ε := ε) (d := d) (Λ := (c <| .inl ·)) (σ := fun b => poly fun k => c (.inr (b, k))) fun η p =>
    (lim η p).mono fun n h => h.2.imp fun _ h => near_map.1 (by simp only [map_poly]; exact h)
  refine ⟨(near_map.2 near).matching long, fun b => ⟨lies_limit ((lim 1 one_pos).mono fun _ h => h.1 b), sec (.inl b), ?_, fun j => ?_⟩⟩
  · exact ((Nat.le_floor_iff (by positivity)).1 (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans k.is_le))).trans
      (by gcongr; linarith)
  simp only [Near.matching, map_poly, coeff_poly]
  split; exacts [sec (.inr _), zero_mem _]

theorem exists_matching (k : ℝ) (e : ℝ → ℕ) (β : Type) [Fintype β] (a Z : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℕ,
    ∀ {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {Y : Pads K E} {H : Val E → ℝ} {J : ℕ} (d : β → Y.Lim[X]),
      RamanujanBound.HardWith (lin K) k → Y.Axioms → 0 ≤ H → Grows Y H e → R ≤ J → (∀ i, (d i).natDegree ≤ J ∧ ∀ j, (d i).coeff j ∈ Y.𝒜 (a • H)) →
      ∃ M : Matching R ε (Z * J) d, ∀ b, M.Λ b ∈ Y.𝒜 0 ∧ (M.σ b).natDegree ≤ ε * J ∧ ∀ j, (M.σ b).coeff j ∈ Y.𝒜 (ε • H) :=
  (exists_matching_off k e β a Z hε).imp fun _ h _ _ _ _ _ _ _ _ _ d p q r s t u => (h d default p q r s t fun i => (u i).2).imp fun _ h b => (h b).2

end FormsAsCovers.Sheaf
