import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy.HullIntegralCost
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.JetBundle.Basic

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell SteinbergRankThree.Including

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {T T₀ : Frame Ω G P} {E γ φ ψ : Cell G} {N A C Y Z M g : Ω.Sub Unit} {R : Set Site} {c δ : ℝ}

theorem mul_excess_le_excess_jets_layers (m₀ : T₀ ∈ v.frames) (m : T ∈ v.frames) (e : S.Fits T₀ ψ) (f₀ : S.Fits T₀ φ) (f : S.Fits T φ) (s : φ.star.supp ⊆ S.nhd)
    (i : γ.Inside φ.star) (margin : φ.star.Margin E ψ) (sub : T.sites ⊆ R) (d : Disjoint T₀.sites R) (l : g ≤ T₀.space) (l' : C ≤ T.space)
    (o : On Rᶜ g) (o' : On R C) (h : ∀ u, γ.about u ≤ ψ → c ≤ exc g (T₀.K v.pt (γ.about u))) :
    c * exc C (T.K v.pt E) ≤ exc (C ⊓ g) (v.jets T₀ ψ (T.K v.pt φ)) := by
  have d' := d.mono_right sub
  rw [v.jets_K m₀ e m d' f₀ f, ← Jets.excess_inf_of_le₅ (inf_le_of_left_le l'), ← Frame.D_star, sup_inf_assoc_of_le _ ((Frame.D_le ..).trans inf_le_left),
    inf_comm _ T.space]
  have layer {A B C} := S.le_layer (f.star s) (f₀.star s) d'.symm v.pt (A := A) (B := B) (C := C) (E := ψ)
  generalize T.D T₀ φ.star ⊔ _ = J at *
  refine le_trans ?_ (excess_mono₃ le_rfl (le_sup_right (a := T.K v.pt E)))
  refine thin_layer_induction (Cell.zero_le E) (p := fun E => c * exc C (T.K v.pt E) ≤ exc (C ⊓ g) (T.K v.pt E ⊔ J))
    (by rw [T.K_zero, excess_eq_zero₂.2 l', mul_zero]; exact exc_nonneg ..) (i.inGraphs.mono fun α i A B u _ le top thin ih => ?_)
  obtain rfl | lt := le.eq_or_lt
  · exact ih
  replace i := (i.about u).mono le_rfl thin le_rfl
  have mem x y a b (p : (x, a) ∈ B) (n : (x, a) ∉ A) (q : (y, b) ∈ γ.about u) : (y, a + b) ∈ ψ := by
    obtain ⟨δ, d, j⟩ := exists_add_mem p
    have k := margin _ _ _ _ (i _ _ _ _ ((Cell.mem_sub (b := fun _ => δ)).2 ⟨fun _ => d, a, Cell.pos p, n, j⟩) q) (top p)
    rw [inv_mul_cancel_right] at k
    exact mem_of_le k ((Cell.pos p).add (Cell.pos q).le) fun _ => by simp only [Pi.add_apply]; linarith
  obtain ⟨⟨x, a⟩, p, n⟩ := SetLike.exists_of_lt lt
  replace h := h u fun ⟨y, b⟩ q => mem_of_le (mem x y a b p n q) (Cell.pos q) (le_add_of_nonneg_left (Cell.pos p).le)
  have k := T.K_anti v.pt le
  replace layer : (T.K v.pt B ⊔ J) ⊓ T.K v.pt A ≤ T.K v.pt B ⊔ T₀.K v.pt (γ.about u) := by
    grw [sup_inf_assoc_of_le _ k, layer le i mem]; order
  have step : exc (C ⊓ T.K v.pt A) (T.K v.pt B) * c ≤ exc (C ⊓ g ⊓ (T.K v.pt A ⊔ J)) (T.K v.pt B ⊔ J) := by
    refine (mul_le_mul_of_nonneg_left h (exc_nonneg ..)).trans ?_
    grw [← excess_inf_sup_of_on_compl₂ (S := R) (by sites [T.on_K v.pt A]) (by sites [T.on_K v.pt B]) o (by sites [T₀.on_K v.pt (γ.about u)]), ← layer,
      Jets.excess_inf_of_le₅ (inf_le_of_left_le inf_le_right)]
    exact excess_mono₃ (by order) le_rfl
  rw [← inf_eq_right.2 (sup_le_sup_right k J), Hulls.excess_inf_eq_add₂]
  nth_rw 1 [← inf_eq_right.2 k]
  rw [Hulls.excess_inf_eq_add₂]; linarith

theorem excess_jets_translate_of_const (m : T₀ ∈ v.frames) (f : S.Fits T₀ γ) {u} (f' : S.Fits T₀ (γ.about u)) (k : v.const g) (z : v.dom T₀ Z) :
    exc g (v.jets T₀ (γ.about u) Z) = exc g (v.jets T₀ γ Z) := by
  rw [← (v.act u).exc_apply_apply (v.const_le k) (v.field_jets m f z), v.act_jets m f z f', v.act_const u k]

theorem mul_excess_le_excess_inf_jets_of_const (m₀ : T₀ ∈ v.frames) (m : T ∈ v.frames) (e : S.Fits T₀ ψ) (f₀ : S.Fits T₀ φ) (f : S.Fits T φ) (s : φ.star.supp ⊆ S.nhd)
    (margin : φ.star.Margin E ψ) (sub : T.sites ⊆ R) (d : Disjoint T₀.sites R) (k : v.const g) (l : T₀.K v.pt φ.star ⊔ g = T₀.space) (l' : C ≤ T.space)
    (o : On Rᶜ g) (o' : On R C) : T₀.unit * φ.area * exc C (T.K v.pt E) ≤ exc (C ⊓ g) (v.jets T₀ ψ (T.K v.pt φ)) := by
  rw [← φ.area_star]
  refine le_of_tendsto (((φ.star.tendsto_area_lower.const_mul _).mul_const _).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ p => v.mul_excess_le_excess_jets_layers m₀ m e f₀ f s (inside_lower _ p) margin sub d (le_sup_right.trans l.le) l' o o' fun u h => ?_)
  have a := (f₀.star s).lower δ
  have q := v.excess_jets_translate_of_const m₀ a (e.mono h) k (Class.bot _)
  rw [v.jets_bot m₀ a, v.jets_bot m₀ (e.mono h), pow_unit, pow_unit] at q
  grw [q, ← S.exc_K a v.pt, ← l, excess_sup_le₂, excess_eq_zero₂.2 (T₀.K_anti _ (lower_le_self ..)), zero_add]

theorem le_acts_narrow (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T φ) (s : φ.star.supp ⊆ S.nhd) (i : φ.star.Margin E ψ) (l : Y ≤ T.space) :
    φ.area * exc Y (T.K v.pt E) ≤ ψ.area * v.acts ψ Y (T.K v.pt φ) := by
  obtain ⟨R, r, sub, y⟩ := Site.exists_large ((Site.eventually_subset T.countable).and (eventually_on Y))
  obtain ⟨T₀, m₀, e₀, f₀, d⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits f.small).and (v.fresh_disjoint r)).exists
  have h := v.mul_excess_le_excess_inf_jets_of_const m₀ m e₀ f₀ f s i sub d (v.const_space m₀) (sup_eq_right.2 (T₀.K_le ..)) l (by sites [T₀.on_space]) y
  have k := v.excess_jets_eq_acts m₀ e₀ (v.dom_K m (d.mono_right sub) φ) (On.compl y d)
  rw [pow_unit] at k
  exact le_of_mul_le_mul_left (by linarith) T₀.unit_pos

theorem into_thick (e : S.IsCell ψ) (m : T ∈ v.frames) (f : S.Fits T φ) (z : φ ≠ 0) (s : φ.star.supp ⊆ S.nhd) (i : φ.star.Margin E ψ) (le : E ≤ ψ)
    (p : 0 < δ) (half : δ ≤ 2⁻¹) (x : (sys N A).Over v.const v.field) (into : Into v.const δ (v.pad T φ) (sys N A)) (zero : v.acts ψ Y A = 0)
    (few : φ.area * exc N Y ≤ (1 + δ) * ψ.area * exc N A) (onto : (1 - δ) * (T.unit * ψ.area) ≤ exc T.space (T.K v.pt E)) :
    Into v.const (24 * δ) (v.pad T ψ) (sys N Y) := by
  have ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨R, r, sub, oN, oA, oY⟩ := Site.exists_large ((Site.eventually_subset T.countable).and <| (eventually_on N).and <|
    (eventually_on A).and (eventually_on Y))
  have oT := On.mono T.on_space sub
  have oK E := On.mono (T.on_K v.pt E) sub
  obtain ⟨Q, Q', F, q, q', q0, q0', o, o', rank, k, -, im, -, -, d⟩ := into.exists_spectators (δ := 3 * δ) v.rich v.const_swaps (v.over_pad m f z) x
    (by linarith) Set.countable_empty r (by simp) ⟨oT, oK _, oN, oA⟩
  rw [Set.empty_union] at o o'
  have mul {N A Q : Ω.Sub Unit} (n : On R N) (a : On R A) (o : On Rᶜ Q) : exc (N ⊓ Q) A = exc N A * rk Q := by
    simpa using excess_inf_sup_of_on_compl₂ n a o (Class.bot _)
  have t := v.const.inf (v.const_space m) q
  have b : v.field (F.preimage A) := Class.HasMap.preimage (v.const_le k) a
  have pφ := area_pos.2 z
  have pQ : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa)
  have pQ' : 0 < rk Q' := (rk_nonneg Q').lt_of_ne' (by simpa)
  have := e.pos
  rw [S.exc_K f] at rank d
  replace d := (excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le d))
  have small : exc (T.space ⊓ Q ⊓ F.preimage Y) (T.K v.pt E) ≤ 3 * δ * (T.unit * ψ.area * rk Q) := by
    refine le_of_mul_le_mul_left ((v.le_acts_narrow e m f s i (inf_le_of_left_le inf_le_left)).trans ?_) pφ
    grw [v.acts_le_add e (v.field_K m φ) (v.field.inf (v.const_le t) b) _ (T.space ⊓ Q ⊓ F.preimage Y), excess_self₃, acts_inf_source e t b inf_le_left,
      v.acts_preimage e a k, v.acts_mono e a a (F.gc.l_le inf_le_right) le_rfl, zero, d]
    linarith
  have size : exc (N ⊓ Q') Y ≤ (1 + δ) * (T.unit * ψ.area * rk Q) :=
    le_of_mul_le_mul_left (by rw [mul oN oY o']; linear_combination few * rk Q' - (1 + δ) * ψ.area * rank) pφ
  have big := (onto.trans (excess_mono₃ le_rfl (T.K_anti _ le)))
  have more : exc (T.space ⊓ Q ⊓ F.preimage Y) (T.K v.pt ψ) ≤ 4 * δ * (T.unit * ψ.area * rk Q) := by
    have top := T.exc_le v.pt (Cell.zero_le ψ)
    rw [T.K_zero, area_zero, excess_of_ge₂ (T.K_le ..)] at top
    rw [excess_of_ge₂ (T.K_le ..)] at onto
    grw [excess_triangle₄ _ (T.K v.pt E ⊓ Q), Jets.excess_inf_of_le₅ (inf_le_of_left_le inf_le_right), small, mul (oK _) (oK _) o, excess_of_ge₂ (T.K_anti _ le)]
    linear_combination (top + onto) * rk Q
  have pY : 0 < exc N Y := pos.trans_le (by simpa [zero, v.acts_const_left e a n] using v.acts_le_add e a a N Y)
  have two : δ * (T.unit * ψ.area * rk Q) ≤ 2 * δ * (exc T.space (T.K v.pt ψ) * rk Q) := by
    have := T.unit_pos
    linear_combination 2 * δ * rk Q * (big + half * (T.unit * ψ.area))
  replace big := mul_le_mul_of_nonneg_right big pQ.le
  refine SteinbergRankThree.Into.of_mul_const ?_ q q0 q' q0'
  rw [pad, ← sys_inf oT (oK _) o, ← sys_inf oN oY o']
  refine (into_of_map (ε := 20 * δ) (δ := 4 * δ) v.rich (mul oN oY o' ▸ mul_pos pY pQ') k im ?_ ?_ (by positivity)).mono (by linarith)
  · rw [dist_kernel, mul oT (oK _) o]; linarith [excess_preimage_le₆ im Y]
  · rw [mul oT (oK _) o]; linarith

theorem exists_reduced (m : T₀ ∈ v.frames) (f : S.Fits T₀ ψ) (z : v.dom T₀ Z) (k : v.const M) (t : On T₀.sitesᶜ M) (l : g ≤ M ⊓ T₀.space)
    (r : R.Countable) (d : Disjoint T₀.sites R) (oZ : On Rᶜ Z) (oM : On Rᶜ M) (o : On Rᶜ g) :
    ∃ U g', rk U = exc M Z ∧ On (T₀.sites ∪ R)ᶜ U ∧ On Rᶜ g' ∧ g' ≤ U ⊓ T₀.space ∧ (∀ B ≤ ψ, exc g (v.jets T₀ B Z) ≤ exc g' (T₀.K v.pt B)) ∧
      ∀ C A, On R C → On R A → v.field A → exc (C ⊓ g') (v.jets T₀ ψ A) ≤ exc (C ⊓ g) (v.jets T₀ ψ (Z ⊔ A)) := by
  obtain ⟨U, u, oU, i, sup, rank⟩ : ∃ U, v.const U ∧ On (T₀.sites ∪ R)ᶜ U ∧ Z ⊓ U = ⊥ ∧ Z ⊓ M ⊔ U = M ∧ rk U = exc M Z := by
    obtain ⟨U, u, -, i, s, k⟩ := v.rich.exists_compl_in (v.field_le_overfield_const z.1) k
    have : On T₀.sitesᶜ Z := z.2
    obtain ⟨g, e, o⟩ := exists_perm_off_family (T₀.countable.union r) (X := ![M, Z]) (Fin.forall_fin_two.2 ⟨show On _ M by sites, show On _ Z by sites⟩)
      fun _ : Unit => U
    have e₀ : perm g M = M := e 0
    have e₁ : perm g Z = Z := e 1
    exact ⟨perm g U, v.const.perm_mem g u, o (), by simpa [e₁] using congr(perm g $i), by simpa [e₀, e₁] using congr(perm g $s), by simpa⟩
  have u' : v.dom T₀ U := v.dom_const u (by sites)
  have oJ : On Rᶜ (v.jets T₀ ψ Z) := by sites [v.on_jets m f z oZ]
  have top : g ≤ v.jets T₀ ψ Z ⊔ U ⊓ T₀.space := by
    have h := (v.inf_le_jets m f k t).trans (v.jets_mono m f (v.dom_const k t) (Class.sup _ z u') (sup.ge.trans (sup_le_sup_right inf_le_left _)))
    rw [v.jets_sup m f z u', v.jets_const m f u u'.2, Frame.mark, ← sup_assoc, sup_eq_left.2 (v.K_le_jets T₀ ψ Z), pow_unit] at h
    exact l.trans h
  refine ⟨U, U ⊓ T₀.space ⊓ (g ⊔ v.jets T₀ ψ Z), rank, oU, by sites [T₀.on_space], inf_le_left, fun B b => ?_, fun C A oC oA a => ?_⟩
  · have h := le_inf top (le_sup_left (b := v.jets T₀ ψ Z))
    rw [sup_inf_assoc_of_le _ le_sup_right] at h
    refine (excess_mono₃ h le_rfl).trans ?_
    grw [v.jets_of_le m f z b, excess_sup_sup, excess_self₃, zero_add, pow_unit]
  replace a : v.dom T₀ A := ⟨a, by sites⟩
  have h : v.jets T₀ ψ (Z ⊔ A) ⊓ (U ⊓ T₀.space) ≤ v.jets T₀ ψ A := by
    have h := Jets.sup_pow_inf (A := A) (Q := Z) (R := U) (by sites) (by sites)
    simp only [i, pow_unit, sup_bot_eq] at h
    conv_rhs => rw [h, v.jets_inf m f (by in_class) (by in_class), sup_comm]
    grw [← v.jets_mono m f u' (Class.sup _ a u') le_sup_right, ← v.inf_le_jets m f u u'.2, pow_unit]
  grw [← h, Jets.excess_inf_of_le₅ (inf_le_of_right_le inf_le_left), inf_le_right (a := U ⊓ T₀.space), (On.indep_compl oC o).inf_sup (On.indep_compl oC oJ),
    excess_sup_le₂, excess_eq_zero₂.2 (inf_le_of_right_le (a := C) (v.jets_mono m f z (Class.sup _ z a) le_sup_left)), add_zero]

theorem le_excess_inf_jets_of_thin_frame (m₀ : T₀ ∈ v.frames) (m : T ∈ v.frames) (e : S.Fits T₀ ψ) (f₀ : S.Fits T₀ φ) (f : S.Fits T φ) (z : φ ≠ 0)
    (s : φ.star.supp ⊆ S.nhd) (i : γ.Inside φ.star) (margin : φ.star.Margin E ψ) (r : R.Countable) (sub : T.sites ⊆ R) (d : Disjoint T₀.sites R)
    (l : g ≤ M ⊓ T₀.space) (o : On Rᶜ g) (oM : On (T₀.sites ∪ R)ᶜ M) (oN : On R N) (oA : On R A) (x : (sys N A).Over v.const v.field) (p : 0 < δ)
    (into : Into v.const δ (v.pad T φ) (sys N A)) (h : ∀ u, γ.about u ≤ ψ → c ≤ exc g (T₀.K v.pt (γ.about u))) :
    exc N A * (c * exc T.space (T.K v.pt E) / (T.unit * φ.area) - 3 * δ * (T₀.unit * ψ.area * rk M)) ≤ exc (N ⊓ g) (v.jets T₀ ψ A) := by
  obtain ⟨V, w, s₀, d', vg, vM⟩ : ∃ V : Set Site, V.Countable ∧ T₀.sites ⊆ V ∧ Disjoint V R ∧ On V g ∧ On V M := by
    obtain ⟨V, s, w, vg⟩ := On.exists_countable o
    obtain ⟨V', s', w', vM⟩ := On.exists_countable oM
    exact ⟨T₀.sites ∪ (V ∪ V'), T₀.countable.union (w.union w'), by sites, by sites, by sites, by sites⟩
  have oT := On.mono T.on_space sub
  have oK E := On.mono (T.on_K v.pt E) sub
  obtain ⟨Q, Q', F, q, q', -, q0, oQ, oQ', rank, k, oF, im, -, -, near⟩ := into.exists_spectators (δ := 3 * δ) v.rich v.const_swaps (v.over_pad m f z) x
    (by linarith) w r d' ⟨oT, oK _, oN, oA⟩
  have pQ : 0 < rk Q' := (rk_nonneg Q').lt_of_ne' (by simpa)
  have a : v.dom T₀ A := ⟨(Sys.over_sys.1 x).2.1, by sites⟩
  have t := v.const.inf (v.const_space m) q
  have vT : On Vᶜ (T.space ⊓ Q) := by sites
  have t' : v.dom T₀ _ := v.dom_const t (by sites)
  have b : v.dom T₀ (F.preimage A) := Class.HasMap.preimage (v.dom_const k (by sites)) a
  have vb : On Vᶜ (F.preimage A) := Class.HasMap.preimage oF (by sites)
  have K := v.dom_K m (d.mono_right sub) φ
  have low := v.mul_excess_le_excess_jets_layers (R := Vᶜ) (C := T.space ⊓ Q) m₀ m e f₀ f s i margin (by sites) (by sites) (l.trans inf_le_right) inf_le_left (by sites) vT h
  have error : exc (v.jets T₀ ψ (T.space ⊓ Q ⊓ F.preimage A) ⊓ M) (v.jets T₀ ψ (T.K v.pt φ)) =
      T₀.unit * ψ.area * exc (T.space ⊓ Q ⊓ F.preimage A) (T.K v.pt φ) * rk M := by
    simpa [v.excess_jets_eq_mul m₀ e (Class.inf _ t' b) K] using excess_inf_sup_of_on_compl₂ (N' := M) (v.on_jets m₀ e (Class.inf _ t' b) (Class.inf _ vT vb))
      (v.on_jets m₀ e K (R := Vᶜ) (by sites [oK φ])) (by sites) (Class.bot _)
  have le : T.space ⊓ Q ⊓ g ≤ v.jets T₀ ψ (T.space ⊓ Q) := by grw [← v.inf_le_jets m₀ e t t'.2, pow_unit, l, inf_le_right (a := M)]
  have image : exc (T.space ⊓ Q ⊓ g) (v.jets T₀ ψ (T.space ⊓ Q ⊓ F.preimage A) ⊓ M) ≤ exc (N ⊓ g) (v.jets T₀ ψ A) * rk Q' := by
    rw [Jets.excess_inf_of_le₅ (inf_le_of_right_le (l.trans inf_le_left)), v.jets_inf m₀ e t' b, Hulls.excess_inf_right_of_le₂ le,
      v.jets_preimage_eq m₀ e a k (by sites), Hulls.excess_inf_right_of_le₂ (inf_le_of_right_le (l.trans inf_le_right))]
    refine (excess_preimage_le₆ (N' := N ⊓ Q' ⊓ g) ?_ _).trans_eq ?_
    · rw [Lin.Map.image_le_iff] at im ⊢
      exact F.preimage_inf .. ▸ inf_le_inf im (le_preimage (by sites))
    · rw [inf_right_comm]
      simpa using excess_inf_sup_of_on_compl₂ (S := V ∪ R) (N := N ⊓ g) (A := v.jets T₀ ψ A) (by sites) (by sites [v.on_jets m₀ e a oA]) oQ' (Class.bot _)
  have mul : exc (T.space ⊓ Q) (T.K v.pt E) = exc T.space (T.K v.pt E) * rk Q := by
    simpa using excess_inf_sup_of_on_compl₂ (N' := Q) oT (oK E) (by sites) (Class.bot _)
  replace near := (excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near))
  have := T.unit_pos; have := T₀.unit_pos; have := area_pos.2 z; have := ψ.area_nonneg; have := rk_nonneg M
  grw [mul, excess_triangle₄ (T.space ⊓ Q ⊓ g) (v.jets T₀ ψ (T.space ⊓ Q ⊓ F.preimage A) ⊓ M), image, error, near] at low
  rw [S.exc_K f] at rank low
  rw [show rk Q = exc N A * rk Q' / (T.unit * φ.area) by rw [← rank]; field] at low
  linear_combination (norm := (apply le_of_eq; field)) low / rk Q'

end SteinbergForms.Variety.Var
