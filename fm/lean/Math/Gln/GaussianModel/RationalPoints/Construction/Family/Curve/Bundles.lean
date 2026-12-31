import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.LineBundleTwist
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Quadratic

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
open Filter Topology Lin.Sub Curve
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ β J : Type} [Finite ι] [Finite κ] [Finite β] [Finite J]
  {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {t : J → ℤ} {Y : (Fam (J → M k) L).Sub ι} {E' E : (Fam (J → M k) L).Sub κ}
  {c : κ → (J → M k) → k}

private def Restricts (c : κ → (J → M k) → k) (t : J → ℤ) (p : J → M k) (f : κ → M k → k) (D : M k →₀ ℤ) : Prop :=
  (∀ a, f a ∈ Sec D) ∧ ∀ᶠ u in general (M k), ∃ g ≠ 0, ∀ a, c a (move t u p) = g * f a u

omit [Uncountable k] in
variable (t) in
private theorem exists_restricts (r : ∀ᶠ p in general _, ∀ a, RegularAt (c a) p) : ∀ᶠ p in general _, ∃ f D, Restricts c t p f D := r.mono fun p r => by
  obtain ⟨D, f, g, -, -, m, e⟩ := exists_denominator fun a => ⟨0, RegularAt.comp (φ := (move t · p)) (f := c a) (by simpa using r a) (by fun_prop)⟩
  exact ⟨f, D, m, (e.filter_mono general_le_cofinite).mono fun u h => ⟨_, inv_ne_zero h.1, fun a => (h.2 a).trans (div_eq_inv_mul ..)⟩⟩

variable (t) in
private theorem Hyper.along [Fintype κ] (h : Hyper c E' E) (Y : (Fam (J → M k) L).Sub ι) {F : (J → M k) → L.Sub ι} (e : ∀ᶠ p in general _, Y.fibre p = F p) :
    ∀ᶠ p in general _, ∀ {f D}, Restricts c t p f D → let T := twisted f (fun u => E.fibre (move t u p)) fun u => F (move t u p)
      Tame {u | GoodAt T u} T ∧ Curve.height T = height t (E'.left ι ⊔ E.tens Y) ∧ generalFibreRank T = Nat.card ι * rk E' + rk Y := by
  filter_upwards [goodAt_line t (E'.left ι ⊔ E.tens Y) 0, height_fibre t (E'.left ι ⊔ E.tens Y), (h.fibre_tens Y).line t, e.line t, h.fibre.line t,
    (fibre_rk E').line t, (fibre_rk Y).line t] with p good ht a e b r r' f D res T
  have : ∀ᶠ u in general (M k), (E'.left ι ⊔ E.tens Y).fibre (move t u p) = T u := by
    filter_upwards [a, e, res.2] with u a e ⟨g, n, m⟩
    rw [a, e, show evalAt ι c (move t u p) = g • evalAt ι f u from ext_act fun x => by ext; simp [act_evalAt, m, Finset.mul_sum, mul_assoc], scalarComap_smul _ _ n]; rfl
  refine ⟨(good.isFamily.congr this).tame, (height_congr this).symm.trans ht, genericRank_eq_of_eventually ?_⟩
  filter_upwards [this, a, b, r, r'] with u e a b r r'
  rw [← e, a, ← left_sup_tens b.1 b.2.1, rk_left_sup_tens b.1 b.2.1, ← b.2.2, r, r']

private theorem height_left : height t (E.left Unit) = height t E := by
  rw [← height_kcomap (Y := E) (f := (Mat.pull (·, ())).toK k) fun x _ => mem_scalarMap.2 ⟨(x ·.1), trivial, by simp⟩]; congr 1; ext; simp [Unique.forall_iff]

private theorem Hyper.height_le (h : Hyper c E ⊤) : ∀ᶠ p in general _, ∀ {f D}, Restricts c t p f D → height t E ≤ .ofReal D.degree := by
  have := Fintype.ofFinite κ
  filter_upwards [h.along t ⊥ (fibre_bot _ Unit L), (fibre_top _ κ L).line t] with p a top f D res
  obtain ⟨tame, e, r⟩ := a res
  simp only [tens_bot, sup_bot_eq, height_left] at e
  rw [← e]
  refine le_of_tendsto (tame.tendsto_defect tendsto_degree_single) ((eventually_gt_atTop D.degree.natAbs).mono fun n big => ENNReal.ofReal_le_ofReal ?_)
  have l := rk_sections_twisted (c := f) (F := fun _ => (⊤ : L.Sub Unit)) (m := 1) (D := .single 0 n) (top.mono fun _ e => e ▸ Class.top _)
    (E := fun u => (⊤ : (Fam (J → M k) L).Sub κ).fibre (move t u p)) ((images_le res.1).trans scaled_one.ge) (by simp)
  rw [sections_congr (F' := fun _ => ⊤) (top.mono fun u e => by ext; simp [twisted, e])] at l
  have x := congrArg (Int.cast (R := ℝ)) ((isSystem_sec (.single (0 : M k) n)).finrank_eq (by simp; omega))
  have y := congrArg (Int.cast (R := ℝ)) ((isSystem_sec (D + .single (0 : M k) n)).finrank_eq (by simp; omega))
  have z := h.rk_eq
  simp [defect, r, rk_bot, Pi.bot_def] at l x y z ⊢; linear_combination l + y - Fintype.card κ * congrArg (Nat.cast (R := ℝ)) x + n * z

theorem fin_of_ordinary (o : (Ordinary k L).fam _ E) (t : J → ℤ) : Fam.Fin t E := by
  suffices ∀ (n : ℕ) (F : (Fam (J → M k) L).Sub κ), (Ordinary k L).fam _ F → Fam.Fin t F → E ≤ F → rk F < n → Fam.Fin t E from
    this (Nat.card κ + 1) ⊤ (Class.top _) (Class.top _) le_top (by simp)
  intro n
  induction n with intro F p f l r
  | zero => exact ((rk_nonneg F).not_gt (mod_cast r)).elim
  | succ n ih =>
    obtain rfl | l := l.eq_or_lt
    · exact f
    obtain ⟨c, H, reg, a, b, le⟩ := exists_hyper o p l
    obtain ⟨p, h, _, _, res⟩ := (a.height_le.and (exists_restricts t reg)).exists
    exact ih _ b.ordinary (Class.inf _ f (ne_top_of_le_ne_top (by simp) (h res))) (le_inf l.le le) (by push_cast at r; linarith [b.rk_eq])

private def surplus (t : J → ℤ) (Y : (Fam (J → M k) L).Sub ι) (E' E : (Fam (J → M k) L).Sub κ) : ℝ := Fam.deg t (E'.left ι ⊔ E.tens Y) -
  (Nat.card ι * Fam.deg t E' + (rk E - rk E') * Fam.deg t Y + rk Y * (Fam.deg t E - Fam.deg t E'))

private theorem Hyper.surplus_nonpos [Nonempty ι] (h : Hyper c E' E) (reg : ∀ᶠ p in general _, ∀ a, RegularAt (c a) p) (y : Fam.Fin t Y) :
    surplus t Y E' E ≤ 0 := eventually_const (f := general (J → M k)).1 <| by
  have := Fintype.ofFinite κ
  have e := fin_of_ordinary (h.fibre.mono fun _ => And.left) t
  have e' := fin_of_ordinary h.ordinary t
  filter_upwards [h.along t ⊥ (fibre_bot _ ι L), h.along t ⊤ (fibre_top _ ι L), h.along t Y (.of_forall fun _ => rfl), exists_restricts t reg, tame_line t Y,
    height_fibre t Y, eventually_genericRank_fibre_line t Y, h.fibre.line t] with p lo hi mid ⟨f, D, res⟩ tame ht r o
  obtain ⟨t₀, h₀, r₀⟩ := lo res
  obtain ⟨t₁, h₁, r₁⟩ := hi res
  obtain ⟨t₂, h₂, r₂⟩ := mid res
  rw [tens_bot, sup_bot_eq] at h₀; rw [tens_top, sup_eq_right.2 (left_mono h.le)] at h₁
  have a := deg_left (κ := ι) e
  have b := deg_left (κ := ι) e'
  have := height_twisted (d := Fam.deg t E - Fam.deg t E') t₀ t₁ (h₀.trans_ne (Class.left _ e')) (h₁.trans_ne (Class.left _ e))
    (by simp [Pi.top_def, Pi.bot_def, r₀, r₁, rk_bot]) (o.mono fun _ => And.left) res.1 tame t₂ (ht.trans_ne y) (h₂.trans_ne (fin_iff.1 (by in_class)))
    (by simp [Pi.bot_def, r₀, r₂, r, rk_bot]) (by simp only [Pi.top_def, Pi.bot_def, h₀, h₁, Fam.deg] at a b ⊢; linarith)
  simp only [Pi.bot_def, h₀, h₂, ht, r, surplus, ← h.rk_eq, Fam.deg] at this b ⊢; linarith

private theorem surplus_le {H} (l : E' ≤ H) (l' : H ≤ E) (e' : Fam.Fin t E') (h : Fam.Fin t H) (e : Fam.Fin t E) (y : Fam.Fin t Y) :
    surplus t Y E' E ≤ surplus t Y E' H + surplus t Y H E := by
  have := deg_super (t := t) (Y := E'.left ι ⊔ E.tens Y) (Y' := H.left ι) (by in_class) (by in_class)
  rw [sup_right_comm, sup_eq_right.2 (left_mono (κ := ι) l), sup_inf_assoc_of_le _ (left_mono l), deg_left h,
    show E.tens Y ⊓ H.left ι = H.tens Y by rw [tens, inf_right_comm, inf_eq_right.2 (left_mono (κ := ι) l'), tens]] at this
  simp only [surplus]; linarith

private theorem surplus_nonpos [Nonempty ι] (o' : (Ordinary k L).fam _ E') (o : (Ordinary k L).fam _ E) (l : E' ≤ E) (y : Fam.Fin t Y) : surplus t Y E' E ≤ 0 := by
  obtain ⟨n, r⟩ := exists_nat_gt (rk E)
  induction n generalizing E with
  | zero => exact ((rk_nonneg E).not_gt (mod_cast r)).elim
  | succ n ih =>
    obtain rfl | l := l.eq_or_lt
    · simp [surplus, tens, deg_left (fin_of_ordinary o t)]
    obtain ⟨c, H, reg, -, b, le⟩ := exists_hyper o' o l
    exact (surplus_le (le_inf l.le le) b.le (fin_of_ordinary o' t) (fin_of_ordinary b.ordinary t) (fin_of_ordinary o t) y).trans
      (add_nonpos (ih b.ordinary (le_inf l.le le) (by push_cast at r; linarith [b.rk_eq])) (b.surplus_nonpos reg y))

omit [Complete L] in
private theorem reindex_tens (Y : (Fam (J → M k) L).Sub Unit) : (E'.left Unit ⊔ E.tens Y).reindex (.prodPUnit κ) = E' ⊔ E ⊓ Y.pow κ := by
  rw [reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map]; congr 1 <;> ext <;> simp

section
variable (o' : (Ordinary k L).fam _ E') (o : (Ordinary k L).fam _ E) (l : E' ≤ E)
include o' o l

theorem deg_tens (_ : Fam.Fin t E') (_ : Fam.Fin t E) (h : Fam.Fin t Y) : Fam.deg t (E'.left ι ⊔ E.tens Y) =
    Nat.card ι * Fam.deg t E' + (rk E - rk E') * Fam.deg t Y + rk Y * (Fam.deg t E - Fam.deg t E') := by
  cases isEmpty_or_nonempty ι
  · rw [rk_eq_zero.1 ((rk_le_card (_ ⊔ E.tens Y)).trans (by simp) |>.antisymm (rk_nonneg _)), rk_eq_zero.1 ((rk_le_card Y).trans (by simp) |>.antisymm (rk_nonneg _))]
    simp [rk_bot]
  have z : surplus t Y (⊥ : (Fam (J → M k) L).Sub κ) ⊤ = 0 := by simp [surplus, rk_bot, deg_right h]
  refine sub_eq_zero.1 ((surplus_nonpos o' o l h).antisymm ?_)
  linarith [surplus_nonpos (Class.bot _) o' bot_le h, surplus_nonpos o (Class.top _) le_top h, surplus_le bot_le l (Class.bot _) ‹_› ‹_› h,
    surplus_le (bot_le (a := E)) le_top (Class.bot _) ‹_› (Class.top _) h]

end

theorem finite_of_fibre_eq_scalarMap {Y' : (Fam (J → M k) L).Sub κ} {A : (J → M k) → Matrix κ ι k} (h : Fam.Fin t Y) (a : Rational A)
    (e : ∀ᶠ p in general _, Y'.fibre p = (Y.fibre p).scalarMap₂ (A p)) : Fam.Fin t Y' := by
  obtain ⟨G, o, g⟩ := exists_graph (L := L) a
  refine cast (congrArg _ (eq_iff.2 ?_)) (Class.map (f := .snd) _ (Class.inf _ (fin_of_ordinary o t) (Class.comap (f := .fst) _ h)))
  filter_upwards [e, g, fibre_map (G ⊓ Y.comap .fst) .snd, fibre_inf G (Y.comap .fst), fibre_comap Y (.fst (κ := κ))] with p e g a b c
  rw [e, a, b, c]; ext; simp [g, (Equiv.sumArrowEquivProdArrow ..).symm.surjective.exists, and_comm]

theorem fin_of_kcomap {Y' : (Fam (J → M k) L).Sub κ} {A : (J → M k) → Matrix ι κ k} (h : Fam.Fin t Y) (a : Rational A)
    (e : ∀ᶠ p in general _, Y'.fibre p = (Y.fibre p).scalarComap (A p)) : Fam.Fin t Y' := by
  obtain ⟨G, o, g⟩ := exists_graph (L := L) a
  refine cast (congrArg _ (eq_iff.2 ?_)) (Class.map (f := .fst) _ (Class.inf _ (fin_of_ordinary o t) (Class.comap (f := .snd) _ h)))
  filter_upwards [e, g, fibre_map (G ⊓ Y.comap .snd) .fst, fibre_inf G (Y.comap .snd), fibre_comap Y (.snd (ι := κ))] with p e g a b c
  rw [e, a, b, c]; ext; simp [g, (Equiv.sumArrowEquivProdArrow ..).symm.surjective.exists]

section
variable (o' : (Ordinary k L).fam _ E') (o : (Ordinary k L).fam _ E) (l : E' ≤ E)
include o' o l

theorem exists_tens (r : rk E = rk E' + 1) {T : (Fam (J → M k) L).Sub (κ × ι)} (lo : E'.left ι ≤ T) (hi : T ≤ E.left ι) :
    ∃ Y : (Fam (J → M k) L).Sub ι, T = E'.left ι ⊔ E.tens Y ∧ (∀ t, Fam.Fin t T → Fam.Fin t Y) ∧ ∀ (P : Class L) [P.HasScalars k], P.fam _ T → P.fam _ Y := by
  have := Fintype.ofFinite κ
  obtain ⟨c, H, reg, -, b, le⟩ := exists_hyper o' o (l.lt_of_ne (by rintro rfl; simp at r))
  rw [← eq_of_le_of_rk_le (le_inf l le) (by linarith [b.rk_eq])] at b
  have a : Rational (evalAt ι c) := reg.mono fun p h _ _ => by
    simp only [evalAt, scalarMatrixOf, Matrix.of_apply, act_apply, Finset.sum_apply]; exact .sum _ fun a _ => (h a).mul (.const _)
  have f := fibre_of ((isFamily T).isFamily_scalarMap a)
  refine ⟨_, eq_iff.2 ?_, fun t h => finite_of_fibre_eq_scalarMap h a f, fun P _ h => (f.and h).mono fun _ h => h.1 ▸ P.kmap h.2⟩
  filter_upwards [f, b.fibre_tens (of fun p => (T.fibre p).scalarMap₂ (evalAt ι c p)), b.fibre, le_iff.1 lo, le_iff.1 hi, fibre_left ι E, fibre_left ι E'] with p f a b lo hi e e'
  rw [a, f, ← left_sup_tens b.1 b.2.1]; exact eq_left_sup_tens b.1 b.2.1 (b.2.2 ▸ e' ▸ lo) (e ▸ hi)

theorem exists_inf_pow (r : rk E = rk E' + 1) {T : (Fam (J → M k) L).Sub κ} (lo : E' ≤ T) (hi : T ≤ E) :
    ∃ Y : (Fam (J → M k) L).Sub Unit, T = E' ⊔ E ⊓ Y.pow κ ∧ (∀ t, Fam.Fin t T → Fam.Fin t Y) ∧ ∀ (P : Class L) [P.HasScalars k], P.fam _ T → P.fam _ Y :=
  let ⟨Y, e, f, m⟩ := exists_tens (ι := Unit) o' o l r (left_mono lo) (left_mono hi)
  ⟨Y, by rw [← reindex_tens, ← e]; ext; simp, fun t h => f t (Class.left _ h), fun P _ h => m P (Class.left _ h)⟩

theorem deg_inf_pow {Y : (Fam (J → M k) L).Sub Unit} (e' : Fam.Fin t E') (e : Fam.Fin t E) (h : Fam.Fin t Y) :
    Fam.deg t (E' ⊔ E ⊓ Y.pow κ) = Fam.deg t E' + (rk E - rk E') * Fam.deg t Y + rk Y * (Fam.deg t E - Fam.deg t E') := by
  rw [← reindex_tens, deg_reindex, deg_tens o' o l e' e h]; simp

end

variable {f : β → M k → k} {U : Submodule k (M k → k)} {a n : ℤ} {ℓ : (J → M k) → M k} {E : (Fam (J → M k) L).Sub β}

private theorem deg_of_factor {F : M k → L.Sub β} {v : J → ℤ} (one : ∀ u p, ℓ (move v u p) = ℓ p + u) (lin : ∀ u p, ℓ (move t u p) = ℓ p + n • u)
    (e : ∀ᶠ p in general _, E.fibre p = F (ℓ p)) (h : ∀ t, Fam.Fin t E) : Fam.deg t E = n ^ 2 * Fam.deg v E := by
  have q := deg_mem_intForms h
  have le {z} (o : Fam.deg z E = 0) x : Fam.deg (x + z) E ≤ Fam.deg x E := by
    have (j : ℕ) : Fam.deg (x + j • z) E = Fam.deg x E + j * (Fam.deg (x + z) E - Fam.deg x E) := by
      induction j using Nat.twoStepInduction with
      | zero | one => simp
      | more j a b =>
        have := q (x + (j + 1) • z) z
        simp only [succ_nsmul, ← add_assoc, add_sub_cancel_right] at this b ⊢; push_cast at b ⊢; linarith
    by_contra! l
    obtain ⟨j, l⟩ := exists_lt_nsmul (sub_pos.2 l) (-Fam.deg x E)
    rw [nsmul_eq_mul] at l; linarith [this j ▸ deg_nonpos]
  have z : Fam.deg (t - n • v) E = 0 := by
    rw [Fam.deg, height_of_invariant fun u => eq_iff.2 ?_]; · simp
    filter_upwards [fibre_pull E (move_surjective (t - n • v) u) (by fun_prop), e, (Morphism.general (by fun_prop) (move_surjective (t - n • v) u)).eventually e] with p a b c
    rw [a, b, c, show move (t - n • v) u p = move v (-n • u) (move t u p) by ext; simp [move]; module, one, lin]; simp
  rw [← IntForm.zsmul q]
  exact le_antisymm (by simpa using le z (n • v)) (by simpa using le ((IntForm.neg q _).trans z) t)

omit [Finite β] [Uncountable k] in
private theorem exists_translate (s : IsSystem U a) (m : ∀ b, f b ∈ U) (z : M k) :
    ∃ (D : _) (g : M k → k) (f' : β → M k → k), D.degree = a ∧ (∀ u, g u ≠ 0) ∧ (∀ b, f' b ∈ Sec D) ∧ ∀ b u, f b (z + u) = g u * f' b u := by
  obtain ⟨g, D, n, d, e⟩ := s.add z
  choose f' m e using fun b => mem_scaled.1 (e.le ⟨_, m b, rfl⟩)
  exact ⟨D, g, f', d, n, m, fun b u => add_comm u z ▸ (congrFun (e b) u).symm⟩

theorem deg_kernel [Fintype β] (s : IsSystem U a) (m : ∀ b, f b ∈ U) (free : ∀ u, ∃ b, f b u ≠ 0) {v : J → ℤ} (one : ∀ u p, ℓ (move v u p) = ℓ p + u)
    (lin : ∀ u p, ℓ (move t u p) = ℓ p + n • u) (e : ∀ᶠ p in general _, ∀ x, x ∈ E.fibre p ↔ ∑ b, f b (ℓ p) • x b = 0) :
    (Ordinary k L).fam _ E ∧ Fam.Fin t E ∧ Fam.deg t E = -(a * n ^ 2) := by
  classical
  have e : ∀ᶠ p in general _, E.fibre p = hyperplane L (f · (ℓ p)) := e.mono fun p e => by ext; rw [e, mem_hyperplane]
  have h : Hyper (fun b p => f b (ℓ p)) E ⊤ := ⟨by
    filter_upwards [e, fibre_top _ β L] with p e top
    rw [top, e]; refine ⟨Class.top _, fun l => ?_, by simp⟩
    rw [← ofSpace_top (k := k), hyperplane, ← ofSpace_ker, ofSpace_le_ofSpace] at l
    exact (free (ℓ p)).elim fun b n => n (by simpa [act_eq_mulVec] using congrFun (l (x := Pi.single b 1) trivial) ())⟩
  have fin := fin_of_ordinary h.ordinary
  refine ⟨h.ordinary, fin t, (deg_of_factor (F := fun u => hyperplane L (f · u)) one lin e fin).trans (eventually_const (f := general (J → M k)).1 ?_)⟩
  filter_upwards [h.along v ⊥ (fibre_bot _ Unit L), h.along v ⊤ (fibre_top _ Unit L), h.height_le (t := v), (fibre_top _ β L).line v] with p lo hi le top
  obtain ⟨D, g, f', rfl, ne, m, e⟩ := exists_translate s m (ℓ p)
  have res : Restricts (fun b p => f b (ℓ p)) v p f' D := ⟨m, .of_forall fun u => ⟨_, ne u, by simp [one, e]⟩⟩
  obtain ⟨t₀, h₀, r₀⟩ := lo res
  obtain ⟨t₁, h₁, r₁⟩ := hi res
  simp [height_left] at h₀ h₁
  have free u : ∃ b, f' b u ≠ 0 := (free (ℓ p + u)).imp fun b n => right_ne_zero_of_mul (e b u ▸ n)
  have := le_height_sub (m := 1) (D := 0) (W := .span k (.range f')) t₀ t₁ (h₀.trans_ne (fin v)) (h₁.trans_ne (by simp)) (by simp [Pi.top_def, Pi.bot_def, r₀, r₁, rk_bot])
    (scaled_one.trans_le <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun b => ⟨fun a _ => (Pi.single b 1 : β → k) a, fun _ => mem_sec_zero.2 ⟨_, rfl⟩,
      top.mono fun _ e => by simp [e], by ext; simp [Pi.single_apply]⟩) (by simp) (Submodule.span_le.2 (Set.range_subset_iff.2 m))
    fun u => (free u).elim fun b n => ⟨_, mem_span_self f' b, n⟩
  have pos : 0 ≤ D.degree := not_lt.1 fun l => (free 0).elim fun b n => n (congrFun (((isSystem_sec D).eq_bot l).le (m b)) 0)
  simp [Pi.top_def, Pi.bot_def, h₀, h₁] at this
  rw [Fam.deg, (ENNReal.toReal_le_of_le_ofReal (mod_cast pos) (le res)).antisymm this]; ring

theorem deg_line (s : IsSystem U a) (m : ∀ b, f b ∈ U) (free : ∀ u, ∃ b, f b u ≠ 0) {v : J → ℤ} (one : ∀ u p, ℓ (move v u p) = ℓ p + u)
    (lin : ∀ u p, ℓ (move t u p) = ℓ p + n • u) (e : ∀ᶠ p in general _, ∀ x, x ∈ E.fibre p ↔ ∃ y, x = fun b => f b (ℓ p) • y) :
    (Ordinary k L).fam _ E ∧ Fam.Fin t E ∧ Fam.deg t E = -(a * n ^ 2) := by
  classical
  have := Fintype.ofFinite β
  let F u : L.Sub β := scalarMap₂ (.of fun b (_ : Unit) => f b u) ⊤
  have eq : ∀ᶠ p in general _, E.fibre p = F (ℓ p) := e.mono fun p e => by
    ext; simp [e, F, act_eq, (Equiv.funUnique Unit L.M).symm.surjective.exists, eq_comm]
  have o : (Ordinary k L).fam _ E := eq.mono fun _ e => e ▸ Class.kmap _ (Class.top _)
  have fin := fin_of_ordinary o
  suffices Fam.deg v E = -a from ⟨o, fin t, by rw [deg_of_factor one lin eq fin, this]; ring⟩
  obtain ⟨b, n⟩ := free 0
  have few := s.eventually_ne_zero (m b) fun z => n (congrFun z 0)
  refine le_antisymm ?_ ?_
  · have := (eventually_cofinite.1 few).to_subtype
    obtain ⟨r, hr⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun u : {u | ¬f b u ≠ 0} => Fintype.linearCombination k (f · u))
      fun u => (free u).elim fun b n => ⟨Pi.single b 1, by simpa⟩
    let g := ∑ b, r b • f b
    have free u : g u ≠ 0 ∨ f b u ≠ 0 := or_iff_not_imp_right.2 fun z => by simpa [g, Fintype.linearCombination_apply] using hr ⟨u, z⟩
    let A : Matrix Bool β k := scalarMatrixOf k fun x i => if i then x b else -∑ b, r b • x b
    refine (deg_le_deg_scalarMap A (fin v)).trans_eq <| (deg_kernel (n := 1) (f := fun i : Bool => if i then g else f b) s
      (by simpa [m] using sum_mem fun b _ => U.smul_mem _ (m b)) (by simpa [or_comm] using free) one (by simpa) ?_).2.2.trans (by simp)
    filter_upwards [e, eventually_fibre_scalarMap_eq E A] with p e a x
    have ev (y : L.M) : act A (fun b => f b (ℓ p) • y) = fun i => if i then f b (ℓ p) • y else -(g (ℓ p) • y) := by simp [A, g, smul_smul, Finset.sum_smul]
    simp only [a, mem_scalarMap, e, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    refine ⟨by rintro ⟨_, ⟨y, rfl⟩, rfl⟩; simp [ev, smul_comm (g _)], fun z => ?_⟩
    obtain n | n := free (ℓ p)
    · refine ⟨_, ⟨-(g (ℓ p))⁻¹ • x false, rfl⟩, funext fun i => smul_right_injective _ n ?_⟩
      rw [ev]; cases i <;> simp [n, eq_neg_of_add_eq_zero_left z, smul_comm (f b _)]
    · refine ⟨_, ⟨(f b (ℓ p))⁻¹ • x true, rfl⟩, funext fun i => smul_right_injective _ n ?_⟩
      rw [ev]; cases i <;> simp [n, eq_neg_of_add_eq_zero_right z, smul_comm (g _)]
  · have off {u} (n : f b u ≠ 0) : F u ⊓ hyperplane L (Pi.single b (1 : k)) = ⊥ ∧ F u ≠ ⊥ := by
      refine ⟨le_bot_iff.1 ?_, fun z => ?_⟩
      · rintro _ ⟨⟨y, -, rfl⟩, z⟩; simp_all [mem_hyperplane, act_eq, Pi.single_apply]
      · have := rank_scalarMap_eq_of_injOn (X := (⊤ : L.Sub Unit)) (f := .of fun b _ => f b u) fun x _ z => funext fun _ => by simpa [act_apply, n] using congrFun z b
        rw [show scalarMap₂ _ ⊤ = _ from z] at this; simp [rk_bot] at this
    have h : Hyper (fun a _ => (Pi.single b 1 : β → k) a) ⊥ E := ⟨by
      let H := const (J → M k) (hyperplane L (Pi.single b (1 : k)))
      have r : ∀ᶠ p in general _, rk (E.fibre p ⊓ hyperplane L (Pi.single b (1 : k))) = rk (E ⊓ H) ∧ rk (E.fibre p) = rk E := by
        filter_upwards [fibre_rk E, fibre_rk (E ⊓ H), fibre_inf E H, fibre_const _ (hyperplane L (Pi.single b (1 : k)))] with p a b c d
        exact ⟨by rw [← b, c, d], a⟩
      filter_upwards [r, (r.and eq).line v, Class.fam_apply.1 o, fibre_bot _ β L] with p r l o z
      obtain ⟨u, ⟨r', e⟩, n⟩ := (l.and (((add_right_injective (ℓ p)).tendsto_cofinite.eventually few).filter_mono general_le_cofinite)).exists
      rw [e, one, (off n).1, rk_bot, ← r.1, ← r.2, eq_comm, rk_eq_zero] at r'
      exact ⟨o, fun l => (off n).2 (rk_eq_zero.1 (r'.2.trans (rk_eq_zero.2 ((inf_eq_left.2 l).symm.trans r'.1)))), z.trans r'.1.symm⟩⟩
    refine eventually_const (f := general (J → M k)).1 ?_
    filter_upwards [h.along v ⊥ (fibre_bot _ Unit L), h.along v ⊤ (fibre_top _ Unit L), e.line v] with p lo hi on
    obtain ⟨D, g, f', rfl, ne, m, e⟩ := exists_translate s m (ℓ p)
    have res : Restricts (fun a _ => (Pi.single b 1 : β → k) a) v p (fun a _ => (Pi.single b 1 : β → k) a) 0 :=
      ⟨fun _ => mem_sec_zero.2 ⟨_, rfl⟩, .of_forall fun u => ⟨1, by simp⟩⟩
    obtain ⟨t₀, h₀, r₀⟩ := lo res
    obtain ⟨t₁, h₁, r₁⟩ := hi res
    simp [height_left] at h₀ h₁
    have := le_height_sub (m := f' b) (D := D) (W := Sec 0) t₀ t₁ (h₀.trans_ne (by simp)) (h₁.trans_ne (fin v)) (by simp [Pi.top_def, Pi.bot_def, r₀, r₁, rk_bot])
      (by
        rintro _ ⟨_, z, rfl⟩
        obtain ⟨r, rfl⟩ := mem_sec_zero.1 z
        exact ⟨(r • f' ·), fun _ => Submodule.smul_mem _ _ (m _), on.mono fun u h y => (h _).2 ⟨(r / g u) • y, by
          simp only [one, e, smul_smul]; congr! 2; simp [field, ne]⟩, by ext; simp [Pi.single_apply, mul_comm]⟩)
      ((((add_right_injective (ℓ p)).tendsto_cofinite.eventually few).filter_mono general_le_cofinite).mono fun u n => right_ne_zero_of_mul (e b u ▸ n)) le_rfl
      fun _ => ⟨_, mem_sec_zero.2 ⟨1, rfl⟩, one_ne_zero⟩
    simpa [Pi.top_def, Pi.bot_def, h₀, h₁, Fam.deg] using this

end GaussianFoundations.Points.Construction.Fam
