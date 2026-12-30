import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.MixedLengths

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open QuaternionForms hiding red ulim len
open scoped ENNReal Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {t r : ℝ} {D : ℝ × ℝ}

variable (S) in
def Square.Grows : Prop := ∀ {ι : Type} [Fintype ι] {f : ι → S.R} {D : ι → ℝ × ℝ} {w b b' : ℝ} (t : ℝ), (∀ j, f j ∈ S.sec (D j)) → (∀ j, (D j).2 ≤ w) → 0 < b → 0 < b' →
  (S.G (⨆ j, S.im (f j) ((t, b) - D j)) ⊥).toReal / b ^ S.d ≤ (S.G (⨆ j, S.im (f j) ((t, w + b') - D j)) ⊥).toReal / b' ^ S.d

variable (S) in
structure Square.Solves : Prop where
  solve {ι : Type} [Fintype ι] {g : ι → S.R} {D : ι → ℝ × ℝ} {x : S.R} {a b r : ℝ} : 0 < a → 0 < b → 0 ≤ r →
    S.G (S.im x (a, b)) (⨆ j, S.im (g j) (D j)) ≤ .ofReal (r * (S.vol * (a * b) ^ S.d)) →
      ∃ τ ∈ S.sec (a, b), 1 - r ≤ ‖τ‖ ∧ ∃ c : ι → S.R, (∀ j, c j ∈ S.sec (D j)) ∧ x * τ = ∑ j, g j * c j
  rank (τ : S.R) {a b : ℝ} : 0 < a → 0 < b → .ofReal (‖τ‖ * (S.vol * (a * b) ^ S.d)) ≤ S.G (S.im τ (a, b)) ⊥

theorem tendsto_shift {f : ℝ → ℝ} {d : ℕ} {c : ℝ} (h : Tendsto (fun b => f b / b ^ d) atTop (𝓝 c)) (w : ℝ) : Tendsto (fun b => f (w + b) / b ^ d) atTop (𝓝 c) := by
  have far := tendsto_atTop_add_const_left _ w tendsto_id
  have := (h.comp far).mul (((tendsto_id.const_div_atTop w).add_const 1).pow d)
  rw [zero_add, one_pow, mul_one] at this
  refine this.congr' (((eventually_gt_atTop 0).and (far.eventually_gt_atTop 0)).mono fun b ⟨p, (q : 0 < w + b)⟩ => ?_)
  dsimp; rw [div_add_one p.ne', div_pow]; field_simp

open Polynomial in
theorem eq_coeff {p : ℝ[X]} {d : ℕ} {c : ℝ} (h : Tendsto (fun b => p.eval b / b ^ d) atTop (𝓝 c)) : c = p.coeff d := by
  induction d generalizing p with
  | zero =>
    obtain ⟨e, l⟩ := (tendsto_nhds_iff p).1 (by simpa using h)
    rw [← e, leadingCoeff, natDegree_eq_zero_iff_degree_le_zero.2 l]
  | succ d i =>
    rw [← coeff_divX]; refine i ?_
    have := h.sub ((tendsto_pow_atTop d.succ_ne_zero).const_div_atTop (p.coeff 0))
    rw [sub_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun b q => ?_)
    have e := congrArg (eval b) p.divX_mul_X_add
    simp only [← e, eval_add, eval_mul, eval_X, eval_C, pow_succ]; field_simp; ring

namespace Fibre
variable (K : Fibre S)

def Bounds : Prop := ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {f : ι → S.R} {g : ι' → S.R} {t : ι → ℝ} {t' : ι' → ℝ} {r : ℝ}, 0 ≤ r →
  (∀ᶠ b in atTop, S.G (⨆ j, S.im (f j) (t j, b)) (⨆ j, S.im (g j) (t' j, b)) ≤ .ofReal (r * b ^ S.d)) →
    K.G (⨆ j, (K.Γ (t j)).map (K.act (f j))) (⨆ j, (K.Γ (t' j)).map (K.act (g j))) ≤ .ofReal r

def Agrees : Prop := ∀ {ι : Type} [Fintype ι] {f : ι → S.R} {D : ι → ℝ × ℝ} (t : ℝ), (∀ j, f j ∈ S.sec (D j)) →
  Tendsto (fun b => (S.G (⨆ j, S.im (f j) ((t, b) - D j)) ⊥).toReal / b ^ S.d) atTop (𝓝 (K.len (⨆ j, (K.Γ (t - (D j).1)).map (K.act (f j)))))

namespace Agrees
variable {K} (h : K.Agrees) {X Y : Finset ((ℝ × ℝ) × S.R)} {F : Set S.R}
include h

theorem tendsto (t : ℝ) (x : ∀ e ∈ X, e.2 ∈ S.sec e.1) (y : ∀ e ∈ Y, e.2 ∈ S.sec e.1) :
    Tendsto (fun b => (S.G (⨆ e ∈ X, S.im e.2 ((t, b) - e.1)) (⨆ e ∈ Y, S.im e.2 ((t, b) - e.1))).toReal / b ^ S.d) atTop
      (𝓝 (K.G (⨆ e ∈ X, (K.Γ (t - e.1.1)).map (K.act e.2)) (⨆ e ∈ Y, (K.Γ (t - e.1.1)).map (K.act e.2))).toReal) := by
  classical
  have := (h t fun e : (Y ∪ X : Finset _) => (Finset.mem_union.1 e.2).elim (y e) (x e)).sub (h t fun e : Y => y e e.2)
  have a {X : Finset _} (x : ∀ e ∈ X, Prod.snd e ∈ S.sec e.1) (b Z) : S.G (⨆ e ∈ X, S.im e.2 ((t, b) - e.1)) Z ≠ ∞ :=
    Square.ne_top (D := (t, b)) (iSup₂_le fun e m => by simpa using im_le (x e m) ((t, b) - e.1))
  have b {X : Finset ((ℝ × ℝ) × S.R)} (x : ∀ e ∈ X, Prod.snd e ∈ S.sec e.1) (Z) : K.G (⨆ e ∈ X, (K.Γ (t - e.1.1)).map (K.act e.2)) Z ≠ ∞ :=
    K.ne_top (t := t) (iSup₂_le fun e m => by simpa using K.map_le (x e m) (t - e.1.1))
  simpa only [iSup_subtype, Finset.iSup_union, len, Gauge.sup_left, sup_bot_eq, ENNReal.toReal_add (a y _ _) (a x _ _), ENNReal.toReal_add (b y _) (b x _), add_div,
    add_sub_cancel_left] using this

theorem row {ι : Type} [Fintype ι] {f : ι → S.R} (m : ∀ j, f j ∈ S.sec D) (t) :
    Tendsto (fun b => (S.G (⨆ j, S.im (f j) (t, b)) ⊥).toReal / b ^ S.d) atTop (𝓝 (K.len (⨆ j, (K.Γ t).map (K.act (f j))))) := by
  simpa [Prod.sub_def] using tendsto_shift (h (D.1 + t) m) D.2

theorem size (grows : S.Grows) (sub : F ⊆ S.sec D) (t) : Tendsto (fun b => S.size F (t, b) / b ^ S.d) atTop (𝓝 (K.len (K.mul F (K.Γ t)))) := by
  have row (s : Finset F) := h.row (fun f : s => sub f.1.2) t
  have fin (E) : S.G (⨆ f ∈ F, S.im f E) ⊥ ≠ ∞ := Square.ne_top (iSup₂_le fun _ m => im_le (sub m) E)
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => ?_⟩
  · obtain ⟨s, small⟩ := K.exists_finset (Y := ⊥) (Z := fun f : F => (K.Γ t).map (K.act f)) (K.mul_le sub t) (K.G.eq_zero (le_sup_of_le_left iSup_subtype'.le))
      (ENNReal.ofReal_pos.2 (sub_pos.2 l))
    replace small := ENNReal.toReal_lt_of_lt_ofReal small
    rw [sup_bot_eq, K.len_sub (K.mul_le sub t) (K.G.eq_zero (iSup₂_le fun f _ => K.le_mul f.2)), sub_lt_sub_iff_left, iSup_subtype'] at small
    filter_upwards [(row s).eventually_const_lt small, eventually_gt_atTop 0] with b l p
    exact l.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono (fin _) (S.G.mono_left (iSup_le fun f => le_iSup₂_of_le f.1.1 f.1.2 le_rfl))) (by positivity))
  · have lim := tendsto_shift (f := fun b => K.len (K.mul F (K.Γ t)) * b ^ S.d) (d := S.d)
      (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b p => (mul_div_cancel_right₀ _ (by positivity)).symm)) D.2
    filter_upwards [lim.eventually_lt_const l, eventually_gt_atTop 0, eventually_gt_atTop (-D.2)] with b l p q
    replace q : 0 < D.2 + b := by linarith
    have pos := K.len_nonneg (X := K.mul F (K.Γ t))
    refine l.trans_le' (div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_) (by positivity))
    have mono : Monotone fun s : Finset F => ⨆ f ∈ s, S.im f (t, b) := fun _ _ l => biSup_mono fun _ m => l m
    rw [iSup_subtype', iSup_eq_iSup_finset, S.G.iSup_left mono.directed_le]
    refine iSup_le fun s => (ENNReal.le_ofReal_iff_toReal_le (Square.ne_top (iSup₂_le fun f _ => im_le (sub f.2) _)) (by positivity)).2 ((div_le_iff₀ (by positivity)).1 ?_)
    refine (ge_of_tendsto (row s) ((eventually_gt_atTop 0).mono fun b' p' => ?_)).trans (K.len_mono (K.mul_le sub t) (K.G.eq_zero (iSup_le fun f => K.le_mul f.1.2)))
    rw [iSup_subtype']
    simpa [Prod.sub_def] using grows (D.1 + t) (fun f : s => sub f.1.2) (fun _ => le_rfl) q p'

theorem isFlat (grows : S.Grows) (scalars : S.HasScalars) (solves : S.Solves) : K.IsFlat where
  tendsto := h.tendsto
  generate {D t} pD p := by
    have one := h.size (F := {1}) grows (Set.singleton_subset_iff.2 S.one_mem) (D.1 + t)
    rw [show K.mul {1} (K.Γ (D.1 + t)) = K.Γ (D.1 + t) by ext; simp [mul]] at one
    refine ((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right (K.ne_top le_rfl)
    rw [K.len_sub le_rfl (K.G.eq_zero (K.mul_le (F := {s | s ∈ S.sec D ∧ ∀ f, Commute s f}) (fun _ => And.left) t)), sub_eq_zero]
    refine tendsto_nhds_unique (tendsto_shift one D.2) ((h.size grows (fun _ => And.left) t).congr' ((eventually_gt_atTop 0).mono fun b q => ?_))
    have := S.G.add_of_le (iSup₂_le fun s (m : s ∈ {s | s ∈ S.sec D ∧ ∀ f, Commute s f}) => im_le m.1 (t, b)) bot_le
    rw [scalars D pD t p b q, zero_add] at this
    exact congrArg (ENNReal.toReal · / _) (this.trans (by congr 1; ext; simp [im, Prod.add_def]))
  solve {𝔞 x D t ε} sub mx p l := by
    classical
    have pv := S.vol_pos
    have pε : 0 < ε := pos_of_mul_pos_left (ENNReal.ofReal_pos.1 l.pos) (by positivity)
    obtain ⟨E, small⟩ := K.exists_finset (Y := ⊥) (Z := fun e : {e : (ℝ × ℝ) × S.R // e.2 ∈ 𝔞 e.1} => (K.Γ (D.1 + t - e.1.1.1)).map (K.act e.1.2)) (K.span_le sub (D.1 + t))
      (K.G.eq_zero (le_sup_of_le_left (iSup_le fun D => iSup₂_le fun f m => le_iSup_of_le ⟨(D, f), m⟩ le_rfl))) (tsub_pos_of_lt l)
    have lim := tendsto_shift (h.tendsto (X := {(D, x)}) (Y := E.image Subtype.val) (D.1 + t) (by simpa) (Finset.forall_mem_image.2 fun e _ => sub _ e.2)) D.2
    simp only [Finset.iSup_singleton, Finset.iSup_finset_image, ← Prod.mk_add_mk, add_sub_cancel_left, sup_bot_eq] at lim small
    obtain ⟨b, near, q⟩ := ((lim.eventually_le_const (ENNReal.toReal_lt_of_lt_ofReal ((K.G.triangle ..).trans_lt (lt_tsub_iff_left.1 small)))).and (eventually_gt_atTop 0)).exists
    rw [iSup_subtype', div_le_iff₀ (by positivity), mul_assoc, mul_assoc, ← mul_pow, ← ENNReal.le_ofReal_iff_toReal_le (Square.ne_top (im_le mx _)) (by positivity)] at near
    obtain ⟨τ, mτ, rank, c, mc, e⟩ := solves.solve p q pε.le near
    refine ⟨b, τ, mτ, e ▸ sum_mem fun j _ => AddSubgroup.subset_closure ⟨_, _, j.1.2, _, mc j, rfl⟩, fun u pu => ENNReal.ofReal_le_of_le_toReal ?_⟩
    have := h.row (fun _ : Unit => mτ) u
    simp only [iSup_const] at this
    refine ge_of_tendsto this ((eventually_gt_atTop 0).mono fun b q => ?_)
    grw [le_div_iff₀ (by positivity), ← (ENNReal.ofReal_le_iff_le_toReal (Square.ne_top (im_le mτ _))).1 (solves.rank τ pu q), rank]
    exact le_of_eq (by ring)

theorem hasVolumes (grows : S.Grows) (volumes : S.HasVolumes A) : K.HasVolumes A := by
  have mul (F F' X) : K.mul (F * F') X = K.mul F (K.mul F' X) := by simp only [Fibre.mul, ← Set.image2_mul, iSup_image2, Submodule.map_iSup, K.map_mul]
  have sub {θ δ D D'} : S.eqns A θ D * S.eqns A δ D' ⊆ S.sec (D + D') := Set.mul_subset_iff.2 fun _ x _ y => S.mul_mem x.1 y.1
  have both (θ δ D D' t) : Tendsto (fun b => S.size (S.eqns A θ D * S.eqns A δ D') (t - D.1 - D'.1, b) / b ^ S.d) atTop (𝓝 (K.len (K.both A θ D δ D' t))) := by
    simpa only [mul, Fibre.both, part] using h.size grows (sub (θ := θ) (δ := δ) (D := D) (D' := D')) (t - D.1 - D'.1)
  refine ⟨fun {D D'} ne le => ?_, fun {D θ δ t} ne pθ pδ l => ?_, fun {D D' θ δ δ' t F B} pθ pδ le l gens row apart long => ?_⟩
  · obtain ⟨s, c, deg, e⟩ := volumes.form ne le
    refine ⟨s.preimage (·, S.d) (Prod.mk_left_injective _).injOn, fun i => c (i, S.d), fun i m => by have := deg _ (Finset.mem_preimage.1 m); dsimp at this; omega,
      fun θ pθ δ pδ t p => ?_⟩
    refine (eq_coeff (d := S.d) (p := ∑ i ∈ s, .monomial i.2 (c i * (θ ^ i.1.1 * δ ^ i.1.2.1 * t ^ i.1.2.2)))
      ((both ..).congr' ((eventually_gt_atTop 0).mono fun b q => ?_))).trans ?_
    · simp [sub_sub, e θ pθ δ pδ t p b q, Polynomial.eval_finsetSum]
    · rw [Polynomial.finsetSum_coeff, ← Finset.sum_preimage (·, S.d) s (Prod.mk_left_injective _).injOn _ fun i _ no =>
        Polynomial.coeff_monomial.trans (ite_eq_right fun e => no ⟨i.1, by rw [← e]⟩)]
      simp only [Polynomial.coeff_monomial_same]
  · refine tendsto_nhds_unique (both ..) ((h.size grows (fun _ => And.left) _).congr' ((eventually_gt_atTop 0).mono fun b q => ?_))
    simp only [Prod.smul_fst, smul_eq_mul, sub_sub, ← add_mul, volumes.self ne pθ pδ (sub_pos.2 l) q]; rfl
  · have sub' := Set.union_subset (Set.mul_subset_iff.2 fun _ x _ y => S.mul_mem (gens x).1 (row y)) (sub (θ := θ) (δ := δ))
    have one := tendsto_shift (h.size (F := {1}) grows (Set.singleton_subset_iff.2 S.one_mem) t) (D + D').2
    rw [show K.mul {1} (K.Γ t) = K.Γ t by ext; simp [Fibre.mul]] at one
    have e := K.len_sub (K.mul_le sub' (t - D.1 - D'.1)) (K.G.eq_zero (K.mul_mono Set.subset_union_right le_rfl))
    nth_rw 1 [Fibre.mul] at e; rw [iSup_union, ← Fibre.mul, ← Fibre.mul, K.G.sup_self, mul, mul] at e
    refine (congrArg (· * _) e).trans_le (le_of_tendsto_of_tendsto (((h.size grows sub' _).sub (both ..)).mul (both ..)) (one.mul ((both ..).sub (both ..)))
      ((eventually_gt_atTop 0).mono fun b q => ?_))
    have := volumes.bogomolov (a := t - D.1 - D'.1) pθ pδ le (by linarith) q gens row apart long
    rw [show D + D' + (t - D.1 - D'.1, b) = (t, (D + D').2 + b) by ext <;> simp [sub_sub]] at this
    simp only [← sub_div, div_mul_div_comm]
    exact div_le_div_of_nonneg_right this (by positivity)

end Agrees
end Fibre
end FormsAsCovers.Blur.Diagonal
