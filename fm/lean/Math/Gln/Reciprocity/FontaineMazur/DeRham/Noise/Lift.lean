import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Projection

noncomputable section

open Function Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.DeRham.Tate
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

section Carries

variable {V Z ι κ : Type} [AddCommGroup V] [Fintype ι] {M : ℕ} [NeZero M]

variable (M) in
def carry (ξ : ι → V) (c : ι → Fin 3) : V := ∑ i, ((1 - (c i : ℤ)) * M) • ξ i

theorem exists_val_add (e : ZMod M) {d : ℤ} (h : |d| ≤ M) :
    ∃ c : Fin 3, ((e + d).val : ℤ) = e.val + d + (1 - (c : ℤ)) * M := by
  obtain ⟨k, hk⟩ : (M : ℤ) ∣ (e + d).val - (e.val + d) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  have a : (e.val : ℤ) < M := mod_cast e.val_lt
  have b : ((e + d).val : ℤ) < M := mod_cast (e + d).val_lt
  have a' : (0 : ℤ) ≤ e.val := by positivity
  have b' : (0 : ℤ) ≤ (e + d).val := by positivity
  obtain ⟨l, r⟩ := abs_le.1 h
  have : k < 2 := by nlinarith
  have : -2 < k := by nlinarith
  refine ⟨⟨(1 - k).toNat, by omega⟩, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  linarith

theorem exists_seed_add_int (ξ : ι → V) (e : ι → ZMod M) {d : ι → ℤ} (h : ∀ i, |d i| ≤ M) :
    ∃ c, seed ξ (e + fun i => (d i : ZMod M)) = seed ξ e + ∑ i, d i • ξ i + carry M ξ c := by
  choose c hc using fun i => exists_val_add (e i) (h i)
  refine ⟨c, ?_⟩
  simp only [seed, carry, ← natCast_zsmul, Pi.add_apply, hc, add_smul, Finset.sum_add_distrib]

theorem exists_seed_add (ξ : ι → V) (e e' : ι → ZMod M) :
    ∃ c, seed ξ (e + e') = seed ξ e + seed ξ e' + carry M ξ c := by
  have := exists_seed_add_int ξ e (d := fun i => (e' i).val) fun i => mod_cast (e' i).val_le
  simp only [natCast_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val] at this
  exact this

def Absorbs [AddCommGroup Z] (f : Z → V) (g : κ → V) (v : V) : Prop := ∃ d, ∀ e, ∃ c, f (e + d) = f e + v + g c

theorem absorbs_seed {ξ : ι → V} {T : ℝ} (le : T ≤ M) {v : V} (h : v ∈ Integral.seeds ξ T) :
    Absorbs (seed (M := M) ξ) (carry M ξ) v := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨_, fun e => exists_seed_add_int ξ e fun i => mod_cast (hd i).trans le⟩

end Carries

variable (P : Points) {V V' Z Z' κ : Type} [AddCommGroup V] [Finite V] [AddCommGroup V'] [Finite V']
  [Finite Z] [Nonempty Z] [Finite Z'] [Nonempty Z'] [Finite κ]

def Controls (y : P.Point Z) : Prop :=
  ∀ {B : Type} [Finite B] [Nonempty B] (e : Equiv.Perm (B × Z)), (∀ p, (e p).2 = p.2) →
    P.relabel e (P.sum 0 y) = P.sum 0 y

theorem controls_whole : Controls P (P.whole Z) := fun e h => by
  rw [← P.info_snd]; exact P.relabel_info_eq e (by simp [h])

variable (f : Z → V) (y y' : P.Point Z)

def raise : P.Point (V × Z) := P.relabel (slide f).symm (P.sum (P.whole V) y)

def cut : P.Point V := P.proj (raise P f y) ∔ P.neg V

theorem isUniform_slide : IsUniform fun p : V × Z => p.1 + f p.2 := isUniform_fst.comp_equiv (slide f)

theorem raise_zero : raise P f 0 = P.info fun p : V × Z => p.1 + f p.2 := by
  rw [raise, ← P.info_fst, P.relabel_info]; rfl

variable {y'} in
theorem raise_coneAdd (h : Controls P y') : raise P f (y ∔ y') = raise P f y ∔ P.sum 0 y' := by
  rw [← h (slide f).symm fun _ => rfl, raise, raise, ← P.relabel_coneAdd, P.sum_coneAdd_sum, coneAdd_zero]

@[simp] theorem dist_raise : dist (raise P f y) (raise P f y') = dist y y' := by simp [raise]

theorem raise_coneAdd_neg :
    raise P f y ∔ P.neg _ = P.relabel (slide f).symm (P.sum 0 (y ∔ P.neg Z)) := by
  rw [← P.relabel_neg (slide f).symm, raise, ← P.relabel_coneAdd, ← P.sum_neg, P.sum_coneAdd_sum,
    P.whole_coneAdd_neg]

theorem norm_coneAdd_neg : ‖y ∔ P.neg Z‖ = dist y (P.whole Z) := by
  rw [← P.dist_coneAdd_neg, P.whole_coneAdd_neg]; rfl

theorem dist_raise_whole_le : dist (raise P f y) (P.whole _) ≤ ‖y‖ + ‖P.whole Z‖ := by
  rw [← norm_coneAdd_neg, raise_coneAdd_neg, P.norm_relabel, P.norm_zero_sum, norm_coneAdd_neg]
  exact dist_triangle_right y (P.whole Z) 0

theorem dist_proj_whole_le (z : P.Point (Z' × Z)) : dist (P.proj z) (P.whole Z') ≤ dist z (P.whole _) := by
  grw [← P.dist_proj_le, ← P.sum_whole, P.proj_sum_eq_left]

theorem norm_cut_le : ‖cut P f y‖ ≤ ‖y‖ + ‖P.whole Z‖ := by
  grw [cut, norm_coneAdd_neg, dist_proj_whole_le, dist_raise_whole_le]

theorem relabel_raise {f' : Z' → V'} (σ : V ≃+ V') (τ : Z ≃ Z') (h : ∀ z, f' (τ z) = σ (f z)) :
    P.relabel (σ.toEquiv.prodCongr τ) (raise P f y) = raise P f' (P.relabel τ y) := by
  rw [raise, raise, ← P.relabel_whole σ.toEquiv, ← P.relabel_prodCongr, P.relabel_relabel, P.relabel_relabel]
  congr 1
  ext p <;> simp [h]

theorem relabel_cut_eq (σ : V ≃ V') (τ : Z ≃ Z') :
    P.relabel σ (cut P f y) = P.proj (P.relabel (σ.prodCongr τ) (raise P f y)) ∔ P.neg V' := by
  rw [cut, P.relabel_coneAdd, P.relabel_neg, P.proj_relabel_prodCongr]

theorem relabel_cut {f' : Z' → V'} (σ : V ≃+ V') (τ : Z ≃ Z') (h : ∀ z, f' (τ z) = σ (f z)) :
    P.relabel σ.toEquiv (cut P f y) = cut P f' (P.relabel τ y) := by
  rw [relabel_cut_eq P f y _ τ, relabel_raise P f y σ τ h, cut]

theorem dist_cut_le_dist_raise (f' : Z → V) : dist (cut P f y) (cut P f' y') ≤ dist (raise P f y) (raise P f' y') := by
  grw [cut, cut, P.dist_coneAdd_neg, P.dist_proj_le]

theorem dist_cut_le : dist (cut P f y) (cut P f y') ≤ dist y y' := by
  grw [dist_cut_le_dist_raise, dist_raise]

theorem sum_cut [P.Descends] (f' : Z' → V') (y' : P.Point Z') :
    P.sum (cut P f y) (cut P f' y') = cut P (Prod.map f f') (P.sum y y') := by
  rw [cut, cut, cut, ← P.sum_coneAdd_sum, P.sum_neg, ← Points.Descends.proj_sum, raise, raise, raise,
    ← P.relabel_prodCongr, ← P.sum_whole, ← P.relabel_prodProdProdComm (P.whole V) y, P.relabel_relabel,
    P.relabel_relabel]
  rfl

theorem logRange_le_card (c : Z → κ) : logRange c ≤ log (Nat.card κ) := by
  simpa using logRange_le_log_ncard (Z := c) Set.finite_univ fun _ => trivial

omit [Finite V] in
theorem dist_info_carry {U U' : Z → V} (hU : IsUniform U) (hU' : IsUniform U') (g : κ → V)
    (h : ∀ z, ∃ c, U z = U' z + g c) : dist (P.info U) (P.info U') ≤ 2 * √(log (Nat.card κ)) := by
  choose c hc using h
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [P.dist_info_sq_le hU hU' c fun x y e => by simp [hc, e], logRange_le_card, mul_pow, sq_sqrt (by positivity)]
  norm_num

variable {y} in
theorem dist_raise_carry (hy : Controls P y) {f' : Z → V} (g : κ → V) (h : ∀ z, ∃ c, f z = f' z + g c) :
    dist (raise P f y) (raise P f' y) ≤ 2 * √(log (Nat.card κ)) := by
  grw [← zero_coneAdd y, raise_coneAdd P f 0 hy, raise_coneAdd P f' 0 hy, dist_coneAdd_coneAdd_le, dist_self,
    add_zero, raise_zero, raise_zero]
  exact dist_info_carry P (isUniform_slide f) (isUniform_slide f') g fun p =>
    (h p.2).imp fun c e => by rw [e, add_assoc]

theorem dist_relabel_raise_smul (σ : Equiv.Perm V) (τ : Equiv.Perm Z) {k : ℝ≥0} (hk : 1 ≤ k)
    (h : ∀ a : ℝ≥0, Controls P (a • y)) (h' : ∀ a : ℝ≥0, Controls P (a • P.relabel τ y)) :
    dist (P.relabel (σ.prodCongr τ) (raise P f (k • y))) (raise P f (k • P.relabel τ y)) ≤
      dist (P.relabel (σ.prodCongr τ) (raise P f y)) (raise P f (P.relabel τ y)) := by
  obtain ⟨a, rfl⟩ := exists_add_of_le hk
  have (x : P.Point Z) : (1 + a) • x = x ∔ a • x := by rw [← smul_coneAdd_smul, one_smul]
  grw [this, this, raise_coneAdd P f _ (h a), raise_coneAdd P f _ (h' a), P.relabel_coneAdd,
    P.relabel_prodCongr, P.relabel_zero, P.relabel_smul, dist_coneAdd_coneAdd_le, dist_self, add_zero]

theorem move_le_move_add (e : Equiv.Perm Z) : P.move e y ≤ P.move e y' + 2 * dist y y' := by
  have := dist_triangle4 (P.relabel e y) (P.relabel e y') y' y
  rw [P.dist_relabel, dist_comm y'] at this
  unfold Points.move; linarith

variable [AddCommGroup Z] (g : κ → V)

theorem move_cut_le [P.Descends] (hy : Controls P (P.sum y y)) (h : ∀ e e', ∃ c, f (e + e') = f e + f e' + g c) :
    P.move (shear id) (P.sum (cut P f y) (cut P f y)) ≤
      P.move (slide id) (P.sum y y) + 2 * √(log (Nat.card κ)) := by
  let σ : V × V ≃+ V × V := ⟨shear id, fun a b => by ext <;> simp [add_add_add_comm]⟩
  let f' (e : Z × Z) := (f (e.1 - e.2) + f e.2, f e.2)
  have : P.relabel (shear id) _ = _ := relabel_cut P (Prod.map f f) (P.sum y y) (f' := f') σ (slide id)
    fun e => by simp [f', σ]
  grw [sum_cut, Points.move, this, dist_triangle_right _ _ (cut P f' (P.sum y y)), dist_cut_le,
    dist_cut_le_dist_raise, dist_raise_carry P _ hy (fun c => (g c, 0)), Points.move]
  exact fun e => (h (e.1 - e.2) e.2).imp fun c hc => by ext <;> simp [f', ← hc]

theorem contains_cut [P.Descends] {S : Set V} (h : ∀ v ∈ S, Absorbs f g v) {η : ℝ}
    (le : 2 * ‖y‖ + 2 * √(log (Nat.card κ)) ≤ η) : Integral.Contains P (cut P f y) S η := by
  intro B α β _ _ W hW φ c mem
  suffices P.move (Integral.shearBy φ) (P.sum (cut P f 0) (P.noise W)) ≤
      2 * √(log (Nat.card κ)) + 2 * √(logRange c) by
    grw [move_le_move_add P _ (P.sum (cut P f 0) (P.noise W)), this, P.dist_sum_left, dist_cut_le,
      ← norm_def y]
    linarith [sqrt_nonneg (logRange c)]
  obtain ⟨r, hr⟩ : ∃ r : α × β → B, ∀ s, W (r (W s, c s)) = W s ∧ c (r (W s, c s)) = c s :=
    ⟨invFun fun s => (W s, c s), fun s => Prod.mk.inj (invFun_eq (f := fun s => (W s, c s)) ⟨s, rfl⟩)⟩
  choose d k hk using fun s => h _ (mem s _ (hr s).1.symm (hr s).2.symm)
  have eq : P.info W = P.proj (P.info fun x : B × Unit => W x.1) := by rw [P.info_comp_fst, P.proj_sum_eq_left]
  let τ (x : V × B) : Equiv.Perm (Z × Unit) := (Equiv.addRight (d x.2)).prodCongr (.refl _)
  rw [cut, Points.noise, ← P.sum_coneAdd_sum, P.sum_neg, Points.move, P.relabel_coneAdd, P.relabel_neg,
    P.dist_coneAdd_neg, raise_zero, eq, P.sum_proj_info (isUniform_slide f) hW.comp_fst, P.relabel_proj_info,
    ← P.proj_info_comp_perm τ]
  have u₀ := ((isUniform_slide f).prodMap (hW.comp_fst (Ω' := Unit))).comp_equiv (Equiv.prodProdProdComm V B Z Unit)
  have u₁ := u₀.comp_equiv (Equiv.prodShear (Integral.shearBy φ).symm τ)
  have key := P.dist_info_sq_le u₁ u₀ (fun x => (k x.1.2 x.2.1, c x.1.2)) <| by
    rintro ⟨⟨v, s⟩, e, _⟩ ⟨⟨v', s'⟩, e', _⟩ same
    obtain ⟨e₁, e₂⟩ : k s e = k s' e' ∧ c s = c s' := Prod.mk.inj same
    change (v - φ s + f (e + d s), W s) = (v' - φ s' + f (e' + d s'), W s') ↔ (v + f e, W s) = (v' + f e', W s')
    rw [Prod.mk_inj, Prod.mk_inj]
    refine and_congr_left fun e₃ => Points.eq_iff_eq_of_sub_eq ?_
    rw [hk, hk, e₁, e₂, e₃]; abel
  have : Nonempty κ := ⟨k (Classical.arbitrary B) 0⟩
  have range : logRange (fun x : (V × B) × Z × Unit => (k x.1.2 x.2.1, c x.1.2)) ≤ log (Nat.card κ) + logRange c := by
    grw [logRange_le_log_ncard (s := Set.univ ×ˢ Set.range c) (Set.toFinite _) fun x => ⟨trivial, _, rfl⟩,
      Set.ncard_prod, Set.ncard_univ, ← Nat.card_coe_set_eq, Nat.cast_mul,
      log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne'), logRange]
  refine (P.dist_proj_le _ _).trans (abs_le_of_sq_le_sq' (key.trans ?_) (by positivity)).2
  nlinarith [sq_sqrt (logRange_nonneg c), sq_sqrt (log_natCast_nonneg (Nat.card κ)),
    mul_nonneg (sqrt_nonneg (logRange c)) (sqrt_nonneg (log (Nat.card κ)))]

@[simps] def control (d : V → Z) : (V × Z) × V ≃ (V × V) × Z where
  toFun p := ((p.1.1, p.2), p.1.2 - d p.2)
  invFun p := ((p.1.1, p.2 + d p.1.2), p.1.2)
  left_inv p := by simp
  right_inv p := by simp

theorem exists_graph (h : ∀ v, Absorbs f g v) : ∃ d : V → Z,
    dist (P.proj (P.relabel (control d) (P.sum (raise P f y) 0) ∔ P.sum 0 (P.whole Z))) (raise P (fun v : V => -v) 0) ≤
      ‖y‖ + 2 * √(log (Nat.card κ)) := by
  choose d hd using fun v => h (-v)
  refine ⟨d, ?_⟩
  let e : Equiv.Perm ((V × V) × Z) := slide fun z => (f z, 0)
  have u := isUniform_slide fun v : V => -v
  have eq : P.relabel e.symm (P.sum (raise P (fun v : V => -v) 0) 0) ∔ P.sum 0 (P.whole Z) =
      P.sum (raise P (fun v : V => -v) 0) (P.whole Z) := by
    rw [← controls_whole P e.symm fun _ => rfl, ← P.relabel_coneAdd, P.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd,
      raise_zero, ← P.info_id, ← P.info_prodMap u isUniform_id]
    refine P.relabel_info_eq _ fun a b => ?_
    simp only [e, slide_symm_apply, Prod.mk_inj, Prod.fst_sub, Prod.snd_sub]
    exact and_congr_left fun same => Points.eq_iff_eq_of_sub_eq (by rw [same]; abel)
  rw [← P.proj_sum_eq_left (raise P (fun v : V => -v) 0) (P.whole Z), ← eq]
  grw [P.dist_proj_le, dist_coneAdd_coneAdd_le, dist_self, add_zero,
    dist_triangle _ (P.relabel (control d) (P.sum (raise P f 0) 0))]
  refine add_le_add (by simp [norm_def]) ?_
  rw [raise_zero, raise_zero, ← P.info_comp_fst, ← P.info_comp_fst, P.relabel_info, P.relabel_info]
  refine dist_info_carry P ((isUniform_slide f).comp_fst.comp_equiv (control d).symm) (u.comp_fst.comp_equiv e) g
    fun p => (hd p.1.2 p.2).imp fun c hc => ?_
  simp [hc, e]; abel

theorem dist_carried_le (l : P.Point (V × V)) {y : P.Point V} (hy : Controls P y) :
    dist (P.proj (l ∔ P.sum 0 y ∔ P.sum 0 (P.neg V))) y ≤
      dist l (raise P (fun v : V => -v) 0) + P.move (shear id) (P.sum y (P.whole V)) := by
  let s : Equiv.Perm (V × V) := ⟨fun p => (p.1, p.1 - p.2), fun p => (p.1, p.1 - p.2), fun _ => by simp, fun _ => by simp⟩
  have h₁ : P.relabel s (P.sum 0 (P.neg V)) = P.sum 0 (P.neg V) := by
    rw [← P.noise_infoSubWhole_fst]; exact P.noise_relabel_infoSubWhole_eq s fun _ _ => .rfl
  have h₂ : P.relabel s (P.sum y 0) = P.sum y 0 := by
    rw [← P.relabel_prodComm]
    conv_rhs => rw [← hy (((Equiv.prodComm V V).trans s).trans (.prodComm V V)) fun _ => rfl]
    rw [P.relabel_relabel, P.relabel_relabel]; rfl
  have h₃ : P.proj (P.relabel s (P.sum y (P.whole V)) ∔ P.sum 0 (P.neg V)) = y := by
    rw [← h₁, ← P.relabel_coneAdd, P.sum_coneAdd_sum, coneAdd_zero, P.whole_coneAdd_neg, h₂, P.proj_sum_eq_left]
  have h₄ : raise P (fun v : V => -v) 0 ∔ P.sum 0 y = P.relabel s (P.relabel (shear id) (P.sum y (P.whole V))) := by
    rw [← raise_coneAdd P _ 0 hy, zero_coneAdd, raise, ← P.relabel_prodComm y, P.relabel_relabel, P.relabel_relabel]
    congr 1
    refine Equiv.ext fun p => ?_
    change (p.2 - -p.1, p.1) = (p.1 + p.2, p.1 + p.2 - p.2)
    simp [add_comm]
  conv_lhs => arg 2; rw [← h₃]
  grw [P.dist_proj_le, dist_coneAdd_coneAdd_le, dist_self, add_zero,
    dist_triangle _ (raise P (fun v : V => -v) 0 ∔ P.sum 0 y), dist_coneAdd_coneAdd_le, dist_self, add_zero, h₄,
    P.dist_relabel, Points.move]

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
