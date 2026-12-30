import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Step

variable {n : Type} [Fintype n] [DecidableEq n] {e x y : Matrix n n ℂ}

theorem up_eq (hx : (1 - e) * x * e = 0) : e * (x * e) = x * e := by
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero, mul_assoc] at hx
  exact hx.symm

theorem up_mul (hx : (1 - e) * x * e = 0) (hy : (1 - e) * y * e = 0) : (1 - e) * (x * y) * e = 0 := by
  calc (1 - e) * (x * y) * e = (1 - e) * x * (e * (y * e)) := by rw [up_eq hy]; simp only [mul_assoc]
    _ = (1 - e) * x * e * (y * e) := by simp only [mul_assoc]
    _ = 0 := by rw [hx, zero_mul]

theorem diag_mul (he : e * e = e) (hx : (1 - e) * x * e = 0) (hy : (1 - e) * y * e = 0) :
    diag e (x * y) = diag e x * diag e y := by
  have h0 : ∀ z : Matrix n n ℂ, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have h1 : ∀ z : Matrix n n ℂ, e * (x * (e * z)) = x * (e * z) := fun z => by
    rw [← mul_assoc x, ← mul_assoc e, up_eq hx]
  have h2 := up_eq hy
  have h3 : e * (x * (y * e)) = x * (y * e) := by
    have := up_eq (up_mul hx hy)
    simpa only [mul_assoc] using this
  simp only [diag, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h0, h1, h2, h3, up_eq hx]
  abel

theorem diag_one (he : e * e = e) : diag e 1 = 1 := by
  simp only [diag, mul_sub, sub_mul, mul_one, one_mul, he]
  abel

theorem up_diag (he : e * e = e) : (1 - e) * diag e x * e = 0 := by
  have h0 : ∀ z : Matrix n n ℂ, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  simp only [diag, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h0, he]
  abel

theorem diag_diag (he : e * e = e) : diag e (diag e x) = diag e x := by
  have h0 : ∀ z : Matrix n n ℂ, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  simp only [diag, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h0, he]
  abel

theorem trace_diag (he : e * e = e) : (diag e x).trace = x.trace := by
  have hf : (1 - e) * (1 - e) = 1 - e := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, he]
    abel
  rw [diag, trace_add, trace_mul_cycle, he, trace_mul_cycle, hf, ← trace_add, ← add_mul, add_sub_cancel, one_mul]

def IsNil (e x : Matrix n n ℂ) : Prop := e * x = x ∧ x * e = 0

theorem isNil_of (he : e * e = e) (h : e * x * (1 - e) = x) : IsNil e x := by
  constructor
  · conv_lhs => rw [← h, ← mul_assoc, ← mul_assoc, he]
    exact h
  · rw [← h, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]

theorem IsNil.mul (hx : IsNil e x) (hy : IsNil e y) : x * y = 0 := by
  rw [← hy.1, ← mul_assoc, hx.2, zero_mul]

theorem IsNil.smul (hx : IsNil e x) (t : ℂ) : IsNil e (t • x) :=
  ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2, smul_zero]⟩

theorem isNil_sub (he : e * e = e) (hx : (1 - e) * x * e = 0) : IsNil e (x - diag e x) := by
  have h0 : ∀ z : Matrix n n ℂ, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  constructor
  · simp only [diag, mul_add, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h0, up_eq hx]
    abel
  · simp only [diag, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, he, up_eq hx]
    abel

def IsNil.unit (hx : IsNil e x) : GL n ℂ where
  val := 1 + x
  inv := 1 - x
  val_inv := by rw [mul_sub, mul_one, add_mul, one_mul, hx.mul hx]; abel
  inv_val := by rw [mul_add, mul_one, sub_mul, one_mul, hx.mul hx]; abel

def par (he : e * e = e) : Subgroup (GL n ℂ) where
  carrier := {g | (1 - e) * g.val * e = 0 ∧ (1 - e) * g⁻¹.val * e = 0}
  mul_mem' := fun {g h} hg hh => ⟨up_mul hg.1 hh.1, by rw [_root_.mul_inv_rev]; exact up_mul hh.2 hg.2⟩
  one_mem' := by
    have : (1 - e) * (1 : Matrix n n ℂ) * e = 0 := by rw [mul_one, sub_mul, one_mul, he, sub_self]
    exact ⟨this, by rw [inv_one]; exact this⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

open Classical in
def pr (he : e * e = e) (g : GL n ℂ) : GL n ℂ :=
  if h : g ∈ par he then
    { val := diag e g.val
      inv := diag e g⁻¹.val
      val_inv := by rw [← diag_mul he h.1 h.2, Units.mul_inv, diag_one he]
      inv_val := by rw [← diag_mul he h.2 h.1, Units.inv_mul, diag_one he] }
  else 1

variable (he : e * e = e) {g h : GL n ℂ}

theorem diagonalBlocksProj_val (hg : g ∈ par he) : (pr he g).val = diag e g.val := by
  rw [pr, dite_eq_left hg]

theorem diagonalBlocksProj_mul (hg : g ∈ par he) (hh : h ∈ par he) : pr he (g * h) = pr he g * pr he h := by
  apply Units.ext
  rw [Units.val_mul, diagonalBlocksProj_val he hg, diagonalBlocksProj_val he hh, diagonalBlocksProj_val he (mul_mem hg hh), Units.val_mul, diag_mul he hg.1 hh.1]

theorem diagonalBlocksProj_one : pr he 1 = 1 := by
  apply Units.ext
  rw [diagonalBlocksProj_val he (one_mem _), Units.val_one, diag_one he]

theorem pr_inv (hg : g ∈ par he) : pr he g⁻¹ = (pr he g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← diagonalBlocksProj_mul he (inv_mem hg) hg, inv_mul_cancel, diagonalBlocksProj_one]

theorem pr_conj (hg : g ∈ par he) (hh : h ∈ par he) : pr he (g * h * g⁻¹) = pr he g * pr he h * (pr he g)⁻¹ := by
  rw [diagonalBlocksProj_mul he (mul_mem hg hh) (inv_mem hg), diagonalBlocksProj_mul he hg hh, pr_inv he hg]

theorem proj_mem₂ (hg : g ∈ par he) : pr he g ∈ par he :=
  ⟨by rw [diagonalBlocksProj_val he hg]; exact up_diag he, by rw [← pr_inv he hg, diagonalBlocksProj_val he (inv_mem hg)]; exact up_diag he⟩

theorem diagonalBlocksProj_idem (hg : g ∈ par he) : pr he (pr he g) = pr he g := by
  apply Units.ext
  rw [diagonalBlocksProj_val he (proj_mem₂ he hg), diagonalBlocksProj_val he hg, diag_diag he]

theorem isNil_of_pr_eq_one (hg : g ∈ par he) (h1 : pr he g = 1) : IsNil e (g.val - 1) := by
  have := isNil_sub he hg.1
  rwa [← diagonalBlocksProj_val he hg, h1, Units.val_one] at this

theorem of_isNil (hg : IsNil e (g.val - 1)) : g ∈ par he ∧ pr he g = 1 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, ∃ hx : IsNil e x, g = hx.unit := ⟨_, hg, Units.ext (add_sub_cancel _ _).symm⟩
  have hm : hx.unit ∈ par he := by
    constructor
    · change (1 - e) * (1 + x) * e = 0
      rw [mul_assoc, add_mul, one_mul, hx.2, add_zero, sub_mul, one_mul, he, sub_self]
    · change (1 - e) * (1 - x) * e = 0
      rw [mul_assoc, sub_mul 1 x, one_mul, hx.2, sub_zero, sub_mul, one_mul, he, sub_self]
  refine ⟨hm, Units.ext ?_⟩
  rw [diagonalBlocksProj_val he hm]
  change diag e (1 + x) = 1
  simp only [diag, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, he, hx.1, hx.2]
  abel

theorem continuous_diag : Continuous (diag e) :=
  ((continuous_const.mul continuous_id).mul continuous_const).add ((continuous_const.mul continuous_id).mul continuous_const)

theorem continuous_diagonalBlocksProj {C : Subgroup (GL n ℂ)} (hC : C ≤ par he) : Continuous fun c : C => pr he c.val := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_diag.comp (Units.continuous_val.comp continuous_subtype_val)).congr fun c => (diagonalBlocksProj_val he (hC c.2)).symm
  · refine ((continuous_diag (e := e)).comp (Units.continuous_val.comp continuous_subtype_val.inv)).congr fun c => ?_
    rw [← pr_inv he (hC c.2), diagonalBlocksProj_val he (inv_mem (hC c.2))]
    rfl

def blockProjectionImage {C : Subgroup (GL n ℂ)} (hC : C ≤ par he) : Subgroup (GL n ℂ) where
  carrier := Set.range fun c : C => pr he c.val
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, diagonalBlocksProj_mul he (hC c.2) (hC d.2)⟩
  one_mem' := ⟨1, diagonalBlocksProj_one he⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c⁻¹, pr_inv he (hC c.2)⟩

theorem isCompact_img {C : Subgroup (GL n ℂ)} (hC : C ≤ par he) (hc : IsCompact (C : Set (GL n ℂ))) :
    IsCompact (blockProjectionImage he hC : Set (GL n ℂ)) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hc
  exact isCompact_range (continuous_diagonalBlocksProj he hC)

theorem mem_conj {K : Subgroup (GL n ℂ)} : h ∈ conj g K ↔ ∃ k ∈ K, g * k * g⁻¹ = h := Subgroup.mem_map

theorem isCompact_conj {K : Subgroup (GL n ℂ)} (hK : IsCompact (K : Set (GL n ℂ))) : IsCompact (conj g K : Set (GL n ℂ)) :=
  hK.image (f := fun k => g * k * g⁻¹) ((continuous_const.mul continuous_id).mul continuous_const)

def upperBlockNilpotents (hZ : St_Zar) (e : Matrix n n ℂ) {H : Subgroup (GL n ℂ)} (hH : IsAlg H) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {x | IsNil e x ∧ ∃ g ∈ H, g.val - 1 = x}
  add_mem' := by
    rintro _ _ ⟨hx, g, hg, rfl⟩ ⟨hy, h, hh, rfl⟩
    refine ⟨⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2, add_zero]⟩, g * h, mul_mem hg hh, ?_⟩
    have := hx.mul hy
    rw [Units.val_mul, ← sub_eq_zero, ← this]
    noncomm_ring
  zero_mem' := ⟨⟨mul_zero _, zero_mul _⟩, 1, one_mem _, sub_self _⟩
  smul_mem' := by
    rintro t _ ⟨hx, g, hg, rfl⟩
    have : (hx.smul t).unit.val - 1 = t • (g.val - 1) := add_sub_cancel_left _ _
    exact ⟨hx.smul t, _, hZ.line H g _ t hH hg (hx.mul hx) this, this⟩

theorem exists_conj (hZ : St_Zar) (hM : St_Compact) {H C : Subgroup (GL n ℂ)} (hH : IsAlg H) (hP : H ≤ par he) (hC : C ≤ H)
    (hc : IsCompact (C : Set (GL n ℂ))) {a : GL n ℂ} (ha : a ∈ par he) (ha1 : pr he a = 1)
    (hs : ∀ c ∈ C, a * pr he c * a⁻¹ ∈ H) : ∃ b ∈ H, ∀ c ∈ C, b * c * b⁻¹ = a * pr he c * a⁻¹ := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hc
  have hCP := hC.trans hP
  obtain ⟨y, hy, hy'⟩ := hM.mean (fun c : C => (a * pr he c.val * a⁻¹ * c.val⁻¹).val - 1)
    ((Units.continuous_val.comp (((continuous_const.mul (continuous_diagonalBlocksProj he hCP)).mul continuous_const).mul
      continuous_subtype_val.inv)).sub continuous_const)
  obtain ⟨-, b, hb, rfl⟩ := hy (upperBlockNilpotents hZ e hH) fun c => by
    have hm := mul_mem (hs c c.2) (inv_mem (hC c.2))
    refine ⟨isNil_of_pr_eq_one he (hP hm) ?_, _, hm, rfl⟩
    rw [diagonalBlocksProj_mul he (hP (hs c c.2)) (inv_mem (hCP c.2)), pr_conj he ha (proj_mem₂ he (hCP c.2)), ha1, diagonalBlocksProj_idem he (hCP c.2),
      pr_inv he (hCP c.2)]
    group
  refine ⟨b, hb, fun c hcC => ?_⟩
  have key : ∀ s u v : GL n ℂ, LinearMap.mulLeftRight ℂ (s.val, v.val) (u.val - 1) + ((s * v).val - 1) = (s * u * v).val - 1 := by
    intro s u v
    rw [LinearMap.mulLeftRight_apply, Units.val_mul, Units.val_mul, Units.val_mul]
    noncomm_ring
  have := hy' ⟨c, hcC⟩ (LinearMap.mulLeftRight ℂ ((a * pr he c * a⁻¹).val, c⁻¹.val)) ((a * pr he c * a⁻¹ * c⁻¹).val - 1) fun x => by
    rw [key]
    congr 2
    rw [Subgroup.coe_mul, diagonalBlocksProj_mul he (hCP hcC) (hCP x.2)]
    group
  rw [key, sub_left_inj, Units.val_inj] at this
  rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
  exact this

def diagonalBlocksMulLeftRight (e : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  LinearMap.mulLeftRight ℂ (e, e) + LinearMap.mulLeftRight ℂ (1 - e, 1 - e)

theorem diagonalBlocksMulLeftRight_apply : diagonalBlocksMulLeftRight e x = diag e x := by
  rw [diagonalBlocksMulLeftRight, LinearMap.add_apply, LinearMap.mulLeftRight_apply, LinearMap.mulLeftRight_apply, diag]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Step

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

open Step

theorem st_step : St_Zar → St_Compact → St_Lift → St_Step := by
  intro hZ hM hL n _ _ H H' K' e hH hU hH' hK
  have he := hU.1
  have hP : H ≤ par he := fun h hh => ⟨hU.2 h hh, hU.2 _ (inv_mem hh)⟩
  have h1 : ∀ h ∈ H, pr he h ∈ H' := fun h hh => (hH' _).2 ⟨h, hh, diagonalBlocksProj_val he (hP hh)⟩
  have h2 : ∀ g ∈ H', ∃ h ∈ H, pr he h = g := fun g hg => by
    obtain ⟨h, hh, h0⟩ := (hH' g).1 hg
    exact ⟨h, hh, Units.ext ((diagonalBlocksProj_val he (hP hh)).trans h0.symm)⟩
  obtain ⟨a, ha0, haK⟩ := hL n H K' e hH hU hK.compact fun c hc => (hH' c).1 (hK.le hc)
  obtain ⟨ha, ha1⟩ := of_isNil he (isNil_of he ha0)
  have h3 : ∀ k ∈ K', pr he (a * k * a⁻¹) = k := fun k hk => by
    obtain ⟨h, hh, rfl⟩ := h2 k (hK.le hk)
    rw [pr_conj he ha (proj_mem₂ he (hP hh)), ha1, diagonalBlocksProj_idem he (hP hh)]
    group
  have h4 : ∀ k ∈ K', a * k * a⁻¹ ∈ conj a K' := fun k hk => mem_conj.2 ⟨k, hk, rfl⟩
  have h5 : ∀ C (hC : C ≤ H), blockProjectionImage he (hC.trans hP) ≤ H' := by
    rintro C hC _ ⟨c, rfl⟩
    exact h1 _ (hC c.2)
  refine ⟨conj a K', ?_, isCompact_conj hK.compact, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [mem_conj] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact haK k hk
  · intro C hC hc
    obtain ⟨g, hg, hgK⟩ := hK.into _ (h5 C hC) (isCompact_img he _ hc)
    obtain ⟨h, hh, rfl⟩ := h2 g hg
    have h6 : ∀ c ∈ C, pr he (h * c * h⁻¹) ∈ K' := fun c hc => by
      rw [pr_conj he (hP hh) (hP (hC hc))]
      exact hgK _ ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨b, hb, hbc⟩ := exists_conj he hZ hM (C := conj h C) hH hP
      (fun c hc => by
        rw [mem_conj] at hc
        obtain ⟨c, hc, rfl⟩ := hc
        exact mul_mem (mul_mem hh (hC hc)) (inv_mem hh))
      (isCompact_conj hc) ha ha1 fun c hc => by
        rw [mem_conj] at hc
        obtain ⟨c, hc, rfl⟩ := hc
        exact haK _ (h6 c hc)
    refine ⟨b * h, mul_mem hb hh, fun c hc => ?_⟩
    have := h4 _ (h6 c hc)
    rw [← hbc _ (mem_conj.2 ⟨c, hc, rfl⟩)] at this
    convert this using 1
    group
  · intro C hC hc hKC
    have h6 := hK.max _ (h5 C hC) (isCompact_img he _ hc) fun k hk => ⟨⟨_, hKC (h4 k hk)⟩, h3 k hk⟩
    have h7 : ∀ c ∈ C, pr he c ∈ K' := fun c hc => h6 ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨b, -, hbc⟩ := exists_conj he hZ hM hH hP hC hc ha ha1 fun c hc => haK _ (h7 c hc)
    intro c hc
    have h8 := hbc _ (hKC (h4 _ (h7 c hc)))
    rw [h3 _ (h7 c hc)] at h8
    have h9 : c = a * pr he c * a⁻¹ := mul_left_cancel (mul_right_cancel ((hbc c hc).trans h8.symm))
    rw [h9]
    exact h4 _ (h7 c hc)
  · intro k hk h hh hk'
    rw [mem_conj] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    obtain ⟨k', hk', h6⟩ := mem_conj.1 hk'
    have h7 : pr he h * k * (pr he h)⁻¹ = k' := by
      rw [← h3 k' hk', h6, pr_conj he (hP hh) (hP (haK k hk)), h3 k hk]
    obtain ⟨u, hu, h8⟩ := hK.fusion k hk _ (h1 h hh) (h7 ▸ hk')
    refine ⟨_, h4 u hu, ?_⟩
    rw [← h6, ← h7, h8]
    group
  · obtain ⟨σ, s1, s2, s3, s4⟩ := hK.levi
    obtain ⟨τ, hτ⟩ : ∃ τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, ∀ h ∈ H, τ h.val = a.val * σ (pr he h).val * a⁻¹.val :=
      ⟨LinearMap.mulLeftRight ℂ (a.val, a⁻¹.val) ∘ₗ σ ∘ₗ diagonalBlocksMulLeftRight e, fun h hh => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, diagonalBlocksMulLeftRight_apply, diagonalBlocksProj_val he (hP hh)]⟩
    refine ⟨τ, fun h hh => ?_, fun h hh h' hh' => ?_, fun k hk => ?_, fun h hh => ?_⟩
    · obtain ⟨l, hl, h6⟩ := s1 _ (h1 h hh)
      exact ⟨_, hZ.mem_conj a K' l hl, by rw [hτ h hh, h6, Units.val_mul, Units.val_mul]⟩
    · rw [← Units.val_mul, hτ _ (mul_mem hh hh'), hτ h hh, hτ h' hh', diagonalBlocksProj_mul he (hP hh) (hP hh'), Units.val_mul,
        s2 _ (h1 h hh) _ (h1 h' hh')]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    · rw [mem_conj] at hk
      obtain ⟨k, hk, rfl⟩ := hk
      rw [hτ _ (haK k hk), h3 k hk, s3 k hk, Units.val_mul, Units.val_mul]
    · rw [hτ h hh, trace_mul_cycle, Units.inv_mul, one_mul, s4 _ (h1 h hh), diagonalBlocksProj_val he (hP hh), Step.trace_diag he]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
