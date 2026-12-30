import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix Topology

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.SquareZeroLifting

variable {n : Type} [Fintype n] [DecidableEq n]

structure IsStableSquareZero (C : Subgroup (GL n ℂ)) (J : Submodule ℂ (Matrix n n ℂ)) : Prop where
  sq : ∀ x ∈ J, ∀ y ∈ J, x * y = 0
  left : ∀ c ∈ C, ∀ x ∈ J, c.val * x ∈ J
  right : ∀ c ∈ C, ∀ x ∈ J, x * c.val ∈ J

def oneAddSquareZero (x : Matrix n n ℂ) (hx : x * x = 0) : GL n ℂ :=
  ⟨1 + x, 1 - x, by rw [add_mul, mul_sub, mul_sub, hx]; simp, by rw [sub_mul, mul_add, mul_add, hx]; simp⟩

def IsLine (H : Subgroup (GL n ℂ)) : Prop :=
  ∀ (g g' : GL n ℂ) (t : ℂ), g ∈ H → (g.val - 1) * (g.val - 1) = 0 → g'.val - 1 = t • (g.val - 1) → g' ∈ H

variable {H C : Subgroup (GL n ℂ)} {J : Submodule ℂ (Matrix n n ℂ)}

theorem IsStableSquareZero.inv (hJ : IsStableSquareZero C J) {h c : GL n ℂ} (hc : c ∈ C) (hx : h.val - c.val ∈ J) : h⁻¹.val - c⁻¹.val ∈ J := by
  have h1 : c⁻¹.val * (h.val - c.val) * c⁻¹.val ∈ J := hJ.right _ (C.inv_mem hc) _ (hJ.left _ (C.inv_mem hc) _ hx)
  have h2 := hJ.sq _ hx _ h1
  have h3 : h.val * (c⁻¹.val - c⁻¹.val * (h.val - c.val) * c⁻¹.val) = 1 := by
    have e1 : c.val * c⁻¹.val = 1 := c.mul_inv
    have e2 : c.val * (c⁻¹.val * (h.val - c.val) * c⁻¹.val) = h.val * c⁻¹.val - 1 := by
      rw [mul_assoc, ← mul_assoc c.val, e1, one_mul, sub_mul, e1]
    rw [sub_mul, e2, sub_eq_zero] at h2
    rw [mul_sub, h2]; abel
  have h4 : h⁻¹.val = c⁻¹.val - c⁻¹.val * (h.val - c.val) * c⁻¹.val := Units.inv_eq_of_mul_eq_one_right h3
  rw [h4, sub_sub_cancel_left]
  exact J.neg_mem h1

theorem IsStableSquareZero.mul (hJ : IsStableSquareZero C J) {h c h' c' : GL n ℂ} (hc : c ∈ C) (hc' : c' ∈ C) (hx : h.val - c.val ∈ J)
    (hx' : h'.val - c'.val ∈ J) : (h * h').val - (c * c').val ∈ J := by
  have : (h * h').val - (c * c').val = (h.val - c.val) * (h'.val - c'.val) + (c.val * (h'.val - c'.val) + (h.val - c.val) * c'.val) := by
    simp only [Units.val_mul]; noncomm_ring
  rw [this, hJ.sq _ hx _ hx', zero_add]
  exact J.add_mem (hJ.left _ hc _ hx') (hJ.right _ hc' _ hx)

theorem IsStableSquareZero.mul_inv (hJ : IsStableSquareZero C J) {h c : GL n ℂ} (hc : c ∈ C) (hx : h.val - c.val ∈ J) {z : Matrix n n ℂ} (hz : z ∈ J) :
    z * h⁻¹.val = z * c⁻¹.val := by
  rw [← sub_eq_zero, ← mul_sub]; exact hJ.sq _ hz _ (hJ.inv hc hx)

def squareZeroPartOfGroup (hJ : IsStableSquareZero C J) (hl : IsLine H) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {x | x ∈ J ∧ ∃ g ∈ H, g.val = 1 + x}
  zero_mem' := ⟨J.zero_mem, 1, H.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, g, hg, e⟩ ⟨hy, g', hg', e'⟩
    refine ⟨J.add_mem hx hy, g * g', H.mul_mem hg hg', ?_⟩
    rw [Units.val_mul, e, e', add_mul, mul_add, mul_add, hJ.sq _ hx _ hy]; simp only [mul_one, one_mul]; abel
  smul_mem' := by
    rintro t x ⟨hx, g, hg, e⟩
    have ht := J.smul_mem t hx
    refine ⟨ht, oneAddSquareZero _ (hJ.sq _ ht _ ht), hl g _ t hg ?_ ?_, rfl⟩
    · rw [e, add_sub_cancel_left]; exact hJ.sq _ hx _ hx
    · rw [e, add_sub_cancel_left]; exact add_sub_cancel_left _ _

theorem sub_mem_rad (hJ : IsStableSquareZero C J) (hl : IsLine H) {h h' c : GL n ℂ} (hc : c ∈ C) (hh : h ∈ H) (hh' : h' ∈ H)
    (hx : h.val - c.val ∈ J) (hx' : h'.val - c.val ∈ J) : (h.val * c⁻¹.val - 1) - (h'.val * c⁻¹.val - 1) ∈ squareZeroPartOfGroup hJ hl := by
  have hz : h.val - h'.val ∈ J := by simpa using J.sub_mem hx hx'
  rw [sub_sub_sub_cancel_right, ← sub_mul]
  refine ⟨hJ.right _ (C.inv_mem hc) _ hz, h * h'⁻¹, H.mul_mem hh (H.inv_mem hh'), ?_⟩
  rw [← hJ.mul_inv hc hx' hz, sub_mul, h'.mul_inv, Units.val_mul]; abel

theorem move_mem_rad (hJ : IsStableSquareZero C J) (hl : IsLine H) {h c : GL n ℂ} (hc : c ∈ C) (hh : h ∈ H)
    (hx : h.val - c.val ∈ J) {z : Matrix n n ℂ} (hz : z ∈ squareZeroPartOfGroup hJ hl) : h.val * (z * c⁻¹.val) ∈ squareZeroPartOfGroup hJ hl := by
  obtain ⟨hz, g, hg, e⟩ := hz
  have h1 := hJ.right _ (C.inv_mem hc) _ hz
  refine ⟨?_, h * (g * h⁻¹), H.mul_mem hh (H.mul_mem hg (H.inv_mem hh)), ?_⟩
  · have h2 := hJ.sq _ hx _ h1
    rw [sub_mul, sub_eq_zero] at h2
    rw [h2]; exact hJ.left _ hc _ h1
  · rw [Units.val_mul, Units.val_mul, e, add_mul, one_mul, mul_add, h.mul_inv, hJ.mul_inv hc hx hz]

def pairs (hJ : IsStableSquareZero C J) (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ × C) where
  carrier := {p | p.1 ∈ H ∧ p.1.val - p.2.val.val ∈ J}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := fun {p q} hp hq => ⟨H.mul_mem hp.1 hq.1, hJ.mul p.2.2 q.2.2 hp.2 hq.2⟩
  inv_mem' := fun {p} hp => ⟨H.inv_mem hp.1, hJ.inv p.2.2 hp.2⟩

theorem sigmaCompact_GL : SigmaCompactSpace (GL n ℂ) := by
  haveI : SigmaCompactSpace (Matrix n n ℂ) := inferInstanceAs (SigmaCompactSpace (n → n → ℂ))
  haveI : SigmaCompactSpace (Matrix n n ℂ)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix n n ℂ)).symm.isClosedEmbedding.sigmaCompactSpace
  exact (Units.isClosedEmbedding_embedProduct (α := Matrix n n ℂ)).sigmaCompactSpace

theorem isQuotientMap_snd (hJ : IsStableSquareZero C J) (hH : IsClosed (H : Set (GL n ℂ))) [CompactSpace C]
    (hs : ∀ c ∈ C, ∃ h ∈ H, h.val - c.val ∈ J) : IsQuotientMap fun p : pairs hJ H => p.val.2 := by
  haveI := sigmaCompact_GL (n := n)
  have hcl : IsClosed (pairs hJ H : Set (GL n ℂ × C)) :=
    (hH.preimage continuous_fst).inter (J.closed_of_finiteDimensional.preimage
      ((Units.continuous_val.comp continuous_fst).sub (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd))))
  haveI : SigmaCompactSpace (pairs hJ H) := hcl.sigmaCompactSpace
  have hc : Continuous fun p : pairs hJ H => p.val.2 := continuous_snd.comp continuous_subtype_val
  have hsurj : Function.Surjective fun p : pairs hJ H => p.val.2 := fun c => by
    obtain ⟨h, hh, hx⟩ := hs c c.2
    exact ⟨⟨(h, c), hh, hx⟩, rfl⟩
  exact (MonoidHom.isOpenMap_of_sigmaCompact ((MonoidHom.snd _ _).comp (pairs hJ H).subtype) hsurj hc).isQuotientMap hc hsurj

def HasMean (C : Type) [Group C] [TopologicalSpace C] : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] (f : C → E), Continuous f →
    ∃ y : E, (∀ W : Submodule ℂ E, (∀ c, f c ∈ W) → y ∈ W) ∧
      ∀ (c : C) (L : E →ₗ[ℂ] E) (v : E), (∀ x, f (c * x) = L (f x) + v) → y = L y + v

theorem lift (hJ : IsStableSquareZero C J) (hl : IsLine H) (hH : IsClosed (H : Set (GL n ℂ))) [CompactSpace C]
    (hs : ∀ c ∈ C, ∃ h ∈ H, h.val - c.val ∈ J) (hm : HasMean C) :
    ∃ a : GL n ℂ, a.val - 1 ∈ J ∧ ∀ c ∈ C, a * c * a⁻¹ ∈ H := by
  have hq := isQuotientMap_snd hJ hH hs
  choose s hsH hsJ using fun c : C => hs c c.2
  set N := squareZeroPartOfGroup hJ hl with hN
  haveI : IsClosed (N : Set (Matrix n n ℂ)) := N.closed_of_finiteDimensional
  let ξ : C → Matrix n n ℂ ⧸ N := fun c => N.mkQ ((s c).val * c.val⁻¹.val - 1)
  have hξ : ∀ (c : C) (h : GL n ℂ), h ∈ H → h.val - c.val.val ∈ J → ξ c = N.mkQ (h.val * c.val⁻¹.val - 1) :=
    fun c h hh hx => (Submodule.Quotient.eq N).2 (sub_mem_rad hJ hl c.2 (hsH c) hh (hsJ c) hx)
  have hcont : Continuous ξ := by
    rw [hq.continuous_iff]
    have : (ξ ∘ fun p : pairs hJ H => p.val.2) = fun p => N.mkQ (p.val.1.val * p.val.2.val⁻¹.val - 1) :=
      funext fun p => hξ _ _ p.2.1 p.2.2
    rw [this]
    refine N.isOpenQuotientMap_mkQ.continuous.comp (Continuous.sub (Continuous.mul ?_ ?_) continuous_const)
    · exact Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
    · exact Units.continuous_coe_inv.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨y₀, hW, hy⟩ := hm ξ hcont
  obtain ⟨y, hyJ, rfl⟩ := hW (J.map N.mkQ) fun c => ⟨_, by
    have := hJ.right _ (C.inv_mem c.2) _ (hsJ c)
    rwa [sub_mul, c.val.mul_inv] at this, rfl⟩
  have hyy := hJ.sq _ hyJ _ hyJ
  refine ⟨oneAddSquareZero y hyy, by rw [show (oneAddSquareZero y hyy).val = 1 + y from rfl, add_sub_cancel_left]; exact hyJ, ?_⟩
  suffices h : ∀ c : C, oneAddSquareZero y hyy * c.val⁻¹ * (oneAddSquareZero y hyy)⁻¹ ∈ H from fun c hc => by simpa using h ⟨c⁻¹, C.inv_mem hc⟩
  intro c
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulLeft ℂ (s c).val ∘ₗ LinearMap.mulRight ℂ c.val⁻¹.val
  have hL : N ≤ N.comap L := fun z hz => move_mem_rad hJ hl c.2 (hsH c) (hsJ c) hz
  have key := hy c (N.mapQ N L hL) (ξ c) fun x => by
    rw [hξ (c * x) (s c * s x) (H.mul_mem (hsH c) (hsH x)) (hJ.mul c.2 x.2 (hsJ c) (hsJ x))]
    change _ = N.mkQ ((s c).val * (((s x).val * x.val⁻¹.val - 1) * c.val⁻¹.val)) + N.mkQ _
    rw [← map_add]
    congr 1
    rw [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    noncomm_ring
  have key' : N.mkQ ((s c).val * (y * c.val⁻¹.val) + ((s c).val * c.val⁻¹.val - 1)) = N.mkQ y := by
    rw [map_add]; exact key.symm
  obtain ⟨hz, g, hg, e⟩ := (Submodule.Quotient.eq N).1 key'
  have h0 := hJ.sq _ hz _ hyJ
  have : s c * (oneAddSquareZero y hyy * c.val⁻¹) = g * oneAddSquareZero y hyy := by
    ext1
    rw [Units.val_mul, Units.val_mul, Units.val_mul, e, show (oneAddSquareZero y hyy).val = 1 + y from rfl, add_mul 1 _ (1 + y),
      mul_add _ 1 y, mul_add _ 1 y, h0]
    noncomm_ring
  have h2 : oneAddSquareZero y hyy * c.val⁻¹ * (oneAddSquareZero y hyy)⁻¹ = (s c)⁻¹ * g := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, this, mul_inv_cancel_right]
  rw [h2]
  exact H.mul_mem (H.inv_mem (hsH c)) hg

def corner (e : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {x | e * x * (1 - e) = x}
  zero_mem' := by simp
  add_mem' := fun {x y} (hx : e * x * (1 - e) = x) (hy : e * y * (1 - e) = y) =>
    show e * (x + y) * (1 - e) = x + y by rw [mul_add, add_mul, hx, hy]
  smul_mem' := fun t x (hx : e * x * (1 - e) = x) =>
    show e * (t • x) * (1 - e) = t • x by rw [mul_smul_comm, smul_mul_assoc, hx]

theorem isSq_corner {e : Matrix n n ℂ} (he : e * e = e) (hc : ∀ c ∈ C, e * c.val = c.val * e) : IsStableSquareZero C (corner e) where
  sq x (hx : e * x * (1 - e) = x) y (hy : e * y * (1 - e) = y) := by
    have : e * x * (1 - e) * (e * y * (1 - e)) = e * x * (e - e * e) * y * (1 - e) := by noncomm_ring
    rw [← hx, ← hy, this, he]; simp
  left c h x (hx : e * x * (1 - e) = x) := show e * (c.val * x) * (1 - e) = c.val * x by
    rw [← mul_assoc, hc c h, mul_assoc c.val, mul_assoc c.val, hx]
  right c h x (hx : e * x * (1 - e) = x) := show e * (x * c.val) * (1 - e) = x * c.val by
    have : c.val * (1 - e) = (1 - e) * c.val := by rw [mul_sub, sub_mul, hc c h, mul_one, one_mul]
    rw [← mul_assoc, mul_assoc _ c.val, this, ← mul_assoc, hx]

theorem comm_diag {e : Matrix n n ℂ} (he : e * e = e) (h : Matrix n n ℂ) :
    e * (e * h * e + (1 - e) * h * (1 - e)) = (e * h * e + (1 - e) * h * (1 - e)) * e := by
  have h1 : e * (e * h * e + (1 - e) * h * (1 - e)) = e * e * h * e + (e - e * e) * h * (1 - e) := by noncomm_ring
  have h2 : (e * h * e + (1 - e) * h * (1 - e)) * e = e * h * (e * e) + (1 - e) * h * (e - e * e) := by noncomm_ring
  rw [h1, h2, he]; simp

theorem sub_diag {e h : Matrix n n ℂ} (he : e * e = e) (hh : (1 - e) * h * e = 0) :
    h - (e * h * e + (1 - e) * h * (1 - e)) ∈ corner e := by
  have h1 : h - (e * h * e + (1 - e) * h * (1 - e)) = e * h * (1 - e) + (1 - e) * h * e := by noncomm_ring
  have h2 : e * (e * h * (1 - e)) * (1 - e) = e * e * h * (1 - e - (e - e * e)) := by noncomm_ring
  rw [h1, hh, add_zero]
  show e * (e * h * (1 - e)) * (1 - e) = _
  rw [h2, he, sub_self, sub_zero]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.SquareZeroLifting
