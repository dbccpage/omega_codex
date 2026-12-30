import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid

noncomputable section
namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {m : P → ℝ} {θ η ξ μ H e τ ρ : ℝ} {R : K.Sub Unit} {N C F : Space K P}
  {X Y J Z : K.Mod Unit}

structure IsRel (N : Space K P) (v : Weight P) (R : K.Sub Unit) (ξ μ : ℝ) : Prop where
  valid : N.Valid
  on_sites : On N.sites R
  exc_le : exc N.source R ≤ (1 + ξ) * μ * N.rank
  share_le : v.share N.kernel R ≤ ξ * N.rank

abbrev zero (N : Space K P) (θ : ℝ) (R : K.Sub Unit) : K.Mod Unit := N.lat ⊓ sub R ⊔ twist θ N.lat

def Sparse (N : Space K P) (v : Weight P) (m : P → ℝ) (μ e : ℝ) : Prop :=
  ∃ Z ≤ N.lat, N.lat ≲ Z ∧ Lies N.sites Z ∧ N.share v m Z ≤ e ∧ ∀ X ≤ N.lat, len X Z ≤ μ * N.rank * (N.share v m X + e - N.share v m Z)

theorem zero_le (N : Space K P) (θ R) (p : 0 ≤ θ := by positivity) : N.zero θ R ≤ N.lat := sup_le inf_le_left (twist_le _ p)

namespace IsRel
variable (r : N.IsRel v R ξ μ)
include r

theorem lies (θ) : Lies N.sites (N.zero θ R) := by sites [r.valid.lies, r.on_sites]

theorem share_zero (h : ∀ z, m z ≤ H) (p : 0 ≤ H := by positivity) (b : Bdd m := by fun_prop) : N.share v m (N.zero H R) ≤ H * ξ :=
  (r.valid.share_rel_le v R h).trans (by gcongr; exact (div_le_iff₀ r.valid.rank_pos).2 r.share_le)

theorem len_zero (θ) (p : 0 ≤ θ := by positivity) : len N.lat (N.zero θ R) ≤ θ * ((1 + ξ) * μ * N.rank) :=
  (len_le_mul_excess p le_sup_right le_sup_left).trans (by rw [span_lat]; gcongr; exact r.exc_le)

end IsRel

variable [v.IsMean]

theorem le_len_mul (n : N.Valid) (c : C.Valid) (d : Disjoint N.sites C.sites) (b : C.toSample₂.BalancedAt v H η μ) (k : ∀ z, m z ∈ Icc 0 H) (i : Y ≤ N.lat)
    (w : N.lat ≲ Y) (y : Lies N.sites Y) (l : Z ≤ (N * C).lat) (w' : (N * C).lat ≲ Z) (p : 0 < H := by positivity) (q : 0 ≤ μ := by positivity) :
    μ * (N.rank * C.rank) * (N.share v m Y - (N * C).share v m Z - H * η) ≤ len (Y * C.lat) Z := by
  have := c.hasLim; have := Bdd.of_mem k
  have le := mul_le_lat n c d i le_rfl y c.lies
  have s : span Y = N.source := by simpa using le_antisymm (span.mono i) w.span_le
  have b := (Samp.balancedAt_samp_iff_balanced.1 b).smul (N := Y) (y := N.rank) c.kernel_on (fun z => On.compl (n.kernel_on z) d.symm) (by simp [s, n.rank_eq])
    (by within) (by within) c.lies (p := n.rank_pos.le)
  simp only [← mul_eq_smul, Lin.Sub.pow_unit, sup_comm (C.kernel _)] at b
  have b := mul_le_mul_of_nonneg_left ((Weight.balanced_iff p (by within)).1 b) p.le
  rw [v.mul_deficitAt H, span_mul, s, span_lat] at b
  erw [(n.mul c d).mean_share] at b
  have b := (v.lengthDeficit_mono (C := (N * C).vanish m) le_rfl fun z => vanish_mono le (fun _ => le_rfl) fun z => (k z).2).trans b
  have h₁ := v.mul_lenShare_quot_le μ (Y * C.lat) Z ((N * C).vanish m)
  have h₂ := (v.lenShare_le_lenShare ((N * C).vanish m) (le_sup_left (a := Y * C.lat) (b := Z))).trans_eq (v.lenShare_sup ..)
  rw [(n.mul c d).lenShare_eq, (n.mul c d).lenShare_eq, share_mul_right n c d v m (by sites)] at h₂
  have := mul_le_mul_of_nonneg_left h₂ q
  simp only [mul_rank] at b this; linarith

theorem IsRel.sparse (r : N.IsRel v R ξ μ) (b : N.toSample₂.BalancedAt v θ ξ μ) (p : 0 < θ := by positivity) (q : 0 ≤ μ := by positivity)
    (x : 0 ≤ ξ := by positivity) : N.Sparse v (fun _ => θ) μ (4 * (θ * ξ)) := by
  have s := r.share_zero (m := fun _ => θ) fun _ => le_rfl
  refine ⟨_, N.zero_le θ R, by within, r.lies θ, by linarith [mul_nonneg p.le x], fun X i => ?_⟩
  have := r.valid.len_le (m := fun _ => θ) b (fun _ => ⟨p.le, le_rfl⟩) (N.zero_le θ R) i
  simp only [Weight.const, Weight.IsMean.mass_eq] at this
  linarith [r.len_zero θ, mul_le_mul_of_nonneg_left s (mul_nonneg q r.valid.rank_pos.le)]

theorem HasExponent.sparse (h : N.HasExponent v m e) (n : N.Valid) (c : C.Valid) (d : Disjoint N.sites C.sites) (r : (N * C).IsRel v R ξ μ)
    (b : C.toSample₂.BalancedAt v H ξ μ) (k : ∀ z, m z ∈ Icc 0 H) (p : 0 < H := by positivity) (q : 0 ≤ μ := by positivity) (x : 0 ≤ ξ := by positivity) :
    (N * C).Sparse v m μ (3 * e + 6 * (H * ξ)) := by
  obtain ⟨I, i, w, o, s, g⟩ := h
  have := Bdd.of_mem k; have := c.lies; have := r.lies H
  have le := mul_le_lat n c d i le_rfl o c.lies
  have z := (N * C).zero_le H R
  have u := mul_nonneg q r.valid.rank_pos.le
  have s₁ : H - v m - e ≤ N.share v (fun _ => H) I := by
    have : Bdd fun z => len (twist (m z) N.lat) (I ⊔ sub (N.kernel z)) := bdd_len_of_le (M := N.lat) (fun z => twist_le _ (k z).1) _
    have : v.lenShare (fun z => N.vanish (fun _ => H) z ⊔ I) N.lat ≤ v fun z => N.rank * m z + len (twist (m z) N.lat) (I ⊔ sub (N.kernel z)) := by
      refine v.mono (fun z => ?_) (bdd_len _ _)
      have := len_triangle N.lat (twist (m z) N.lat ⊔ sub (N.kernel z)) (I ⊔ sub (N.kernel z))
      rw [len_target _ _ (k z).1, len_sup_of_le le_sup_right, span_lat, n.rank_eq, mul_comm] at this
      exact (len_mono_right _ (sup_le le_sup_right (le_sup_of_le_left le_sup_right))).trans this
    rw [n.lenShare_quot v i fun _ => H, n.share_self v fun _ => p.le] at this
    simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at this
    exact le_of_mul_le_mul_left (by linarith) n.rank_pos
  have s₂ := r.valid.share_sup_le v m (I * C.lat) ((N * C).zero H R)
  rw [share_mul_right n c d v m (by sites)] at s₂
  replace s₂ := s₂.trans (add_le_add s (r.share_zero fun z => (k z).2))
  refine ⟨_, sup_le le z, by within, Class.sup _ (by rw [mul_sites]; sites) this, by linarith [n.share_nonneg v m I, mul_nonneg p.le x], fun X l => ?_⟩
  have h₁ := r.valid.len_le (toSample_mul n c d ▸ mul_comm C.toSample₂ _ ▸ b.mul (n.hasRank v) p q n.rank_pos.le) k (sup_le le z) l
  have h₂ := le_len_mul (m := fun _ => H) n c d b (fun _ => ⟨p.le, le_rfl⟩) i w o z (by within)
  rw [← mul_rank] at h₂
  linarith [len_eq_of_le_left le ((N * C).zero H R), r.len_zero H, mul_le_mul_of_nonneg_left s₁ u, mul_le_mul_of_nonneg_left s₂ u,
    mul_le_mul_of_nonneg_left (r.share_zero (m := fun _ => H) fun _ => le_rfl) u]

section
variable (n : N.Valid) (f : F.Valid) (c : C.Valid) (d : Disjoint N.sites F.sites) (d' : Disjoint (N.sites ∪ F.sites) C.sites) (k : ∀ z, m z ∈ Icc 0 H)
  (l : J ≤ (N * F).lat) (o : Lies (N * F).sites J)
include n f c d d' k l o

theorem le_len_of_isHallMin (h : IsHallMin F.sites F.lat (ρ * F.rank) N.lat J Y) (b : (F * C).toSample₂.BalancedAt v H η μ) (z : Z ≤ (N * C).lat)
    (w : (N * C).lat ≲ Z) (s : Lies (N * C).sites Z) (p : 0 < H := by positivity) (q : 0 ≤ μ := by positivity) :
    μ * (N.rank * C.rank) * (N.share v m Y - (N * C).share v m Z - (N * F).share v m J - H * η) ≤ ρ * len (Y * C.lat) Z := by
  rw [mul_sites] at o s
  have := n.lies; have := f.lies; have := c.lies; have := Bdd.of_mem k
  have y : Lies N.sites Y := h.lies n.lies (by rwa [union_comm])
  obtain ⟨nc, fc⟩ := disjoint_union_left.1 d'
  have d₁ : Disjoint N.sites (F * C).sites := disjoint_union_right.2 ⟨d, nc⟩
  have d₂ : Disjoint (N * C).sites F.sites := disjoint_union_left.2 ⟨d, fc.symm⟩
  have e : N * C * F = N * (F * C) := by ac_rfl
  have l₁ := mul_le_lat (n.mul c nc) f d₂ z le_rfl s f.lies
  have l₂ := mul_le_lat (n.mul f d) c d' l le_rfl o c.lies
  have s₁ := share_mul_right (X := Z) (n.mul c nc) f d₂ v m (by sites)
  have s₂ := share_mul_right (X := J) (n.mul f d) c d' v m (by sites)
  have w₁ : (N * C * F).lat ≲ Z * F.lat := by rw [lat_mul (n.mul c nc) f d₂]; rw [lat_mul n c nc] at w ⊢; exact w.mul (.refl _)
  rw [e] at l₁ s₁ w₁; rw [mul_assoc] at l₂ s₂
  have h₁ := le_len_mul n (f.mul c fc) d₁ b k h.le h.within y (sup_le l₁ l₂) (w₁.trans (.of_le le_sup_left))
  have h₂ := (n.mul (f.mul c fc) d₁).share_sup_le v m _ _ (.of_le (sup_le l₁ l₂))
  have w₂ : C.lat • Y ≲ Z := (Within.of_le ((mul_comm _ Y).trans_le (mul_le_lat n c nc h.le le_rfl y c.lies))).trans w
  have h₃ := h.petridis (Z := C.lat) (V := C.lat • Y ⊓ Z) inf_le_left
  have h₄ : len (Y * (F * C).lat) (Z * F.lat ⊔ J * C.lat) ≤ len (F.lat • C.lat • Y) (F.lat • (C.lat • Y ⊓ Z) ⊔ C.lat • J) := by
    rw [lat_mul f c fc, mul_comm Y, mul_assoc, mul_comm Z, mul_comm J]
    exact len_mono_right _ (sup_le_sup_right (smul_le_right inf_le_right) _)
      (((Within.refl F.lat).smul (Y := C.lat • Y) (Y' := C.lat • Y ⊓ Z) (by within)).trans (.of_le le_sup_left))
  rw [mul_comm Y, mul_eq_smul]; rw [len_inf] at h₃; rw [s₁, s₂] at h₂; rw [mul_rank] at h₁
  have := n.rank_pos; have := c.rank_pos; have := f.rank_pos
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ μ * (N.rank * (F.rank * C.rank)) by positivity)]) this

theorem Sparse.share_le (s : (N * C).Sparse v m μ e) (b : (F * C).toSample₂.BalancedAt v H η (ρ * μ))
    (h : IsHallMin F.sites F.lat ((1 - τ) * ρ * F.rank) N.lat J Y) (p : 0 < H := by positivity) (q : 0 < μ := by positivity) (r : 0 < ρ := by positivity)
    (t : 0 ≤ τ := by positivity) : τ * N.share v m Y ≤ (N * F).share v m J + (e + H * η) := by
  obtain ⟨Z, z, w, o', s, g⟩ := s
  have y : Lies N.sites Y := h.lies n.lies (by rwa [union_comm])
  have nc := (disjoint_union_left.1 d').1
  have h₁ := (le_len_of_isHallMin n f c d d' k l o h b z w o').trans
    (mul_le_mul_of_nonneg_left (g _ (mul_le_lat n c nc h.le le_rfl y c.lies)) (nonneg_of_mul_nonneg_left h.nonneg f.rank_pos))
  rw [share_mul_right n c nc v m (by sites) (.of_le h.le), mul_rank] at h₁
  have := n.rank_pos; have := c.rank_pos
  have u : 0 < ρ * μ * (N.rank * C.rank) := by positivity
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left s (mul_nonneg u.le t)]) u

end

omit [v.IsMean] in
theorem isPencil (n : N.Valid) (f : F.Valid) (d : Disjoint N.sites F.sites) (w : (N * F).lat ≲ J) : IsPencil F.sites F.lat N.lat J :=
  ⟨f.countable, by rwa [← mul_eq_smul, mul_comm, ← lat_mul n f d], f.lies, by sites [n.lies]⟩

end RankTwoForms.Heights.Space
