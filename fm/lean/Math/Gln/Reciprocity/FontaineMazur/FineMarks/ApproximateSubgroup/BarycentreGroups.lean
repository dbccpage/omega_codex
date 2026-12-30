import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AssociatedGroups
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Barycentre

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} {S : Scale I} {α A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] {θ : ∀ i, A i → B i}

theorem Represents.size_ker {P : I → Points} {x : ∀ i, (P i).Point (A i)} (h : S.Represents x fun i => almostKer (θ i))
    (hθ : S.IsAlmostHom θ) : S.Small fun i => |log (Nat.card (A i)) - logRange (θ i) - log (almostKer (θ i)).ncard| := by
  obtain ⟨_, κ, h, -⟩ := h
  obtain ⟨g, d, w⟩ := h.exists_centre
  have a : S.Determines κ θ := (d.map θ).trans (Close.symm ⟨(hθ.map_sub _ g).symm.fewValues_of_close (hθ.within_ker.1 w)⟩).determines
  have b : S.Determines θ κ := (Determines.refl.map fun i => invFun (θ i)).trans
    (h.determines (within_of_mem fun _ x => ⟨x, _, (invFun_eq ⟨x, rfl⟩).symm, rfl⟩))
  exact (h.size.add (a.logRange_le.max b.logRange_le)).mono fun _ => by grind

theorem Short.small_inner {P : I → Points} {x x' y y' : ∀ i, (P i).Point (A i)} (h : S.Short fun i => dist (x i) (x' i))
    (k : S.Short fun i => dist (y i) (y' i)) (hx : S.Bounded fun i => ‖x' i‖ ^ 2) (hy : S.Bounded fun i => ‖y i‖ ^ 2) :
    S.Small fun i => |⟪x i, y i⟫ - ⟪x' i, y' i⟫| :=
  ((h.mul hy).add (k.mul hx)).mono fun i => (abs_sub_le _ ⟪x' i, y i⟫ _).trans <| by
    simpa [mul_comm] using add_le_add ((P i).innerPairing.abs_pair_sub_le_left (x i) (x' i) (y i))
      ((P i).innerPairing.abs_pair_sub_le_right (x' i) (y i) (y' i))

theorem Bounded.coneAdd {P : I → Points} {x y : ∀ i, (P i).Point (A i)} (hx : S.Bounded fun i => ‖x i‖ ^ 2)
    (hy : S.Bounded fun i => ‖y i‖ ^ 2) : S.Bounded fun i => ‖x i ∔ y i‖ ^ 2 :=
  ((hx.add hy).const_mul 2).mono fun _ => (pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_coneAdd_le ..) 2).trans add_sq_le

namespace Marked

variable {M : I → Model} {m : S.Marked M} [S.Moderate A] [S.Moderate B] [S.Moderate C] {Z y : ∀ i, (M i).Point (A i)}
  {K : ∀ i p, (M i).Place p → Set (A i)} {L : ∀ i, Set (A i)}

theorem IsUpper.bounded (h : m.IsUpper Z K) : S.Bounded fun i => ‖Z i‖ ^ 2 :=
  let ⟨_, s, h⟩ := h
  s.bounded_norm_sq ((m.bounded_centre fun c => by simpa using (h c).bounded.coneAdd (S.bounded_whole _ A)).coneAdd
    represents_neg.bounded)

theorem IsLower.le_inner (h : m.IsLower Z K) (k : S.Represents y L)
    (maps : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K i _ (c.v i)) L) :
    S.Small fun i => -(M i).mass (Z i) - ⟪y i, Z i⟫ := by
  have ⟨x, s, data⟩ := h
  obtain ⟨_, κ, k, s'⟩ := k
  have := m.small_integral (f := fun i p v => -(M i).mass (x i p v) - ⟪(M i).noise (κ i), x i p v⟫) fun c =>
    ((data c).isSharp.le_inner k.represents.isCrudeSubgroup ((data c).arrow k.represents isAlmostHom_id (maps c))).mono
      fun i => by rw [EuclideanCone.inner_comm]
  refine ((this.add s.small_mass).add (s'.small_inner s k.represents.bounded h.bounded)).mono fun i => ?_
  have := m.test x i ((M i).noise_heightLE_infoSubWhole (κ i))
  simp only [mass_centre, integral, mul_sub, mul_neg, Model.integral_sub, Model.integral_neg] at this ⊢
  grind

theorem IsUpper.le_inner (h : m.IsUpper Z K) (k : S.Represents y L)
    (maps : ∀ c : m.Choice, S.Maps (fun _ a => a) L fun i => K i _ (c.v i)) :
    S.Small fun i => -(M i).mass (y i) - ⟪y i, Z i⟫ := by
  have ⟨x, s, data⟩ := h
  obtain ⟨_, κ, k, s'⟩ := k
  have := m.small_integral (f := fun i p v => -⟪(M i).noise (κ i), x i p v⟫) fun c =>
    (k.represents.isSharp.le_inner (data c).isCrudeSubgroup (k.represents.arrow (data c) isAlmostHom_id (maps c))).mono
      fun i => by rw [Points.inner_coneAdd_neg]; linarith
  refine ((this.add s'.small_mass).add (s'.small_inner s k.represents.bounded h.bounded)).mono fun i => ?_
  have := m.test x i ((M i).noise_heightLE_infoSubWhole (κ i))
  simp only [Points.inner_coneAdd_neg, integral, mul_neg, Model.integral_neg] at this ⊢
  grind

theorem IsLower.mass_range {j : ∀ i p, (M i).Place p → α i → A i} (h : m.IsLower Z fun i p v => range (j i p v))
    (inj : ∀ i, ∀ p ∈ m.primes i, ∀ v, Injective (j i p v)) :
    S.Small fun i => |(M i).mass (Z i) + m.total * log (Nat.card (α i))| :=
  h.mass fun c => small_of_nonpos fun i => by simp [ncard_range_of_injective (inj i _ (c.mem i) _)]

omit [S.Moderate B] in
theorem IsUpper.mass_ker {κ : ∀ i p, (M i).Place p → A i → B i} (h : m.IsUpper Z fun i p v => almostKer (κ i p v))
    (hκ : ∀ c : m.Choice, S.IsAlmostHom fun i => κ i _ (c.v i)) (onto : ∀ i, ∀ p ∈ m.primes i, ∀ v, Surjective (κ i p v)) :
    S.Small fun i => |(M i).mass (Z i) + log (Nat.card (A i)) - m.total * log (Nat.card (B i))| :=
  h.mass fun c => ((h.choose_spec.2 c).size_ker (hκ c)).mono fun i => by rw [logRange_of_surjective (onto i _ (c.mem i) _)]

variable {β : ∀ i, (M i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β) [S.IsCrudeSubgroup₂ Z]

theorem IsLower.dim_group {j : ∀ i p, (M i).Place p → α i → A i} (h : m.IsLower Z fun i p v => range (j i p v))
    (inj : ∀ i, ∀ p ∈ m.primes i, ∀ v, Injective (j i p v)) : E.dim (E.group Z) = E.real m.total * E.entropy α := by
  rw [E.dim_group, Elements.entropy, ← E.value_neg, ← E.value_const_mul]
  exact E.value_eq (h.mass_range inj) fun _ => by grind

theorem IsUpper.dim_group {κ : ∀ i p, (M i).Place p → A i → B i} (h : m.IsUpper Z fun i p v => almostKer (κ i p v))
    (hκ : ∀ c : m.Choice, S.IsAlmostHom fun i => κ i _ (c.v i)) (onto : ∀ i, ∀ p ∈ m.primes i, ∀ v, Surjective (κ i p v)) :
    E.dim (E.group Z) = E.entropy A - E.real m.total * E.entropy B := by
  rw [E.dim_group, Elements.entropy, Elements.entropy, ← E.value_neg, ← E.value_const_mul, ← E.value_sub]
  exact E.value_eq (h.mass_ker hκ onto) fun _ => by grind

theorem IsLower.group_le (h : m.IsLower Z K) (k : S.Represents y L)
    (maps : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K i _ (c.v i)) L) : E.group Z ≤ E.group y := by
  have := k.isCrudeSubgroup
  rw [E.le_iff_dim_le, inf_comm, k.isSharp.dim_inf, E.dim_group, ← E.value_neg]
  exact (E.value_le (h.le_inner k maps)).trans (E.value_mono fun i => (β i).inner_le_pair ..)

theorem IsUpper.le_group (h : m.IsUpper Z K) (k : S.Represents y L)
    (maps : ∀ c : m.Choice, S.Maps (fun _ a => a) L fun i => K i _ (c.v i)) : E.group y ≤ E.group Z := by
  have := k.isCrudeSubgroup
  rw [E.le_iff_dim_le, k.isSharp.dim_inf, E.dim_group, ← E.value_neg]
  exact (E.value_le (h.le_inner k maps)).trans (E.value_mono fun i => (β i).inner_le_pair ..)

variable {E} [BoundedPrimes A]

theorem IsLower.inducedElementHom_mem_of_forall_maps {w : ∀ i, (M i).Point (B i)} {L} (h : m.IsLower Z K) (hθ : S.IsAlmostHom θ) (k : S.Represents w L)
    (maps : ∀ c : m.Choice, S.Maps θ (fun i => K i _ (c.v i)) L) {a} (mem : a ∈ E.group Z) : E.inducedElementHom θ a ∈ E.group w :=
  (k.approx.preimage hθ).represents.inducedElementHom_mem_of_represents k hθ ((hθ.within_preimage k.approx).1 within_self)
    (h.group_le E (k.approx.preimage hθ).represents (fun c => (hθ.within_preimage k.approx).2 (maps c)) mem)

theorem IsLower.inducedElementHom_eq_of_close {j : ∀ i p, (M i).Place p → α i → A i} {θ' : ∀ i, A i → B i}
    (h : m.IsLower Z fun i p v => range (j i p v)) (hθ : S.IsAlmostHom θ) (hθ' : S.IsAlmostHom θ')
    (close : ∀ c : m.Choice, S.Close (fun i a => θ i (j i _ (c.v i) a)) fun i a => θ' i (j i _ (c.v i) a)) {a}
    (mem : a ∈ E.group Z) : E.inducedElementHom θ a = E.inducedElementHom θ' a := by
  simpa [E.almostHomMap_sub hθ hθ', sub_eq_zero] using
    h.inducedElementHom_mem_of_forall_maps (hθ.sub hθ') represents_zero (fun c => maps_range.2 (within_zero.2 (close c).few)) mem

theorem IsUpper.inducedElementHom_mem_of_within {j : ∀ i, B i → A i} (h : m.IsUpper Z K) (hj : S.IsAlmostHom j)
    (within : ∀ c : m.Choice, S.Within j fun i => K i _ (c.v i)) (b) : E.inducedElementHom j b ∈ E.group Z :=
  h.le_group E hj.isApprox_range.represents (fun c => maps_range.2 (within c))
    (represents_neg.inducedElementHom_mem_of_represents hj.isApprox_range.represents hj (maps_of_mem (by simp)) (by simp))

end Marked

end FontaineMazurTheory.Fine.Scale
