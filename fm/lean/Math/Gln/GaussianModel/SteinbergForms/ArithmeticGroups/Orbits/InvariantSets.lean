import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Orbits.Mixing

namespace SteinbergForms.Orbits

open Filter Topology Set MeasureTheory IsLattice
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable {Λ X K : Type} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]
  {d : Λ →* X} [IsLattice d] [Base] [NontriviallyNormedField K] [ProperSpace K] {s : DirectFactor X SL(n, K)} {C : Set (X × X)}

variable (d s C) in
structure Invariant : Prop where
  closed : IsClosed C
  left (γ δ) {x y} : (x, y) ∈ C → (d γ * x, d δ * y) ∈ C
  right (u) {x y} : (x, y) ∈ C → (x * s.incl u, y * s.incl u) ∈ C

theorem commute_sl {g} (h : s.proj g = 1) (u) : Commute g (s.incl u) := by rw [commute_iff_eq, mul_sl, h]; simp

variable (s) in
def ratio (p : X × X) := s.proj (p.1 * p.2⁻¹)

variable (s C) in
def crowded : Set (X × X) := {p | ∀ V, IsOpen V → p ∈ V → (ratio s '' (V ∩ C)).Infinite}

variable (s C) in
def fat (U : Set (X × X)) : Set (X × X) := {p | ∃ k ∈ U ∩ {k | s.proj k.1 = 1 ∧ s.proj k.2 = 1}, (p.1 * k.1, p.2 * k.2) ∈ C}

namespace Invariant

variable (i : Invariant d s C)
include i

protected theorem crowded : Invariant d s (crowded s C) where
  closed := isClosed_of_closure_subset fun _ h V o m => let ⟨_, m, k⟩ := mem_closure_iff.1 h V o m; k V o m
  left γ δ _ _ h V o m f := h ((fun p => (d γ * p.1, d δ * p.2)) ⁻¹' V) (o.preimage (by fun_prop)) m <|
    (f.image ((s.proj (d γ))⁻¹ * · * s.proj (d δ))).subset <| image_subset_iff.2 fun c k => ⟨_, ⟨_, ⟨k.1, i.left γ δ k.2⟩, rfl⟩, by simp [ratio, mul_assoc]⟩
  right u _ _ h V o m f := h ((fun p => (p.1 * s.incl u, p.2 * s.incl u)) ⁻¹' V) (o.preimage (by fun_prop)) m <|
    f.subset <| image_subset_iff.2 fun c k => ⟨_, ⟨k.1, i.right u k.2⟩, by simp [ratio, mul_assoc]⟩

protected theorem fat {U} (c : IsCompact U) : Invariant d s (fat s C U) where
  closed := isClosed_exists (c.inter_right (.and (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) (by fun_prop))))
    (i.closed.preimage (f := fun p : (X × X) × X × X => (p.1.1 * p.2.1, p.1.2 * p.2.2)) (by fun_prop))
  left γ δ _ _ := fun ⟨k, a, b⟩ => ⟨k, a, by simpa only [mul_assoc] using i.left γ δ b⟩
  right u _ _ := fun ⟨k, a, b⟩ => ⟨k, a, by simpa only [mul_assoc, (commute_sl a.2.1 u).eq, (commute_sl a.2.2 u).eq] using i.right u b⟩

theorem exists_many {c} (h : c ∈ crowded s C) {U} (cU : IsCompact U) (nhd : U ∈ 𝓝 1) (k : ℕ) :
    ∃ T : Finset (Fin m → K), T.card = k ∧ ∃ z y, (z, y) ∈ crowded s C ∧ ∀ x ∈ T, (z * s.incl (horo x), y) ∈ fat s C U := by
  classical
  obtain ⟨B, cB, red⟩ := IsLattice.cocompact (d := d)
  have f := i.fat cU
  induction k with
  | zero => exact ⟨∅, rfl, c.1, c.2, by simpa⟩
  | succ k ih =>
    obtain ⟨T, rfl, z, y, h⟩ := ih
    let R (b) (p : X × X) := (p ∈ crowded s C ∧ ∀ x ∈ T, (p.1 * s.incl (horo x), p.2) ∈ fat s C U) ∧ (p.1 * s.incl b, p.2) ∈ fat s C U
    have e : {b | ∃ p, R b p} = {b | ∃ p ∈ B ×ˢ B, R b p} := ext fun b => ⟨fun ⟨p, h, r⟩ =>
      let ⟨γ, a⟩ := red p.1; let ⟨δ, b⟩ := red p.2
      ⟨(_, _), ⟨a, b⟩, ⟨i.crowded.left γ δ h.1, fun x m => by simpa only [mul_assoc] using f.left γ δ (h.2 x m)⟩, by simpa only [mul_assoc] using f.left γ δ r⟩,
      fun ⟨_, _, h⟩ => ⟨_, h⟩⟩
    suffices (horo ⁻¹' {b | ∃ p, R b p}).Infinite from
      let ⟨x, ⟨p, h, r⟩, new⟩ := this.exists_notMem_finset T
      ⟨insert x T, T.card_insert_of_notMem new, p.1, p.2, h.1, (Finset.forall_mem_insert ..).2 ⟨r, h.2⟩⟩
    refine infinite_horo ?_ (fun x b ⟨p, h, r⟩ => ⟨_, ⟨i.crowded.right (horo x) h.1, fun u m => ?_⟩, by simpa [mul_assoc] using f.right (horo x) r⟩) ?_
    · rw [e]
      refine isClosed_exists (cB.prod cB) (.and (.and (i.crowded.closed.preimage continuous_snd) ?_) (f.closed.preimage (by fun_prop)))
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => f.closed.preimage (by fun_prop)
    · simpa only [mul_assoc, ((horo_comm x u).map s.incl).eq] using f.right (horo x) (h.2 u m)
    · intro no
      have r : Continuous s.rest := by unfold DirectFactor.rest; fun_prop
      have t := (show Continuous fun c : X × X => s.proj (z⁻¹ * (c.1 * c.2⁻¹) * y) by fun_prop).tendsto' (z, y) 1 (by simp)
      have t' := (show Continuous fun c : X × X => (s.rest (z⁻¹ * c.1), s.rest (y⁻¹ * c.2)) by fun_prop).tendsto' (z, y) 1 (by simp [DirectFactor.rest])
      obtain ⟨V, sub, o, m⟩ := eventually_nhds_iff.1 ((t.eventually no).and (t'.eventually_mem nhd))
      refine h.1 V o m ((finite_singleton (s.proj z * 1 * (s.proj y)⁻¹)).subset (image_subset_iff.2 fun c k => ?_))
      have q (x) : s.proj (s.rest x) = 1 := by simp [DirectFactor.rest]
      have : s.proj (z⁻¹ * (c.1 * c.2⁻¹) * y) = 1 := by_contra fun ne => (sub c k.1).1 ⟨ne, (z, y), h, _, ⟨(sub c k.1).2, q _, q _⟩, by
        have w (x) : s.rest x = x * (s.incl (s.proj x))⁻¹ := eq_mul_inv_of_mul_eq ((commute_sl (q x) _).eq.trans (mul_inv_cancel_left ..))
        dsimp only
        rw [mul_assoc z, ← (commute_sl (q _) _).eq]
        simpa [w, mul_assoc] using i.right (s.proj (c.2⁻¹ * y)) k.2⟩
      rw [← this]; simp [ratio, mul_assoc]

variable (mix : Mixing d ((cocompact _).comap s.proj))
include mix

theorem mem_of_many (h : ∀ k, ∃ T : Finset (Fin m → K), T.card = k ∧ ∃ z y, ∀ x ∈ T, (z * s.incl (horo x), y) ∈ C) (g) : g ∈ C := by
  by_contra no
  have (y : X) : ∃ x, (x, y) ∉ C := by
    obtain ⟨u, _, ⟨γ, rfl⟩, k⟩ := exists_horo s mix (i.closed.isOpen_compl.preimage (.prodMk_right g.1)) ⟨g.2, no⟩ y
    exact ⟨g.1 * (s.incl (horo u))⁻¹, fun p => k (by simpa using i.right (horo u) (i.left 1 γ p))⟩
  choose g no using this
  obtain ⟨B, cB, red⟩ := IsLattice.cocompact (d := d)
  choose O U oO mO oU mU sub using fun y => mem_nhds_prod_iff'.1 (i.closed.compl_mem_nhds (no y))
  obtain ⟨J, cover⟩ := cB.elim_finite_subcover U oU fun y _ => mem_iUnion.2 ⟨y, mU y⟩
  obtain ⟨k, spread⟩ := exists_spread s mix (fun j : J => oO j) fun j => ⟨_, mO j⟩
  obtain ⟨T, card, z, y, m⟩ := h k
  obtain ⟨a, ne⟩ := spread T card
  have o : IsOpen {z | ∀ j : J, ∃ x ∈ T, ∃ γ ∈ d.range, γ * (z * s.incl (horo x * a)) ∈ O j} := isOpen_iff_eventually.2 fun z h => eventually_all.2 fun j =>
    let ⟨x, p, γ, q, h⟩ := h j
    (((oO j).preimage (show Continuous fun z => γ * (z * s.incl (horo x * a)) by fun_prop)).eventually_mem h).mono fun _ h => ⟨x, p, γ, q, h⟩
  obtain ⟨u, _, ⟨γ, rfl⟩, p⟩ := exists_horo s mix o ne z
  obtain ⟨δ, k⟩ := red (y * s.incl (horo u * a))
  obtain ⟨j, hj, k⟩ := mem_iUnion₂.1 (cover k)
  obtain ⟨x, hx, _, ⟨γ', rfl⟩, q⟩ := p ⟨j, hj⟩
  refine sub j (mk_mem_prod q k) ?_
  simpa [mul_assoc, ((horo_comm x u).map s.incl).left_comm] using i.left (γ' * γ) δ (i.right (horo u * a) (m x hx))

theorem finite_image (ne : C ≠ univ) {B} (c : IsCompact B) : (ratio s '' (B ∩ C)).Finite := by
  have (c : X × X) : ∃ V, IsOpen V ∧ c ∈ V ∧ (ratio s '' (V ∩ C)).Finite := by
    contrapose! ne
    refine eq_univ_of_forall fun g => by_contra fun no => ?_
    obtain ⟨U, nhd, sub, c⟩ := local_compact_nhds ((continuous_const_mul g).tendsto' 1 g (mul_one g) (i.closed.compl_mem_nhds no))
    obtain ⟨k, a, b⟩ := (i.fat c).mem_of_many mix (fun k => let ⟨T, e, z, y, _, h⟩ := i.exists_many ne c nhd k; ⟨T, e, z, y, h⟩) g
    exact sub a.1 b
  choose V o m f using this
  obtain ⟨J, cover⟩ := c.elim_finite_subcover V o fun y _ => mem_iUnion.2 ⟨y, m y⟩
  exact (J.finite_toSet.biUnion fun j _ => f j).subset (image_subset_iff.2 fun c h =>
    let ⟨j, p, q⟩ := mem_iUnion₂.1 (cover h.1); mem_biUnion p ⟨c, ⟨q, h.2⟩, rfl⟩)

end SteinbergForms.Orbits.Invariant
