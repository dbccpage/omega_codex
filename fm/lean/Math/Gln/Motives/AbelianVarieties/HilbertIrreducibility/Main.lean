import Gln.Motives.AbelianVarieties.HilbertIrreducibility.OneParameter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.OneParameter
open Polynomial Filter Finset
open Topology

theorem jordan {G X : Type} [Group G] [MulAction G X] {s : Finset X} (orb : ∀ a ∈ s, MulAction.orbit G a = s) (two : 1 < #s) :
    ∃ g : G, ∀ a ∈ s, g • a ≠ a := by
  classical
  by_contra! n
  have ind (a) (m : a ∈ s) : (MulAction.stabilizer G a).index = #s := by rw [MulAction.index_stabilizer, orb a m, Set.ncard_coe_finset]
  have dis := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one (H := MulAction.stabilizer G) (g := fun _ => 1) (s := s)
    (by simpa [Set.eq_univ_iff_forall] using n)
    (by rw [sum_congr rfl fun a m => by rw [ind a m], sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega))])
  rw [filter_true_of_mem fun a m => ⟨by rw [ind a m]; omega⟩] at dis
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 two
  exact Set.disjoint_left.1 (dis ha hb ne) (show (1 : G) ∈ _ by simp) (by simp)

theorem eventually_fixed (g : Qbar[X][X]) :
    ∀ᶠ τ : GalQ in 𝓝 1, ∀ s : ℤ, (g.map (evalRingHom (s : Qbar))).map (τ : Qbar →+* Qbar) = g.map (evalRingHom (s : Qbar)) := by
  have (c : Qbar[X]) : ∀ᶠ τ : GalQ in 𝓝 1, ∀ s : ℤ, τ (c.eval (s : Qbar)) = c.eval (s : Qbar) := by
    induction c using Polynomial.induction_on' with
    | add f g a b => filter_upwards [a, b] with τ a b t using by simp only [eval_add, map_add, a, b]
    | monomial n a =>
      filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ) a).mem_nhds (one_mem _)] with τ (h : τ a = a) t using by simp [h]
  induction g using Polynomial.induction_on' with
  | add f g a b => filter_upwards [a, b] with τ a b t using by simp only [Polynomial.map_add, a, b]
  | monomial n c => filter_upwards [this c] with τ a t using by simp [a]

open Classical in
theorem orbit_eq {H : Subgroup GalQ} {P : Qbar[X]} (mo : P.Monic) (fix : ∀ τ ∈ H, P.map (τ : Qbar →+* Qbar) = P)
    (no : ∀ f : Qbar[X], f.Monic → f ∣ P → 0 < f.natDegree → f.natDegree < P.natDegree → ∃ i, ∃ τ ∈ H, τ (f.coeff i) ≠ f.coeff i)
    (a : Qbar) (ha : a ∈ P.roots.toFinset) : MulAction.orbit H a = P.roots.toFinset := by
  have r (τ) (m : τ ∈ H) : P.roots = P.roots.map τ := by
    have r := (IsAlgClosed.splits P).roots_map (τ : Qbar →+* Qbar)
    rwa [fix τ m] at r
  rw [Multiset.mem_toFinset] at ha
  ext b
  rw [mem_coe, Multiset.mem_toFinset]
  refine ⟨?_, fun hb => ?_⟩
  · rintro ⟨τ, rfl⟩
    rw [r τ τ.2]
    exact Multiset.mem_map_of_mem _ ha
  by_contra n
  let s := P.roots.filter fun z => ∃ τ ∈ H, τ a = z
  have lt : s < P.roots := (Multiset.filter_le _ _).lt_of_ne fun e =>
    let ⟨τ, m, e⟩ := Multiset.filter_eq_self.1 e b hb; n ⟨⟨τ, m⟩, e⟩
  obtain ⟨i, τ, m, h⟩ := no _ (monic_multisetProd_X_sub_C s) ((s.prod_X_sub_C_dvd_iff_le_roots mo.ne_zero).2 lt.le)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card]
        exact Multiset.card_pos_iff_exists_mem.2 ⟨a, Multiset.mem_filter.2 ⟨ha, 1, one_mem _, rfl⟩⟩)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card]
        exact (Multiset.card_lt_card lt).trans_le (card_roots' _))
  have e : s = s.map τ := by
    refine (congrArg (Multiset.filter _) (r τ m)).trans
      ((Multiset.filter_map _ _ _).trans (congrArg _ (Multiset.filter_congr fun z _ => ?_)))
    exact ⟨fun ⟨κ, k, e⟩ => ⟨τ⁻¹ * κ, mul_mem (inv_mem m) k, τ.symm_apply_eq.2 e⟩, fun ⟨κ, k, e⟩ => ⟨τ * κ, mul_mem m k, congrArg τ e⟩⟩
  refine h ((coeff_map (τ : Qbar →+* Qbar) i).symm.trans ?_)
  conv_rhs => rw [e]
  simp [Polynomial.map_multiset_prod]

theorem exists_moves {g : Qbar[X][X]} (mo : g.Monic) (ir : Irreducible g) (two : 2 ≤ g.natDegree) {N : Subgroup GalQ}
    (o : IsOpen (N : Set GalQ)) : ∃ s : ℤ, ∃ τ ∈ N, ∀ r ∈ (g.map (evalRingHom (s : Qbar))).roots, τ r ≠ r := by
  classical
  obtain ⟨K, _, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (inter_mem (o.mem_nhds N.one_mem) (eventually_fixed g))
  obtain ⟨G, hG, res⟩ := Bertini.exists_resolvents mo ir
  obtain ⟨s, no⟩ := exists_no_root (G := insert g G) (forall_mem_insert .. |>.2 ⟨⟨mo, ir, two⟩, hG⟩) K
  have no (a) (q) (m : q ∈ insert g G) (z : q.eval₂ (evalRingHom (s : Qbar)) a = 0) : ∃ τ ∈ K.fixingSubgroup, τ a ≠ a := by
    by_contra! n
    refine no a ?_ q m (by rwa [← eval₂_evalRingHom])
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact fun τ => n τ τ.2
  have m := mo.map (evalRingHom (s : Qbar))
  have orb := orbit_eq (H := K.fixingSubgroup) m (fun τ k => (hK k).2 s) fun f fm dv pos lt => by
    obtain ⟨q, k, i, z⟩ := res _ _ f fm dv pos (lt.trans_le natDegree_map_le)
    exact ⟨i, no _ q (mem_insert_of_mem k) z⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (g.map (evalRingHom (s : Qbar)))
    (natDegree_pos_iff_degree_pos.1 (by rw [mo.natDegree_map]; omega)).ne'
  obtain ⟨κ, k, ne⟩ := no a g (mem_insert_self _ _) ((eval_map _ _).symm.trans ha)
  have ha := Multiset.mem_toFinset.2 ((mem_roots m.ne_zero).2 ha)
  obtain ⟨τ, h⟩ := jordan orb (one_lt_card.2 ⟨κ a, by rw [← mem_coe, ← orb a ha]; exact ⟨⟨κ, k⟩, rfl⟩, a, ha, ne⟩)
  exact ⟨s, τ, (hK τ.2).1, fun r m => h r (Multiset.mem_toFinset.2 m)⟩

end ShtukaTheory.Abelian.Reference.Approx.OneParameter
