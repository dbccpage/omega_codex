import Gln.Reciprocity.FontaineMazur.Character.Means.Average

noncomputable section

open Module Finset

namespace FontaineMazurTheory.Character

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V}

theorem Linear.character_subrepresentation {A B : Submodule k V} (le : A ≤ B) (hA : ∀ g, A ≤ A.comap (ρ g))
    (hB : ∀ g, B ≤ B.comap (ρ g)) (g : G) : (ρ.subrepresentation B hB).character g = (ρ.subrepresentation A hA).character g +
      ((ρ.subrepresentation B hB).quotient (A.comap B.subtype) fun g _ h => hA g h).character g := by
  rw [Linear.character_eq_add (ρ := ρ.subrepresentation B hB) (A.comap B.subtype) fun g _ h => hA g h]
  congr 1
  exact (LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe le)).symm

variable [CharZero k] [IsAlgClosed k] (χ : G →* k)

open Classical in
theorem Linear.IsSimple.hasAverage [Nontrivial V] (simple : Linear.IsSimple ρ) :
    HasAverage (fun g => ρ.character g * χ g⁻¹) (if ∀ g v, ρ g v = χ g • v then 1 else 0) := by
  have ne (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  split_ifs with scalar
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have line : finrank k V = 1 := (finrank_eq_one_iff_of_nonzero v hv).2 <|
      simple.eq_top hv fun g => Submodule.mem_span_singleton.2 ⟨_, (scalar g v).symm⟩
    have eq (g) : ρ g = χ g • 1 := LinearMap.ext (scalar g)
    simpa [Representation.character, eq, line, ne] using HasAverage.const (G := G) (1 : k)
  let π : Representation k (⊤ : Subgroup G) V := ⟨⟨fun g => (χ g)⁻¹ • ρ g, by simp⟩, fun g h => by simp [smul_smul]⟩
  refine (Linear.isIrreducibleTrace π (fun W hW => simple W fun g v hv => ?_) (by simp) fun g => ?_).hasAverage_zero
    fun one => scalar fun g v => ?_
  · exact (W.smul_mem_iff (inv_ne_zero (ne g))).1 (hW ⟨g, trivial⟩ v hv)
  · simp [π, Representation.character, mul_comm]
  · have line : finrank k V = 1 := by simpa using congrFun one 1
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one line (ρ g)
    obtain rfl : c = χ g := by simpa [Representation.character, hc, line, mul_inv_eq_one₀ (ne g)] using congrFun one g
    exact LinearMap.congr_fun hc v

open Classical in
theorem HasAverage.of_minimal {A B : Submodule k V} {hA : ∀ g, A ≤ A.comap (ρ g)} {m : k}
    (h : HasAverage (fun g => (ρ.subrepresentation A hA).character g * χ g⁻¹) m)
    (min : Minimal (fun U => A < U ∧ ∀ g, U ≤ U.comap (ρ g)) B) :
    HasAverage (fun g => (ρ.subrepresentation B min.1.2).character g * χ g⁻¹)
      (m + if ∀ g, ∀ v ∈ B, ρ g v - χ g • v ∈ A then 1 else 0) := by
  let π := (ρ.subrepresentation B min.1.2).quotient (A.comap B.subtype) fun g _ h => hA g h
  have : Nontrivial (B ⧸ A.comap B.subtype) :=
    Submodule.Quotient.nontrivial_iff.2 (mt Submodule.comap_subtype_eq_top.1 min.1.1.not_ge)
  have simple : Linear.IsSimple π := fun W hW => by
    let U := (W.comap (Submodule.mkQ _)).map B.subtype
    have mem (v : B) : v.1 ∈ U ↔ Submodule.Quotient.mk v ∈ W := B.injective_subtype.mem_set_image
    have le : A ≤ U := fun v hv => (mem ⟨v, min.1.1.le hv⟩).2 <| by
      exact Submodule.le_comap_mkQ _ W (show ⟨v, _⟩ ∈ A.comap B.subtype from hv)
    rw [Submodule.eq_bot_iff, Submodule.eq_top_iff']
    simp only [(Submodule.Quotient.mk_surjective _).forall, ← mem]
    refine le.eq_or_lt.imp (fun eq v hv => (Submodule.Quotient.mk_eq_zero _).2 (eq.ge hv)) fun lt v => ?_
    refine min.2 ⟨lt, ?_⟩ (Submodule.map_subtype_le ..) v.2
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨ρ.subrepresentation B min.1.2 g v, hW g _ hv, rfl⟩
  have scalar : (∀ g v, π g v = χ g • v) ↔ ∀ g, ∀ v ∈ B, ρ g v - χ g • v ∈ A := forall_congr' fun g =>
    (Submodule.Quotient.mk_surjective _).forall.trans (Subtype.forall.trans (forall₂_congr fun _ _ => Submodule.Quotient.eq _))
  simp only [Linear.character_subrepresentation min.1.1.le hA, add_mul, ← scalar]
  exact h.add (simple.hasAverage χ)

theorem hasAverage_of_series {n : ℕ} {W : ℕ → Submodule k V} (bot : W 0 = ⊥) (top : W n = ⊤)
    (step : ∀ i < n, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, ρ g v ∈ U) (W (i + 1))) :
    HasAverage (fun g => ρ.character g * χ g⁻¹) (Set.ncard {i | i < n ∧ ∀ g, ∀ v ∈ W (i + 1), ρ g v - χ g • v ∈ W i} : k) := by
  classical
  have key : ∃ h, HasAverage (fun g => (ρ.subrepresentation (W n) h).character g * χ g⁻¹)
      (∑ i ∈ range n, if ∀ g, ∀ v ∈ W (i + 1), ρ g v - χ g • v ∈ W i then 1 else 0) := by
    clear top
    induction n with
    | zero =>
      rw [bot]
      refine ⟨fun _ => bot_le, ?_⟩
      simpa [Representation.character, Subsingleton.eq_zero (α := End k (⊥ : Submodule k V))]
        using HasAverage.const (G := G) (0 : k)
    | succ n ih =>
      obtain ⟨_, h⟩ := ih fun i lt => step i (by omega)
      rw [sum_range_succ]
      exact ⟨_, h.of_minimal χ (step n (by omega))⟩
  rw [top, sum_boole, ← Set.ncard_coe_finset, coe_filter] at key
  obtain ⟨h, key⟩ := key
  have eq (g) : (ρ.subrepresentation ⊤ h).character g = ρ.character g := (LinearMap.trace_conj' _ Submodule.topEquiv).symm
  simpa only [eq, mem_range] using key

theorem IsTrace.hasAverage_ind_mul {G' : Type} [Group G'] {f : G' →* G} [f.range.FiniteIndex] {τ : G → k} {m : k}
    (h : IsTrace f.range τ) (avg : HasAverage (fun g => τ (f g) * χ (f g)⁻¹) m) :
    HasAverage (fun g => ind f.range τ g * χ g⁻¹) m := by
  have tr : IsTrace f.range fun g => τ g * χ g⁻¹ := by
    convert h.mul ((isTrace_monoidHom χ).dual.restrict le_top) using 1
    ext g
    by_cases mem : g ∈ f.range
    · rw [Pi.mul_apply, res_of_mem mem]
    · simp [h.zero g mem]
  obtain ⟨m', hm'⟩ := tr.exists_average
  obtain ⟨n, x, hx⟩ := exists_isTransversal (le_top (a := f.range))
  obtain ⟨ι, _, c, g, one, eq⟩ := avg
  have total := hm'.mul_eq (m' := m) (fun i : Fin n × ι => c i.2) (fun i => x i.1 * f (g i.2)) fun y => by
    obtain ⟨j, hj, unique⟩ := hx.existsUnique y⁻¹ trivial
    simp only [← mul_inv_rev, inv_mem_iff] at hj unique
    obtain ⟨z, hz⟩ := hj
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single j fun j' ne => sum_eq_zero fun i _ => ?_]
    · simpa only [mul_one, map_mul, hz, mul_assoc] using eq z 1
    · rw [h.zero _ fun mem => ne (unique _ ?_), zero_mul, mul_zero]
      rwa [← mul_assoc, Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨_, rfl⟩)] at mem
  convert HasAverage.sum (fun i => hm'.translate (x i)⁻¹ (x i)) univ using 1
  · ext y
    rw [hx.ind_eq h.conj, sum_mul, Finset.sum_apply]
    exact sum_congr rfl fun i _ => congrArg _ ((isTrace_monoidHom χ).dual.conj (x i) trivial y).symm
  · simp [← total, Fintype.sum_prod_type, one]

end FontaineMazurTheory.Character
