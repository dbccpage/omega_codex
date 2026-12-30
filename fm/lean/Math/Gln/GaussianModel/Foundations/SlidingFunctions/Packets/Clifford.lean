import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Characters

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Systems Set Matrix
variable {G : Type} [Group G] {N : Subgroup G} {g : G} {f u x : G → ℂ} {d : ℕ} {ρ : N →* Matrix (Fin d) (Fin d) ℂ}

theorem exists_scalar (h : IsIrreducible ρ) {A} (comm : ∀ g, Commute (ρ g) A) : ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single (M := A) fun i j _ =>
    Commute.span_left (R := ℂ) (forall_mem_range.2 comm) _ (by simp [Characters.span_eq_top h])
  exact ⟨c, (smul_one_eq_diagonal c).symm⟩

theorem span_pi {I : Type} [Fintype I] {n : I → ℕ} {ρ : ∀ i, N →* Matrix (Fin (n i)) (Fin (n i)) ℂ} (irr : ∀ i, IsIrreducible (ρ i))
    (inj : Function.Injective fun i => char (ρ i)) : Submodule.span ℂ (range fun g i => ρ i g) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun A => Finset.univ_sum_single A ▸ sum_mem fun i _ => ?_
  obtain ⟨a, e, zero⟩ := exists_alg_eq (irr i) (A i) (.image (fun i => char (ρ i)) .univ)
  convert Submodule.sum_smul_mem _ (t := a.coeff.support) a.coeff fun g _ => Submodule.subset_span (R := ℂ) (mem_range_self (f := fun g i => ρ i g) g) using 1
  refine funext fun j => .trans (b := alg (ρ j) a) ?_ (by simp [alg, MonoidAlgebra.lift_apply, Finsupp.sum])
  obtain rfl | ne := eq_or_ne j i
  · simp [e]
  rw [Pi.single_eq_of_ne ne, isSemisimple_iff.1 (irr j).semisimple a ((shift_char ..).symm.trans (zero _ (by simp) ⟨_, _, irr j, rfl⟩ (inj.ne ne)))]

theorem entry_inj (h : IsIrreducible ρ) : Function.Injective (entry ρ) := (injective_iff_map_eq_zero _).2 <|
  (alg_surjective h).forall.2 (isSemisimple_iff.1 h.semisimple)

def Twisted (N : Subgroup G) (g : G) (x : G → ℂ) : Prop := ∀ y ∈ N, ∀ σ, x (y * σ) = x (σ * (g⁻¹ * y * g))

def conjugationStabilizer₂ (x : G → ℂ) : Subgroup G where
  carrier := {g | ∀ σ, x (g * σ) = x (σ * g)}
  one_mem' := by simp
  mul_mem' h k σ := by rw [mul_assoc, h, mul_assoc, k, mul_assoc]
  inv_mem' {g} h σ := by simpa [mul_assoc] using (h (g⁻¹ * σ * g⁻¹)).symm

variable [normal : N.Normal]

theorem mem_conj (g σ : G) : σ ∈ N ↔ g⁻¹ * σ * g ∈ N := by rw [normal.mem_comm_iff, mul_inv_cancel_left]

theorem entry_twist (A) (y : N) (σ) :
    entry ρ (A * ρ y - ρ (conjHom (mem_conj g) y) * A) σ = entry ρ A (y * σ) - entry ρ A (σ * (g⁻¹ * y * g)) := by
  by_cases m : σ ∈ N
  · lift σ to N using m
    refine .trans ?_ congr($(entry_coe ρ A (y * σ)) - $(entry_coe ρ A (σ * conjHom (mem_conj g) y))).symm
    simp [mul_assoc, mul_sub, trace_mul_comm (ρ y)]
  · simp [entry_of_notMem, m, N.mul_mem_cancel_left y.2, N.mul_mem_cancel_right ((mem_conj g _).1 y.2)]

theorem twisted_entry (h : IsIrreducible ρ) {A} : Twisted N g (entry ρ A) ↔ ∀ y, A * ρ y = ρ (conjHom (mem_conj g) y) * A :=
  Subtype.forall'.trans <| forall_congr' fun y => by
    rw [← sub_eq_zero, ← map_eq_zero_iff _ (entry_inj h)]
    simp only [funext_iff, entry_twist, Pi.zero_apply, sub_eq_zero]

theorem exists_twisted (h : IsIrr N u) (e : conjugate g u = u) : ∃ x ∈ translates N u, Twisted N g x ∧ x ≠ 0 := by
  obtain ⟨d, ρ, irr, rfl⟩ := id h
  have irr' : IsIrreducible (ρ.comp (conjHom (mem_conj g))) := ⟨irr.1, fun V s => irr.2 V fun y => by
    simpa [conjHom, mul_assoc] using s (conjHom (mem_conj g⁻¹) y)⟩
  obtain ⟨A, ne, comm⟩ := (Characters.mem_pieces_iff_hom irr irr'.semisimple).1 (by simp [char_conjHom, e, h.pieces_eq])
  exact ⟨entry ρ A, (Characters.mem_translates_char irr.semisimple).2 ⟨A, rfl⟩, (twisted_entry irr).2 fun y => (comm y).symm,
    (map_ne_zero_iff _ (entry_inj irr)).2 ne⟩

theorem Twisted.unique (t : Twisted N g x) (h : IsIrr N u) (m : x ∈ translates N u) (ne : x ≠ 0) :
    conjugate g u = u ∧ ∀ y ∈ translates N u, Twisted N g y → ∃ c : ℂ, y = c • x := by
  obtain ⟨d, ρ, irr, rfl⟩ := h
  obtain ⟨A, rfl : x = entry ρ A⟩ := (Characters.mem_translates_char irr.semisimple).1 m
  rw [twisted_entry irr] at t
  have ker := (irr.2 (toLin' A).ker fun y v (e : A *ᵥ v = 0) => show A *ᵥ _ = 0 by rw [mulVec_mulVec, t, ← mulVec_mulVec, e, mulVec_zero]).resolve_right
    fun e => ne (by simp [show A = 0 by simpa using e])
  obtain ⟨A, rfl⟩ := (mulVec_injective_iff_isUnit (A := A)).1 (LinearMap.ker_eq_bot.1 ker)
  have e (y) := (Units.eq_mul_inv_iff_mul_eq A).2 (t y).symm
  refine ⟨(char_conjHom (mem_conj g) ρ).symm.trans (char_eq (fun _ => char_of_notMem _) fun y => ?_), fun y m t => ?_⟩
  · rw [Function.comp, e, trace_units_conj, char_coe]
  obtain ⟨B, rfl : y = entry ρ B⟩ := (Characters.mem_translates_char irr.semisimple).1 m
  obtain ⟨c, e⟩ := exists_scalar irr (A := A⁻¹.1 * B) fun y => by
    simp only [commute_iff_eq, mul_assoc, (twisted_entry irr).1 t, e, Units.inv_mul_cancel_left]
  exact ⟨c, by simp [(Units.inv_mul_eq_iff_eq_mul A).1 e]⟩

theorem Twisted.mem_span (t : Twisted N g x) (h : IsChar N f) (m : x ∈ translates N f) :
    x ∈ Submodule.span ℂ {x | ∃ u ∈ pieces N f, x ∈ translates N u ∧ Twisted N g x} := by
  choose n ρ irr eq using fun u : parts N f => isIrr_of_mem (mem_parts.1 u.2)
  obtain ⟨y, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun u : parts N f => translates N u.1) x).1
    (by simpa [iSup_subtype, Characters.translates_eq h le_rfl] using m)
  choose A e using fun u => (Characters.mem_translates_char (x := (y u).1) (irr u).semisimple).1 (by rw [eq]; exact (y u).2)
  replace e (u) : y u = entry (ρ u) (A u) := e u
  refine sum_mem fun u _ => Submodule.subset_span ⟨u, mem_parts.1 u.2, (y u).2, ?_⟩
  rw [e, twisted_entry (irr u)]
  intro z
  let B (u) := A u * ρ u z - ρ u (conjHom (mem_conj g) z) * A u
  have zero : ∑ u, traceLinearMap _ ℂ ℂ ∘ₗ .mulRight ℂ (B u) ∘ₗ LinearMap.proj (φ := fun u => Matrix (Fin (n u)) (Fin (n u)) ℂ) u = 0 :=
    LinearMap.ext_on_range (span_pi irr (by simp [eq])) fun σ => by
      have := sub_eq_zero.2 (t z z.2 σ)
      simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, e, ← entry_twist, entry_coe] at this
      simpa [B] using this
  classical
  refine sub_eq_zero.1 (ext_iff_trace_mul_left.2 fun M => ?_)
  have := congr($zero (Pi.single u M))
  rw [LinearMap.sum_apply, Fintype.sum_eq_single u (by simp +contextual)] at this
  simpa using this

omit normal in
theorem unit_congr {G' : Type} [Group G'] {N' : Subgroup G'} {σ τ} (h : σ ∈ N ↔ τ ∈ N') : (unit N σ : ℂ) = unit N' τ := by
  by_cases m : τ ∈ N' <;> simp [m, h]

theorem twisted_coset (h : N ≤ conjugationStabilizer₂ x) (g) : Twisted N g (unit N * fun σ => x (σ * g⁻¹)) := fun y i σ => by
  simp only [Pi.mul_apply, unit_congr (N.mul_mem_cancel_left i), unit_congr (N.mul_mem_cancel_right ((mem_conj g y).1 i))]
  simp [mul_assoc, h i _]

theorem mem_of_cosets [N.FiniteIndex] {H} {V : Submodule ℂ (G → ℂ)} (le : N ≤ H) (c : IsChar N f) (m : x ∈ translates H f) (cls : x ∈ classes ℂ H)
    (h : ∀ g ∈ H, ∀ u ∈ pieces N f, ∀ y ∈ translates N u, Twisted N g y → (fun σ => y (σ * g)) ∈ V) : x ∈ V := by
  have coset (g) (i : g ∈ H) := (Submodule.span_le (p := V.comap (.funLeft ℂ ℂ (· * g)))).2 (by exact fun y ⟨u, a, b, t⟩ => h g i u a y b t) <|
    (twisted_coset (fun y m => cls.2 y (le m)) g).mem_span c (unit_mul_mem (fun _ => c.eq_zero) (translate_mem_of_mem m (inv_mem i)))
  convert V.sum_mem (t := reps N H) fun g i => coset g⁻¹ (inv_mem (mem_of_mem_reps i)) using 1
  ext σ
  simp only [Finset.sum_apply, LinearMap.funLeft_apply, Pi.mul_apply, inv_inv, inv_mul_cancel_right]
  by_cases i : σ ∈ H; swap
  · simp [cls.1 σ i]
  obtain ⟨g, ⟨a, b⟩, one⟩ := existsUnique_reps (relIndex_ne_zero N _) i
  rw [Finset.sum_eq_single_of_mem g a fun y j ne => by rw [unit_of_notMem fun m => ne (one y ⟨j, normal.mem_comm m⟩), zero_mul],
    unit_of_mem (normal.mem_comm b), one_mul]

end GaussianFoundations.SlidingFunctions.Packets
