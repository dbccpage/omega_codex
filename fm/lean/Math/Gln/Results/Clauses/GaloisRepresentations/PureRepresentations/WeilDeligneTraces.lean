import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PureExtension
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwist
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure

set_option autoImplicit false

open Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties.Extension

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

section

variable {k n : Type} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] {Φ N : Matrix n n k} {Q : ℕ} {w : ℤ} {α : k} {y : n → k}

omit [IsAlgClosed k] in
theorem mem_part {S : Set k} (mem : α ∈ S) (eigen : Φ *ᵥ y = α • y) : y ∈ part Φ S :=
  Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem mem (ReciprocityAllWeights.WeightMonodromy₂.mem_iff.2 ⟨1, by
    rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec, eigen, sub_self]⟩))

theorem exists_weight (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w) (ne : y ≠ 0) (eigen : Φ *ᵥ y = α • y) :
    ∃ i : ℤ, ∀ e : k →+* ℂ, ‖e α‖ ^ 2 = (Q : ℝ) ^ (w + i) := by
  by_contra no
  have top : part Φ (⋃ i : ℤ, {β : k | ∀ e : k →+* ℂ, ‖e β‖ ^ 2 = (Q : ℝ) ^ (w + i)}) = ⊤ := (part_iUnion _).trans h.1
  have d : Disjoint ({α} : Set k) (⋃ i : ℤ, {β : k | ∀ e : k →+* ℂ, ‖e β‖ ^ 2 = (Q : ℝ) ^ (w + i)}) :=
    Set.disjoint_singleton_left.2 fun m => no (Set.mem_iUnion.1 m)
  have bot := part_inf (A := Φ) d
  rw [top, inf_top_eq] at bot
  exact ne ((Submodule.eq_bot_iff _).1 bot y (mem_part (Set.mem_singleton α) eigen))

theorem weight_le (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w) (one : 1 ≤ Q) (e : k →+* ℂ) {j : ℕ} (ne : y ≠ 0) (eigen : Φ *ᵥ y = α • y) (kills : N ^ (j + 1) *ᵥ y = 0) :
    ‖e α‖ ^ 2 ≤ (Q : ℝ) ^ (w + j) := by
  obtain ⟨i, hi⟩ := exists_weight h ne eigen
  rcases le_or_gt i j with le | lt
  · rw [hi e]
    exact zpow_le_zpow_right₀ (by exact_mod_cast one) (by omega)
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = (c + (j + 1) : ℕ) := ⟨(i - (j + 1)).toNat, by omega⟩
  refine absurd ((h.2 (c + (j + 1))).injOn (mem_part (S := {β : k | ∀ e : k →+* ℂ, ‖e β‖ ^ 2 = (Q : ℝ) ^ (w + (c + (j + 1) : ℕ))}) hi eigen) (zero_mem _) ?_) ne
  rw [pow_add, ← mulVec_mulVec, kills, mulVec_zero, mulVec_zero]

theorem weight_eq [Nonempty n] (h : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w) (one : 1 < Q) (e : k →+* ℂ) {u : ℤ}
    (all : ∀ β, Φ.charpoly.IsRoot β → ‖e β‖ ^ 2 = (Q : ℝ) ^ u) : u = w := by
  have bot (m : ℤ) (ne : m ≠ u) : ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q m = ⊥ := by
    refine (part_inter_roots (A := Φ) (S := {β : k | ∀ e : k →+* ℂ, ‖e β‖ ^ 2 = (Q : ℝ) ^ m})).trans (iSup₂_eq_bot.2 fun β hβ => absurd ?_ ne)
    exact zpow_right_injective₀ (by positivity) (by exact_mod_cast one.ne') ((hβ.1 e).symm.trans (all β hβ.2))
  by_contra ne
  have zero : ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q u = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, u = w - c := ⟨(w - u).toNat, by omega⟩
      obtain ⟨z, hz, rfl⟩ := (h.2 c).surjOn hy
      rw [(Submodule.eq_bot_iff _).1 (bot (w + c) (by omega)) z hz, mulVec_zero]
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, u = w + c := ⟨(u - w).toNat, by omega⟩
      refine (h.2 c).injOn hy (zero_mem _) ?_
      rw [(Submodule.eq_bot_iff _).1 (bot (w - c) (by omega)) _ ((h.2 c).mapsTo hy), mulVec_zero]
  have all (m : ℤ) : ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q m = ⊥ := (eq_or_ne m u).elim (fun e => e ▸ zero) (bot m)
  have top := h.1
  simp only [all, iSup_bot] at top
  exact bot_ne_top top

end

theorem chP_shift (x : WeilDeligneTheory.Pt) (s : ℝ) (φ : WeilDeligneTheory.Par x) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.chP x (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s φ) g = WeilDeligneTheory.chP x φ g * WeilDeligneTheory.nrm x.k x.P s g := by
  have seg (j : ℕ) (t : ℝ) : WeilDeligneTheory.seg x j ((t + s : ℝ) : ℂ) = WeilDeligneTheory.seg x j t * WeilDeligneTheory.nrm x.k x.P s := by
    rw [WeilDeligneTheory.seg, WeilDeligneTheory.seg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← WeilDeligneTheory.nrm_add WeilDeligneTheory.weil x]
    congr 1
    push_cast
    ring
  have key : WeilDeligneTheory.chP x (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s φ) = WeilDeligneTheory.chP x φ * WeilDeligneTheory.nrm x.k x.P s := by
    rw [WeilDeligneTheory.chP, WeilDeligneTheory.chP, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
    exact (congrArg (a.1.1.1 * ·) (seg a.1.2 a.2)).trans (mul_assoc ..).symm
  exact congrFun key g

theorem chP_par_eq_trace {x : WeilDeligneTheory.Pt} {E : Type} [Field E] {r : ℕ} (σ : E →+* ℂ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) (g : x.W) :
    WeilDeligneTheory.chP x (V.map σ).par g = σ (V.ρ g).trace :=
  (congrFun (WeilDeligneTheory.P.character_par (V.map σ)) g).trans ((dif_pos g.2).trans (AddMonoidHom.map_trace σ (V.ρ g)).symm)

theorem st_par : St_par := by
  intro x ℓ _ σ r U V V' w m u sum twist pure temp trace
  have real : (u : ℝ) = w + 2 * m := by exact_mod_cast sum
  have par := (twist.map σ.toRingHom).par'
  obtain ⟨mem, deg, one, size⟩ := WeilDeligneTheory.weil.phi x
  have key : SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (u / 2) (V'.map σ.toRingHom).par = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (w / 2) (U.map σ.toRingHom).par := by
    refine FontaineMazurTheory.Automorphy.CMFields.isParameterOf_of_bound σ V' (fun a ha => ?_) u (fun g neg => ?_) ⟨⟨_, mem⟩, deg.trans_lt (by decide), fun j α y ne eigen kills => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      change b.2 + (w : ℝ) / 2 = 0
      rw [temp b hb]
      ring
    · have a : σ (V'.ρ g).trace = σ (V.ρ g).trace * WeilDeligneTheory.nrm x.k x.P ((-(m : ℤ) : ℝ) : ℂ) g :=
        (chP_par_eq_trace σ.toRingHom V' g).symm.trans ((congrArg (WeilDeligneTheory.chP x · g) par).trans ((chP_shift x _ _ g).trans
          (congrArg (· * _) (chP_par_eq_trace σ.toRingHom V g))))
      have b : WeilDeligneTheory.nrm x.k x.P (((w : ℝ) / 2 : ℝ) : ℂ) g = WeilDeligneTheory.nrm x.k x.P ((-(m : ℤ) : ℝ) : ℂ) g * WeilDeligneTheory.nrm x.k x.P ((u : ℂ) / 2) g := by
        refine .trans (congrArg (WeilDeligneTheory.nrm x.k x.P · g) ?_) (congrFun (WeilDeligneTheory.nrm_add WeilDeligneTheory.weil x _ _) g)
        rw [show (u : ℂ) = w + 2 * m by exact_mod_cast sum]
        push_cast
        ring
      refine (chP_shift x _ _ g).trans ((congrArg (· * _) (chP_par_eq_trace σ.toRingHom U g)).trans ?_)
      rw [a, b, trace g neg, mul_assoc]
      rfl
    · have a := weight_le (pure ⟨_, mem⟩ deg) (size ▸ one.le) σ.toRingHom ne eigen kills
      refine a.trans_eq ?_
      change _ = ((x.q : ℝ) ^ (-WeilDeligneTheory.deg x.k x.P (WeilDeligneTheory.Phi x.k x.P))) ^ (u + j)
      rw [deg, neg_neg, zpow_one, size, ← zpow_natCast, Nat.cast_add]
  have back := congrArg (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (-(w / 2))) key
  have zero {a b : ℝ} (h : a + b = 0) (φ : WeilDeligneTheory.Par x) : SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) a (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) b φ) = φ :=
    (ReciprocityAllWeights.LocalGlobalCompatibility.shift_shift a b φ).trans (h ▸ ReciprocityAllWeights.LocalGlobalCompatibility.shift_zero φ)
  refine .trans (.symm ?_) (back.trans (zero (neg_add_cancel _) _))
  refine (ReciprocityAllWeights.LocalGlobalCompatibility.shift_shift _ _ _).trans ((congrArg (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) _) par).trans (zero ?_ _))
  rw [real]
  push_cast
  ring

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
