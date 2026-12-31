import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Statement
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentSupports
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily

open Matrix SymmetricPowerDeduction.Loc WeilDeligneTheory WeilDeligneTheory.P FontaineMazurTheory.Character

namespace FontaineMazurTheory.Automorphy.CMFields

variable {x : Pt} {n : ℕ}

private theorem mem_span_image {Γ A : Type} [Group Γ] [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (ρ : Γ →* A) {s : Set Γ} {f g : Γ}
    (stable : ∀ h ∈ s, f * h ∈ s) (mem : f * g ∈ s) : ρ g ∈ Submodule.span ℂ (ρ '' s) := by
  have inj : Function.Injective (LinearMap.mulLeft ℂ (ρ f)) := ((Group.isUnit f).map ρ).mul_right_injective
  have eq : (Submodule.span ℂ (ρ '' s)).map (LinearMap.mulLeft ℂ (ρ f)) = Submodule.span ℂ (ρ '' s) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.map_span_le ..).2 <| Set.forall_mem_image.2 fun h k =>
      Submodule.subset_span ⟨_, stable h k, map_mul ..⟩) (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  obtain ⟨a, ha, e⟩ := eq.ge (Submodule.subset_span ⟨_, mem, map_mul ..⟩)
  exact inj e ▸ ha

theorem parameterTrace_eq_of_deg_neg {φ ψ : Par x} (h : ∀ g : x.W, deg x.k x.P g < 0 → chP x φ g = chP x ψ g) : chP x φ = chP x ψ := by
  have := x.max
  obtain ⟨ρ, -, e⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar φ
  obtain ⟨ρ', -, e'⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar ψ
  obtain ⟨mem, one, -⟩ := weil.phi x
  simp only [e, e', ch, subgroupExtendByZero_coe] at h ⊢
  congr 1; funext g
  obtain ⟨f, hf⟩ : ∃ f : x.W, ∀ k : x.W, deg x.k x.P (f * k : x.W) = deg x.k x.P k - (|deg x.k x.P g| + 1) :=
    ⟨⟨_, zpow_mem mem (|deg x.k x.P g| + 1)⟩, fun k => by rw [Subgroup.coe_mul, weil.mul x _ (zpow_mem mem _) _ k.2, deg_zpow mem, one]; ring⟩
  exact LinearMap.eqOn_span (f := traceLinearMap _ ℂ ℂ ∘ₗ .fst ..) (g := traceLinearMap _ ℂ ℂ ∘ₗ .snd ..) (Set.forall_mem_image.2 h)
    (mem_span_image (ρ.prod ρ') (s := {g : x.W | deg x.k x.P g < 0}) (f := f) (g := g)
      (fun k (neg : deg x.k x.P k < 0) => (hf k).trans_lt (by linarith [abs_nonneg (deg x.k x.P g)])) ((hf g).trans_lt (by linarith [le_abs_self (deg x.k x.P g)])))

private theorem parameterTrace_shift (s : ℝ) (φ : Multiset (IrrF x × ℝ)) (g : CharactersWithLocalConditions.G) : chP x (shift (l := locOf x) s φ) g = chP x φ g * nrm x.k x.P s g := by
  change ((φ.map fun a => (a.1, a.2 + s)).map fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2).sum g = (φ.map fun a => a.1.1.1 * seg x a.1.2 a.2).sum g * _
  induction φ using Multiset.induction with
  | empty => simp
  | cons a φ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Pi.mul_apply, seg_eq weil, Complex.ofReal_add, nrm_add weil]
    ring

section

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A N : Module.End ℂ V} {U : Submodule ℂ V} {ν : ℂ}

private theorem exists_eigenvalues (stable : ∀ v ∈ U, A v ∈ U) :
    ∃ Z : Multiset ℂ, (∀ k, tO (A ^ k) U = (Z.map (· ^ k)).sum) ∧ ∀ μ ∈ Z, ∃ v ∈ U, v ≠ 0 ∧ A v = μ • v := by
  obtain ⟨Z, det, trace⟩ := tri _ U (A.restrict stable) rfl
  refine ⟨Z, fun k => by rw [← trace, Module.End.pow_restrict, tO, dif_pos], fun μ mem => ?_⟩
  obtain ⟨v, zero, ne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1
    ((det 1 μ).trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨μ, mem, by simp⟩))))
  rw [one_smul] at zero
  exact ⟨v, v.2, by simpa using ne, (sub_eq_zero.1 (congrArg Subtype.val zero)).symm⟩

private theorem trace_ker_succ (h : A * N = ν • (N * A)) (ne : ν ≠ 0) (j : ℕ) :
    tO A (LinearMap.ker (N ^ (j + 1))) = tO A (LinearMap.ker (N ^ j)) + ν⁻¹ ^ j * (tO A (KerInfRangePow₂ N (j + 1)) + P.pr A N j) := by
  rw [traceOn_eq_ker_add_inv_mul_map (rel_pow h j) (pow_ne_zero j ne) (st_ker h ne (j + 1)), P.pr, add_sub_cancel, inv_pow, pow_succ', Module.End.mul_eq_comp,
    inf_eq_left.2 (LinearMap.ker_le_ker_comp ..), LinearMap.ker_comp, Submodule.map_comap_eq, KerInfRangePow₂, inf_comm]

end

private theorem exists_large (a : BoundedIrreducibleWeilCharacter x.k x.P) (g : x.W) :
    ∃ Z : Multiset ℂ, (∀ k : ℕ, a.1 (g ^ k : x.W) = (Z.map (· ^ k)).sum) ∧ ∃ μ ∈ Z, 1 ≤ ‖μ‖ := by
  obtain ⟨C, bound⟩ := AutomorphicRepresentationsGL.Wf.irr_bd a
  obtain ⟨n, ρ, -, ⟨pos, -⟩, -, e⟩ := a.2
  obtain ⟨μ, mem⟩ := Multiset.exists_mem_of_ne_zero (s := (ρ g).charpoly.roots) fun k => by simpa [k, pos.ne'] using Linear.trace_pow (ρ g) 0
  have ne : μ ≠ 0 := fun k => spectrum.zero_notMem ℂ ((Group.isUnit g).map ρ)
    (k ▸ mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots mem))
  refine ⟨_, fun k => by rw [e, ch, subgroupExtendByZero_coe, map_pow, Linear.trace_pow], μ, mem, (inv_le_one₀ (norm_pos_iff.2 ne)).1 ?_⟩
  rw [← norm_inv]
  refine AutomorphicRepresentationsGL.Wf.sums_bd (C := C) one_pos (fun k => ?_) (Multiset.mem_map_of_mem (·⁻¹) mem)
  have le := bound (g⁻¹ ^ k : x.W)
  rw [e, ch, subgroupExtendByZero_coe, map_pow, Linear.trace_inv_pow (A := ρ g) (by simp [← map_mul])] at le
  simpa using le

private theorem exists_eigenvector (V : WeilDeligneRep₂ x.k x.P ℂ n) {j : ℕ} {c} (mem : c ∈ dec x.k x.P (V.prim j)) (g : x.W) :
    ∃ (α : ℂ) (y : Fin n → ℂ), y ≠ 0 ∧ V.ρ g *ᵥ y = α • y ∧ V.N ^ (j + 1) *ᵥ y = 0 ∧ ‖nrm x.k x.P (-j + c.2) g‖ ≤ ‖α‖ := by
  have := x.max
  have power (s : ℂ) (k : ℕ) : nrm x.k x.P s (g ^ k : x.W) = nrm x.k x.P s g ^ k := by
    rw [Subgroup.coe_pow, ← zpow_natCast, nrm, deg_zpow g.2, nrm, ← Complex.cpow_nat_mul]; simp [mul_assoc]
  obtain ⟨Z₀, e₀, -⟩ := exists_eigenvalues (st_ker (rel V g) (nu_ne ℂ x _) j)
  obtain ⟨Z₁, e₁, vector⟩ := exists_eigenvalues (st_ker (rel V g) (nu_ne ℂ x _) (j + 1))
  obtain ⟨Z₂, e₂, -⟩ := exists_eigenvalues (stable_kerInfRangePow (rel V g) (nu_ne ℂ x _) (j + 1))
  choose Y sums μ hμ large using fun a => exists_large a g
  have eq : Z₁ = Z₀ + (Z₂ + (dec x.k x.P (V.prim j)).bind fun c => (Y c.1).map (· * nrm x.k x.P c.2 g)).map (nrm x.k x.P (-j) g * ·) := by
    refine Linear.eq_of_powerSums fun k => ?_
    have e := trace_ker_succ (rel V (g ^ k)) (nu_ne ℂ x _) j
    rw [← prim_eq, ← nrm_neg, map_pow, L_pow, e₀, e₁, e₂, ← (isSmoothCharacterBounded_prim V j).choose_spec.dec weil, Pi.multiset_sum_apply] at e
    rw [e, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
      Multiset.sum_map_mul_right, Pi.mul_apply, power, sums]
  subst eq
  obtain ⟨y, zero, ne, e⟩ := vector _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr
    (Multiset.mem_bind.2 ⟨c, mem, Multiset.mem_map_of_mem _ (hμ _)⟩))))))
  rw [← L_pow] at zero
  refine ⟨_, y, ne, e, zero, ?_⟩
  simp only [nrm_add weil, Pi.mul_apply, norm_mul]
  grw [← large, one_mul]

private theorem tempered_of_sup_eq {l : SymmetricPowerDeduction.Loc} {φ ψ : l.Par} (pos : ∀ a, 0 < l.len a) (tempered : IsTemperedParameter₂ φ) (eq : sup ψ = sup φ)
    (nonneg : ∀ a ∈ ψ, 0 ≤ a.2) : IsTemperedParameter₂ ψ := fun a mem => by
  have segment (m : ℕ) (s t : ℝ) : ((Multiset.range m).map fun j : ℕ => s + (t - j)).sum = m * (s + (t - (m - 1) / 2)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Multiset.range_succ, Multiset.map_cons, Multiset.sum_cons, ih]; push_cast; ring
  have sum := congrArg (fun φ : l.Par => (φ.map (·.2)).sum) eq
  simp only [sup, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, segment, sub_self, add_zero] at sum
  exact (mul_eq_zero.1 (Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (Multiset.forall_mem_map_iff.2 fun a k => mul_nonneg (l.len a.1).cast_nonneg (nonneg a k))
    (sum.trans (Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun a k => by simp [tempered a k]))) _ (Multiset.mem_map_of_mem _ mem))).resolve_left
      (mod_cast (pos _).ne')

theorem shift_par_eq (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) {φ : WeilDeligneTheory.Par x} (tempered : IsTemperedParameter₂ φ) (w : ℕ)
    (trace : ∀ g : x.W, WeilDeligneTheory.deg x.k x.P g < 0 → WeilDeligneTheory.chP x φ g = (V.ρ g).trace * WeilDeligneTheory.nrm x.k x.P (w / 2) g)
    (bound : ∃ g : x.W, WeilDeligneTheory.deg x.k x.P g < 0 ∧ ∀ (k : ℕ) (α : ℂ) y, y ≠ 0 → V.ρ g *ᵥ y = α • y → V.N ^ (k + 1) *ᵥ y = 0 →
      ‖α‖ ^ 2 ≤ ((x.q : ℝ) ^ (-WeilDeligneTheory.deg x.k x.P g)) ^ (w + k)) : shift (l := WeilDeligneTheory.locOf x) (w / 2) V.par = φ := by
  have eq : sup (shift (l := locOf x) (w / 2) V.par) = sup φ := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq ..).1 <| parameterTrace_eq_of_deg_neg fun g neg => by
    rw [parameterTrace_shift, character_par, trace g neg, ch, subgroupExtendByZero_coe]; simp
  have small {φ : Par x} (h : IsTemperedParameter₂ φ) : SymmetricPowerDeduction.Loc.Small φ := fun a mem => by simp [h a mem]
  refine TotallyRealFunctoriality.sup_inj (l := locOf x) (fun a b h k => Prod.ext (Prod.mk.inj h).1 (Nat.succ_injective k)) (fun _ => Nat.succ_pos _) _ _ _ rfl
    (small (tempered_of_sup_eq (fun _ => Nat.succ_pos _) tempered eq (Multiset.forall_mem_map_iff.2 fun a mem => ?_))) (small tempered) eq
  obtain ⟨j, -, mem⟩ := Multiset.mem_sum.1 mem
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 mem
  obtain ⟨g, neg, bound⟩ := bound
  obtain ⟨α, y, ne, eigen, zero, large⟩ := exists_eigenvector V hc g
  have le := (pow_le_pow_left₀ (norm_nonneg _) large 2).trans (bound j α y ne eigen zero)
  rw [norm_nrm weil, ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity),
    Real.rpow_le_rpow_left_iff (mod_cast (weil.phi x).2.2.1)] at le
  have neg : (deg x.k x.P g : ℝ) < 0 := mod_cast neg
  simp at le
  change 0 ≤ c.2 - j / 2 + w / 2
  nlinarith

theorem isParameterOf_of_bound {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) n) {φ : Par x} (tempered : IsTemperedParameter₂ φ)
    (w : ℕ) (trace : ∀ g : x.W, deg x.k x.P g < 0 → chP x φ g = σ (V.ρ g).trace * nrm x.k x.P (w / 2) g)
    (bound : ∃ g : x.W, deg x.k x.P g < 0 ∧ ∀ (k : ℕ) (α : PadicAlgCl ℓ) y, y ≠ 0 → V.ρ g *ᵥ y = α • y → V.N ^ (k + 1) *ᵥ y = 0 →
      ‖σ α‖ ^ 2 ≤ ((x.q : ℝ) ^ (-deg x.k x.P g)) ^ (w + k)) : IsParameterOf σ.toRingHom w φ V := by
  refine shift_par_eq _ tempered w (fun g neg => by rw [trace g neg, AddMonoidHom.map_trace]; rfl)
    (bound.imp fun g h => ⟨h.1, fun k α y ne eigen zero => ?_⟩)
  obtain ⟨α, rfl⟩ := σ.surjective α
  obtain ⟨y, rfl⟩ := σ.surjective.comp_left y
  refine h.2 k α y (fun e => ne (by simp [e])) (funext fun i => σ.injective ?_) (funext fun i => σ.injective ?_)
  · exact (σ.toRingHom.map_mulVec ..).trans ((congrFun eigen i).trans (map_mul σ ..).symm)
  · refine (σ.toRingHom.map_mulVec ..).trans (.trans ?_ ((congrFun zero i).trans (map_zero σ).symm))
    rw [Matrix.map_pow]; rfl

end FontaineMazurTheory.Automorphy.CMFields
