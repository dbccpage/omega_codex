import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.HilbertSchmidtNorm
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.ActionModulo
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Pairs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Gluing TensorProduct Theta

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι κ O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Ring O] [Algebra ℤ_[ℓ] O]

def co (T : GL ι ℤ_[ℓ]) : Matrix ι ι O →ₗ[ℤ_[ℓ]] TensorLinearMaps ℓ ι ι O :=
  ∑ j, ∑ k, LinearMap.smulRightₗ (contract ℤ_[ℓ] (T⁻¹.val k)) ∘ₗ mk ℤ_[ℓ] _ O (T.val.col j) ∘ₗ entryLinearMap ℤ_[ℓ] O j k

theorem co_apply (T : GL ι ℤ_[ℓ]) (x : Matrix ι ι O) (t) :
    co T x (t ⊗ₜ 1) = ∑ j, ∑ k, (T⁻¹.val *ᵥ t) k • T.val.col j ⊗ₜ[ℤ_[ℓ]] x j k := by
  simp only [co, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply, contract_tmul,
    smul_eq_mul, mul_one]
  rfl

theorem co_col (T : GL ι ℤ_[ℓ]) (x : Matrix ι ι O) (k) : co T x (T.val.col k ⊗ₜ 1) = ∑ j, T.val.col j ⊗ₜ x j k := by
  rw [co_apply, ← mulVec_single_one T.val k, mulVec_mulVec, T.inv_mul, one_mulVec]
  simp [Pi.single_apply]

theorem entry_co (T : GL ι ℤ_[ℓ]) (x : Matrix ι ι O) (μ) : entry (co T x) μ = T.val * x.map μ * T⁻¹.val := by
  ext a b
  simp only [entry, of_apply, co_apply, map_sum, map_smul, contract_tmul, mulVec_single_one, single_one_dotProduct, Matrix.mul_apply,
    Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)

def unitCo (u : Matrix ι ι ℤ_[ℓ]) : TensorLinearMaps ℓ ι ι O := (LinearMap.toSpanSingleton ℤ_[ℓ] O 1).lTensor _ ∘ₗ onTate ℤ_[ℓ] u

theorem entry_unitCo (u : Matrix ι ι ℤ_[ℓ]) (μ : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : entry (unitCo u) μ = μ 1 • u := by
  ext; simp [entry, unitCo, mul_comm]

theorem map_sandwich (μ : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (g : Matrix κ ι ℤ) (c : Matrix ι ι O) (f : Matrix ι κ ℤ) :
    (intMat O g * c * intMat O f).map μ = intMat ℤ_[ℓ] g * c.map μ * intMat ℤ_[ℓ] f := by
  ext; simp only [map_apply, Matrix.mul_apply, ← zsmul_eq_mul, ← zsmul_eq_mul', map_sum, map_zsmul]

theorem acts_smul {T : Traced ℓ O} {n B} {c : Matrix ι ι O} {ε : κ → _} {d : ℤ} (pos : 0 < d) :
    T.Acts n B c ε → T.Acts n (d * B) (d • c) ε := by
  have app (a) : T.app (d • c) a = d • T.app c a := by ext; simp only [Traced.app, map_apply, Matrix.smul_apply, mul_smul_comm, map_zsmul]
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast pos
  rintro ⟨⟨m, a, b, one, mul⟩, ⟨m', z, a', b', tr⟩, m'', r, x, y, a'', b'', e, sp⟩
  refine ⟨⟨d * m, by positivity, by push_cast; gcongr, ?_, fun s t => ?_⟩, ⟨d * m', z, by positivity, by push_cast; gcongr, fun s => ?_⟩,
    m'', r, x, y, a'', b''.trans (le_mul_of_one_le_left (le_trans (by positivity) b) d1), e, fun u => ?_⟩
  · simpa only [app, smul_sub, mul_smul] using zsmul_mem one d
  · simpa only [app, smul_sub, mul_smul, smul_mul_assoc, mul_smul_comm, smul_comm m d] using zsmul_mem (zsmul_mem (mul s t) d) d
  · simpa only [app, smul_sub, mul_smul, trace_smul] using zsmul_mem (tr s) d
  · simpa only [app, smul_mul_assoc, mul_smul_comm] using sp (d • d • u)

variable [Module.Free ℤ_[ℓ] O]

theorem ext_entry {c c' : TensorLinearMaps ℓ ι κ O} (H : ∀ μ, entry c μ = entry c' μ) : c = c' := by
  ext k
  change c (Pi.single k 1 ⊗ₜ 1) = c' (Pi.single k 1 ⊗ₜ 1)
  rw [← sum_contract O (c _), ← sum_contract O (c' _)]
  exact Finset.sum_congr rfl fun j _ => congrArg _ ((Module.Free.chooseBasis ℤ_[ℓ] O).ext_elem fun b =>
    congrFun₂ (H ((Module.Free.chooseBasis ℤ_[ℓ] O).coord b)) j k)

theorem twist_co (G T : GL ι ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] O) (x) : twist G r (co T x) = co (G * T) (x.map r) :=
  ext_entry fun μ => by
    simp only [twist, entry_lTensor, entry_sandwich, entry_co, _root_.mul_inv_rev, Units.val_mul, mul_assoc]; rfl

theorem twist_unitCo (G : GL ι ℤ_[ℓ]) {r : Module.End ℤ_[ℓ] O} (one : r 1 = 1) (u) :
    twist G r (unitCo u) = unitCo (G.val * u * G⁻¹.val) := ext_entry fun μ => by
  simp only [twist, entry_lTensor, entry_sandwich, entry_unitCo, LinearMap.comp_apply, one, mul_smul_comm, smul_mul_assoc]

theorem acts_co {T : Traced ℓ O} {n B} {c : Matrix ι ι O} {ε : κ → _} (H : T.Acts n B c ε) (G : GL ι ℤ_[ℓ]) :
    ∃ c', T.Acts n B c' (fun k => G.val * ε k * G⁻¹.val) ∧ ∀ μ, entry (co G c) μ = c'.map μ := by
  obtain ⟨c', e⟩ : ∃ c' : Matrix ι ι O, ∀ μ, entry (co G c) μ = c'.map μ :=
    ⟨.of fun j k => contract O (Pi.single j 1) (co G c (Pi.single k 1 ⊗ₜ 1)), fun _ => rfl⟩
  refine ⟨c', H.conj G.isUnit (fun a => ?_) fun k => by simp only [Units.inv_mul_cancel_right, sub_self, zero_mem], e⟩
  rw [show T.app c' a = G.val * T.app c a * G⁻¹.val from (e (T.tr ∘ₗ .mulLeft _ a)).symm.trans (entry_co ..)]
  simp only [Units.inv_mul_cancel_right, sub_self, zero_mem]

theorem exists_plain {h c₀} (w : Weil h c₀) :
    ∃ G : Subgroup GalQ, IsOpen (G : Set GalQ) ∧ G.index ≤ (2 * h).factorial ∧ ∀ σ ∈ G, Plain w.P σ := by
  refine ⟨(MulAction.toPermHom GalQ (w.P.rootSet Qbar)).ker, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, ?_, fun σ e a root => ?_⟩
  · exact (eventually_fixed (Subtype.val : w.P.rootSet Qbar → _)).mono fun σ e => Equiv.ext fun a => Subtype.ext (congrFun e a)
  · rw [Subgroup.index_ker]
    refine (Subgroup.card_le_card_group _).trans ?_
    rw [Nat.card_perm]
    exact Nat.factorial_le ((w.P.ncard_rootSet_le Qbar).trans w.degree.le)
  · exact congrArg Subtype.val (Equiv.congr_fun e ⟨a, w.ordinary.monic.mem_rootSet.2 root⟩)

end ShtukaTheory.Abelian.Order.Lifts
