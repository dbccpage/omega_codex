import Gln.Results.Clauses.AutomorphicForms.Transfer.IntermediateStatements
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob twI cf)
open BaseChangeAndInduction (ipI twistOrbitSum)
open Lift.UnitaryBrauerNesbitt
namespace Desc

theorem eigenframe {G : Type} [Group G] {n : ℕ} (hn : 0 < n) (ρ : G →* LocalLanglandsTheory.Mat n) (u : IsUnitaryMatrixRep ρ) (χ : G →* ℂˣ) (hχ : ∀ g, ‖(χ g : ℂ)‖ = 1) (z : ∀ g, χ g ≠ 1 → (ρ g).trace = 0) :
    ∃ (a b : ℕ) (X : Matrix (Fin n) (Fin a) ℂ) (W : Matrix (Fin n) (Fin b) ℂ), 0 < a ∧ Xᴴ * X = 1 ∧ Wᴴ * W = 1 ∧ X * Xᴴ + W * Wᴴ = 1 ∧
      (∀ g, χ g = 1 → X * (Xᴴ * (ρ g * X)) = ρ g * X ∧ W * (Wᴴ * (ρ g * W)) = ρ g * W) ∧
      ∀ (T : Type) [Fintype T] (y : T → G), (∀ s t, χ ((y s)⁻¹ * y t) = 1 → s = t) → Fintype.card T * a ≤ n := by
  obtain ⟨ρ', e⟩ : ∃ ρ' : G →* LocalLanglandsTheory.Mat n, ∀ g, ρ' g = (χ g : ℂ) • ρ g :=
    ⟨⟨⟨fun g => (χ g : ℂ) • ρ g, by simp⟩, fun g h => by simp only [map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]⟩, fun _ => rfl⟩
  obtain ⟨A, a1, a2⟩ := main n ρ' ρ (fun g => by
      rw [e, e, conjTranspose_smul, u, map_inv χ, Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hχ g)]
      rfl) u (funext fun g => by
      show (ρ' g).trace = (ρ g).trace
      rw [e, trace_smul]
      by_cases c : χ g = 1
      · rw [c, Units.val_one, one_smul]
      · rw [z g c, smul_zero])
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := (LinearMap.ker (A - l • 1).mulVecLin).comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  have hm (y : Fin n → ℂ) : WithLp.toLp 2 y ∈ V ↔ A *ᵥ y = l • y := by
    show (A - l • 1) *ᵥ y = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have pos : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, (hm v).2 hv.apply_eq_smul⟩, fun c => hv.2 (congrArg (fun y : V => y.1.ofLp) c)⟩
  obtain ⟨X, x, w2, w3, -⟩ := LocalLanglandsTheory.Reps.exists_frame V
  have AX : A * X = l • X := by
    rw [ext_iff_mulVec]
    intro c
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hm _).1 (w2 c)
  have key (g) : A * (ρ g * X) = ((χ g : ℂ) * l) • (ρ g * X) := by
    rw [← Matrix.mul_assoc, ← a2, Matrix.mul_assoc, AX, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have inv (g) (c : χ g = 1) : X * (Xᴴ * (ρ g * X)) = ρ g * X := by
    rw [ext_iff_mulVec]
    intro y
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine w3 (WithLp.toLp 2 ((ρ g * X) *ᵥ y)) ((hm _).2 ?_)
    rw [mulVec_mulVec, key, c, Units.val_one, one_mul, smul_mulVec]
  have k (g) : (star l * ((χ g : ℂ) * l)) • (Xᴴ * (ρ g * X)) = Xᴴ * (ρ g * X) := by
    have : (A * X)ᴴ * (A * (ρ g * X)) = Xᴴ * (ρ g * X) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, mul_eq_one_comm.1 a1, Matrix.one_mul]
    rwa [key, AX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  have orth (g) (c : χ g ≠ 1) : Xᴴ * (ρ g * X) = 0 := by
    have k1 := congrArg (· * (Xᴴ * (ρ g * X))) (k 1)
    simp only [map_one, Units.val_one, one_mul, Matrix.one_mul, x, Matrix.smul_mul] at k1
    have k2 := k g
    rw [mul_left_comm, mul_smul, k1, ← sub_eq_zero] at k2
    have : ((χ g : ℂ) - 1) • (Xᴴ * (ρ g * X)) = 0 := by rw [sub_smul, one_smul, k2]
    exact (smul_eq_zero.1 this).resolve_left fun j => c (Units.ext (sub_eq_zero.1 j))
  obtain ⟨b, W, w, -, o', s⟩ := compl x
  refine ⟨_, b, X, W, pos, x, w, s, fun g c => ⟨inv g c, ?_⟩, fun T _ y hy => ?_⟩
  · have : Wᴴ * (ρ g⁻¹ * X) = 0 := by rw [← inv _ (by rw [map_inv, c, inv_one]), ← Matrix.mul_assoc, o', Matrix.zero_mul]
    have := congrArg conjTranspose this
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, u, inv_inv, conjTranspose_zero, Matrix.mul_assoc] at this
    rw [← Matrix.mul_assoc, eq_sub_of_add_eq' s, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, this, Matrix.mul_zero, sub_zero]
  · let Y : Matrix (Fin n) (T × Fin (Module.finrank ℂ V)) ℂ := Matrix.of fun i p => (ρ (y p.1) * X) i p.2
    have : Yᴴ * Y = 1 := by
      ext ⟨s, i⟩ ⟨t, j⟩
      show ((ρ (y s) * X)ᴴ * (ρ (y t) * X)) i j = _
      rw [conjTranspose_mul, u, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ _), ← map_mul]
      by_cases c : s = t
      · subst c
        simp [x, one_apply]
      · rw [orth _ fun j => c (hy _ _ j), one_apply_ne fun j => c (congrArg Prod.fst j)]
        rfl
    have r := (rank_mul_le_right Yᴴ Y).trans (rank_le_card_height Y)
    rwa [this, rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at r

variable {D : Datum} {k : Fld} [NumberField k]

theorem exists_attached_nsmul (b : Base D) {A : Isob k} {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : IsAttachedParameter A D ρ) (m : ℕ) :
    ∃ (n' : ℕ) (r : D.Z → LocalLanglandsTheory.Mat n'), IsAttachedParameter ((m + 1) • A) D r ∧ ∀ g, D.H (inc k) g → (r g).trace = (m + 1) * (ρ g).trace := by
  induction m with
  | zero => exact ⟨n, ρ, by rwa [zero_add, one_nsmul], by simp⟩
  | succ m ih =>
    obtain ⟨n', r, hr, e⟩ := ih
    obtain ⟨t, ht, et⟩ := (b.reps k).add _ _ (fun g => (r g).trace) (fun g => (ρ g).trace) ⟨r, hr.2.1, fun _ _ => rfl⟩ ⟨ρ, h.2.1, fun _ _ => rfl⟩
    refine ⟨_, t, by rw [succ_nsmul]; exact (b.lawsA k).add _ _ _ r ρ t _ _ hr h ht et, fun g hg => ?_⟩
    rw [et g hg, Pi.add_apply, e g hg]
    push_cast
    ring

theorem tw_pow {n : ℕ} {π : Cusp k (Fin n)} {η : Hecke k} (h : π.tw η = π) (j : ℕ) : π.tw (η.pow j) = π := by
  induction j with
  | zero => exact AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one π fun x => by simp [Hecke.pow]
  | succ j ih =>
    have : η.pow (j + 1 : ℕ) = (η.pow j).mul η := Hecke.ext' fun x => by simp [Hecke.pow, Hecke.mul, _root_.zpow_add_one]
    rw [this, ← AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw, ih, h]

end Desc
open Desc

theorem exists_isInduction_iff_twist_eq (D : Datum) (H : TransferHypotheses D) (c : Cyclic) (k K : Fld) [NumberField k] [NumberField K] (d s σ η) (C : CycExt k K d s σ η) (τ : CF k) (u : τ.f.Unitary) :
    (∃ π : CF K, π.f.Unitary ∧ IsInduction C.le {π} {τ}) ↔ τ.f.tw η = τ.f := by
  have b := Pairs.base H.laws
  have cp := (localGlobal.2 D H.laws).1
  have uτ := Pairs.unit u
  obtain ⟨A', a, -⟩ := (H.bc k K C.le {τ}).1
  have uA' := (((H.bc k K C.le {τ}).2 A').2 a).2 uτ
  obtain ⟨c1, -, c3⟩ := c k K d s σ η C {τ} A' uτ a
  obtain ⟨j, hj, -⟩ := (c3 {τ} uτ rfl rfl).1 a
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨fun ⟨π, uπ, i⟩ => ?_, fun f => ?_⟩
  · have uh : BaseChangeAndInduction.UH η := fun x => Complex.norm_eq_one_of_pow_eq_one
      (by rw [← Units.val_pow_eq_pow_val, BaseChangeAndInduction.eta_val_pow C, Units.val_one]) m.succ_ne_zero
    have uX := ((b.chars b.prerequisites₃).1 k η {τ} uh uτ).2.1
    obtain ⟨j, hj, e⟩ : ∃ j : ℕ, j < m + 1 ∧ η = η.pow j := by
      rcases m with _ | m
      · exact ⟨0, hj.trans_le' j.zero_le, Hecke.ext' fun x => by simpa [Hecke.pow] using BaseChangeAndInduction.eta_val_pow C x⟩
      · exact ⟨1, by omega, Hecke.ext' fun x => by simp [Hecke.pow]⟩
    have a' := (c3 _ uX rfl rfl).2 ⟨j, hj, by rw [← e]⟩
    have e1 := ((H.frob k K C.le _ _ _ _ a' i).2 uX (Pairs.unit uπ)).2.2
    rw [← ((H.frob k K C.le _ _ _ _ a i).2 uτ (Pairs.unit uπ)).2.2] at e1
    have e2 : cf (τ.f.tw η) τ.2 = τ := by
      by_contra n
      simp [ipI, twI, Multiset.count_singleton, n] at e1
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e2)).2
  · have o : twistOrbitSum η (m + 1) {τ} = (m + 1) • {τ} := by
      have (j : ℕ) : twI (η.pow j) {τ} = {τ} := congrArg (fun π => ({cf π τ.2} : Isob k)) (tw_pow f j)
      simp only [twistOrbitSum, this, Finset.sum_const, Finset.card_range]
    rw [o] at c1
    have bk := ((b.bridge k).2 D).1
    have bK := ((b.bridge K).2 D).1
    obtain ⟨R, hR⟩ := (b.lawsA k).par {τ} uτ
    have hK : D.IsRep (inc K) R := ⟨hR.2.1.one, fun g g' x y => hR.2.1.mul g g' (Tr.H_sub b C.le x) (Tr.H_sub b C.le y),
      fun g x => hR.2.1.unitary g (Tr.H_sub b C.le x), hR.2.1.cont.mono fun _ x => Tr.H_sub b C.le x⟩
    have cA' := (H.grp k K C.le {τ} A' _ R uτ uA' hR.2.1 (cp k _ _ R hR)).1.1 a
    obtain ⟨ξ, hξ, -⟩ := C.hom
    obtain ⟨χ₀, h₀, -⟩ := C.eta
    obtain ⟨χ, hχ, nχ⟩ : ∃ χ : Reps.sub D (inc k) →* ℂˣ, (∀ g, χ g = 1 ↔ D.H (inc K) g) ∧ ∀ g, ‖(χ g : ℂ)‖ = 1 := by
      refine ⟨χ₀.comp ((D.gal.comp (Reps.sub D (inc k)).subtype).codRestrict (Gal k) fun g => (bk g).1 g.2), fun g => (h₀ _).trans (bK g).symm, fun g => ?_⟩
      refine Complex.norm_eq_one_of_pow_eq_one ?_ m.succ_ne_zero
      rw [MonoidHom.comp_apply, ← Units.val_pow_eq_pow_val, ← map_pow, (h₀ _).2 ((hξ _).1 ?_), Units.val_one]
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]
    haveI : Finite (Emb k K) := Ind.finite_emb
    letI := Fintype.ofFinite (Emb k K)
    choose y hy using fun t : Emb k K => D.onto (t.out : GQ)
    have yk (t) : y t ∈ Reps.sub D (inc k) := (bk _).2 (by rw [hy]; exact t.out.2)
    obtain ⟨n', r, hr, er⟩ := exists_attached_nsmul b hR m
    have e := ((H.grp k K C.le _ A' _ r hr.1 uA' hr.2.1 (cp k _ _ r hr)).2 _ R y hK cA' hy).1 c1
    obtain ⟨p, q, X, W, p0, x, w, xw, inv, dim⟩ := eigenframe (GlobalCorrespondence₂.rank_pos.2 (Multiset.singleton_ne_zero τ)) (Reps.hom hR.2.1)
      (fun g => (Reps.rep_inv hR.2.1 g.2).symm) χ nχ fun g n => by
        have := (er g g.2).symm.trans (e g g.2)
        rw [finsum_eq_zero_of_forall_eq_zero fun t => if_neg fun j => n ?_] at this
        · exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast m.succ_ne_zero)
        · have := (hχ ((⟨_, yk t⟩ : Reps.sub D (inc k))⁻¹ * g * ⟨_, yk t⟩)).2 j
          rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
    have inv' (g) (hg : D.H (inc K) g) := inv ⟨g, Tr.H_sub b C.le hg⟩ ((hχ _).2 hg)
    obtain ⟨r₁, h₁, e₁⟩ := Reps.isChar_frame hK X x fun g hg => (inv' g hg).1
    obtain ⟨r₂, h₂, e₂⟩ := Reps.isChar_frame hK W w fun g hg => (inv' g hg).2
    obtain ⟨B, hB⟩ := (b.lawsA K).aut _ r₁ h₁
    obtain ⟨B', hB'⟩ := (b.lawsA K).aut _ r₂ h₂
    obtain rfl : A' = B + B' := ((b.lawsA K).inj _ _ R R _ _ (GlobalCorrespondence₂.attached_of_compatible b cp uA' hK cA') ((b.lawsA K).add _ _ _ r₁ r₂ R _ _ hB hB' hK fun g hg => by
      rw [e₁ g hg, e₂ g hg, ← trace_add, ← Matrix.mul_add, xw, Matrix.mul_one])).2 fun _ _ => rfl
    obtain ⟨A, i, -⟩ := (H.ai k K C.le B).1
    have uA := (((H.ai k K C.le B).2 A).2 i).2 hB.1
    obtain ⟨ρ, hρ⟩ := (b.lawsA k).par A uA
    have rk := ((H.grp k K C.le A B _ ρ uA hB.1 hρ.2.1 (cp k _ _ ρ hρ)).2 _ r₁ y h₁ (cp K _ _ r₁ hB) hy).1 i 1 Reps.H_one
    simp only [mul_one, inv_mul_cancel, if_pos (Reps.H_one (D := D) (ε := inc K)), hρ.2.1.one, h₁.one, trace_one, Fintype.card_fin, finsum_eq_sum_of_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at rk
    have le : AutomorphicTensorProduct.rank A ≤ AutomorphicTensorProduct.rank {τ} := by
      refine le_trans (le_of_eq (by exact_mod_cast rk)) (dim (Emb k K) (fun t => ⟨_, yk t⟩) fun s t j => ?_)
      have := (bK _).1 ((hχ _).1 j)
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hy, hy] at this
      rw [← QuotientGroup.out_eq' s, ← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact this
    have mem : τ ∈ A := by
      have e1 := ((H.frob k K C.le _ _ _ _ a i).2 uτ hB.1).2.2
      obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero (GlobalCorrespondence₂.rank_pos.1 ((b.lawsA K).dim _ r₁ B hB ▸ p0))
      have : B.count π ≤ ipI (B + B') B := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inl hπ)))
      rw [← e1, ipI, Multiset.map_singleton, Multiset.sum_singleton] at this
      exact Multiset.count_pos.1 ((Multiset.count_pos.2 hπ).trans_le this)
    obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem mem
    obtain rfl : Y = 0 := by
      by_contra n
      have := GlobalCorrespondence₂.rank_pos.2 n
      simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton] at le this
      omega
    obtain ⟨π, rfl, -⟩ := ((H.cusp k K C.le).2 B _ {τ} hB.1 i a).1 rfl
    exact ⟨π, hB.1 π (Multiset.mem_singleton_self π), i⟩

end MainClauses.ArithmeticGeometry.Transfer
