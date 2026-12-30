import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.Frames
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWdA

theorem res_comp {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (σ : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (σ : Qb →+* Qb)) γ = σ⁻¹ * PadicHodge.res j γ * σ := by
  ext x
  apply (j.comp (σ : Qb →+* Qb)).injective
  rw [PadicHodge.res_spec]
  simp only [RingHom.comp_apply, AlgEquiv.mul_apply, RingHom.coe_coe]
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, PadicHodge.res_spec]

theorem coe_smul' (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

theorem ind_conj {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {Q P : Ideal Zb} (σ : G) (hI : PadicHodge.Ind j Q)
    (hP : P = σ • Q) : PadicHodge.Ind (j.comp ((σ⁻¹ : G) : Qb →+* Qb)) P := by
  intro x
  rw [hP, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hI]
  rfl

theorem inv_conj_mem_gal_of_totallyReal {L' : Fld} (hF : Fd L') {cw x : G} (hc : cw ∈ Gal (kp L')) (hx : x ∈ Gal L') :
    cw⁻¹ * x * cw ∈ Gal L' := by
  have hC := hF.1
  have hle : Gal L' ≤ Gal (kp L') := IntermediateField.fixingSubgroup_antitone hC.le
  have hs : cw⁻¹ ∈ Gal (kp L') := inv_mem hc
  by_cases h : cw⁻¹ ∈ Gal L'
  · have := mul_mem (mul_mem h hx) (inv_mem h)
    simpa using this
  · have h2 := hC.two _ (mul_mem hs (hle hx)) _ (inv_mem hs) (fun h' => h ?_) (fun h' => h (by simpa using inv_mem h'))
    · simpa using h2
    · simpa using mul_mem h' (inv_mem hx)

theorem pt_mid {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} {H : Subgroup (PadicHodge.Γ p)} {C : Fin n₀ → PadicHodge.LRep p m} {c K : ℕ}
    {S : Fin K → SemistableCompatibility.WeightChangeStepData p n₀ m} (hP : SemistableCompatibility.LocalWeightChangeData H C c K S) (k k' : Fin K) (hk : k'.val = k.val + 1)
    {h : PadicHodge.Γ p} (hh : h ∈ H) : (S k').pt C 0 h = (S k).pt C 1 h := by
  have e : ∀ a, (S k').chi 0 a h = (S k).chi 1 a h := fun a => by
    rw [← hP.mid k k' hk a h hh]; simp [SemistableCompatibility.WeightChangeStepData.chi]
  simp only [SemistableCompatibility.WeightChangeStepData.pt, SemistableCompatibility.sumCharTensor, e]

theorem charpoly_eq {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K] (U : (Matrix n n K)ˣ)
    {A X : Matrix n n K} (h : A * U.val = U.val * X) : A.charpoly = X.charpoly := by
  have hA : A = U.val * X * U.val⁻¹ := by
    rw [← Matrix.coe_units_inv, ← h, mul_assoc, Units.mul_inv, mul_one]
  rw [hA, Matrix.charpoly_units_conj]

theorem conj_fld {T : Type} [Fintype T] (τ : T → G) (L' N : Fld) (fL : FiniteDimensional ℚ L')
    (fN : FiniteDimensional ℚ N) : ∃ N' : Fld, FiniteDimensional ℚ N' ∧ Gal N' ≤ Gal N ∧
      ∀ t, ∀ g ∈ Gal N', τ t * g * (τ t)⁻¹ ∈ Gal L' := by
  choose K hK hg using fun t => GaloisClosureConjugation.existsConjugateField_holds L' (τ t) fL
  have := fun t => hK t
  refine ⟨N ⊔ ⨆ t, K t, inferInstance, IntermediateField.fixingSubgroup_antitone le_sup_left,
    fun t g hg' => (hg t g).1 ?_⟩
  exact IntermediateField.fixingSubgroup_antitone ((le_iSup K t).trans le_sup_right) hg'

end TwWdA
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWdB
open TwWSt1

theorem framePrime_eq_smul {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} (F : Frm l n₀ mC ι E Ks)
    (P : ι → Ideal Zb) (i : ι) (s : Bool) (hP : P i = F.δ i s • F.Pw (F.w i s)) :
    plQ F P i s = (if s then F.δ i s else F.cw * F.δ i s) • F.Pw (F.w i s) := by
  cases s <;> simp [plQ, hP, mul_smul]

theorem mem_gal_iff_conj_mem₂ {L' : Fld} (hFd : Fd L') {cw : G} (hcw : cw ∈ Gal (kp L')) (g : G) :
    g ∈ Gal L' ↔ cw * g * cw⁻¹ ∈ Gal L' :=
  ⟨fun h => by simpa using TwWdA.inv_conj_mem_gal_of_totallyReal hFd (inv_mem hcw) h,
   fun h => by simpa [mul_assoc] using TwWdA.inv_conj_mem_gal_of_totallyReal hFd hcw h⟩

theorem block_mul_frame_eq {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} {F : Frm l n₀ mC ι E Ks}
    {L' : Fld} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R} (hFd : Fd L')
    (hcw : F.cw ∈ Gal (kp L')) {y : OPt Rp} {K : Fin (Ks + 1)}
    (hM : PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) K) y) (i : ι) (s : Bool) (γ : PadicHodge.Γ l)
    (hγ : γ ∈ PadicHodge.localGaloisComap (blockEmbedding₂ F i s) L' (plQ F P i s)) (V : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Ql l))
    (hV : (gen (F.X (F.w i s) K) (PadicHodge.res (F.j (F.w i s)) γ)).val = V) :
    (if s then ((ρ i (PadicHodge.res (blockEmbedding₂ F i s) γ)).map y).toBlocks₁₁
      else ((ρ i (F.cw⁻¹ * PadicHodge.res (blockEmbedding₂ F i s) γ * F.cw)).map y).toBlocks₂₂).map ((↑) : OE E → Ql l) *
        (F.β i s).val.map ((↑) : OE E → Ql l) = (F.β i s).val.map ((↑) : OE E → Ql l) * V := by
  have hL : PadicHodge.res (blockEmbedding₂ F i s) γ ∈ AutomorphyLiftingStatement.loc L' (plQ F P i s) := hγ
  have hr : PadicHodge.res (blockEmbedding₂ F i s) γ = (if s then F.δ i s else F.cw * F.δ i s) * PadicHodge.res (F.j (F.w i s)) γ *
      (if s then F.δ i s else F.cw * F.δ i s)⁻¹ := by
    unfold blockEmbedding₂; rw [TwWdA.res_comp, inv_inv]
  cases s
  · simp only [Bool.false_eq_true, if_false] at hr ⊢
    have hloc : F.cw⁻¹ * PadicHodge.res (blockEmbedding₂ F i false) γ * F.cw ∈ AutomorphyLiftingStatement.loc L' (P i) :=
      ConjugationPushforward.mem_conj (k := L') (P := F.cw • P i) (P₀ := P i) rfl (mem_gal_iff_conj_mem₂ hFd hcw) hL
    have h2 := (hM i _ hloc).2
    have hδr : (F.δ i false)⁻¹ * (F.cw⁻¹ * PadicHodge.res (blockEmbedding₂ F i false) γ * F.cw) * F.δ i false =
        PadicHodge.res (F.j (F.w i false)) γ := by rw [hr]; group
    rw [h2, hδr, hV]
  · simp only [if_true] at hr ⊢
    have h2 := (hM i _ hL).1
    have hδr : (F.δ i true)⁻¹ * PadicHodge.res (blockEmbedding₂ F i true) γ * F.δ i true = PadicHodge.res (F.j (F.w i true)) γ := by
      rw [hr]; group
    rw [h2, hδr, hV]

end TwWdB
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWdC
open TwWSt1

theorem conj_ite_conj_eq_conj (s : Bool) (δ cw γ g : G) :
    δ⁻¹ * (if s then γ * g * γ⁻¹ else cw⁻¹ * (γ * g * γ⁻¹) * cw) * δ =
      (δ⁻¹ * (if s then γ else cw⁻¹ * γ)) * g * (δ⁻¹ * (if s then γ else cw⁻¹ * γ))⁻¹ := by
  cases s <;> simp only [Bool.false_eq_true, if_true, if_false] <;> group

theorem ite_conj_eq_conj_ite (s : Bool) (cw γ g : G) :
    (if s then γ * g * γ⁻¹ else cw⁻¹ * (γ * g * γ⁻¹) * cw) =
      (if s then γ else cw⁻¹ * γ) * g * (if s then γ else cw⁻¹ * γ)⁻¹ := by
  cases s <;> simp only [Bool.false_eq_true, if_true, if_false] <;> group

theorem charpoly_block_eq₂ {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} {F : Frm l n₀ mC ι E Ks}
    {L' : Fld} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R} {y : OPt Rp} {K : Fin (Ks + 1)}
    (hM : PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) K) y) (i : ι) (s : Bool) (x : G)
    (hx : (if s then x else F.cw⁻¹ * x * F.cw) ∈ AutomorphyLiftingStatement.loc L' (P i)) :
    ((if s then ((ρ i x).map y).toBlocks₁₁ else ((ρ i (F.cw⁻¹ * x * F.cw)).map y).toBlocks₂₂).map
      ((↑) : OE E → Ql l)).charpoly =
      (gen (F.X (F.w i s) K) ((F.δ i s)⁻¹ * (if s then x else F.cw⁻¹ * x * F.cw) * F.δ i s)).val.charpoly := by
  let U : (Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Ql l))ˣ :=
    Units.map (RingHom.mapMatrix (OE E).subtype).toMonoidHom (F.β i s)
  cases s
  · simp only [Bool.false_eq_true, if_false] at hx ⊢
    exact TwWdA.charpoly_eq U (hM i _ hx).2
  · simp only [if_true] at hx ⊢
    exact TwWdA.charpoly_eq U (hM i _ hx).1

theorem mem_loc {L' : Fld} {P₀ Q : Ideal Zb} {τ g : G} (hτ : τ • P₀ = Q) (hg : g ∈ Dec P₀)
    (hN : τ * g * τ⁻¹ ∈ Gal L') : τ * g * τ⁻¹ ∈ AutomorphyLiftingStatement.loc L' Q := by
  refine Subgroup.mem_inf.2 ⟨?_, hN⟩
  have h3 : g • P₀ = P₀ := MulAction.mem_stabilizer_iff.1 hg
  show (τ * g * τ⁻¹) • Q = Q
  rw [← hτ, mul_smul, mul_smul, inv_smul_smul, h3]

end TwWdC
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWdD
open TwWSt1 TwWdC

theorem gen_cl {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} {F : Frm l n₀ mC ι E Ks}
    {L' : Fld} {P : ι → Ideal Zb} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R} {yk : Fin (Ks + 1) → OPt Rp}
    (fL : FiniteDimensional ℚ L') (hM : ∀ k, PointDiagonalBlocksConjugate L' P Rp ρ F.δ F.β (fun i s => F.X (F.w i s) k) (yk k))
    (hP : ∀ i s, P i = F.δ i s • F.Pw (F.w i s))
    (hgen : ∀ (T : Type) [Fintype T] (v : T → F.W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, F.Pw (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N,
        (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧ ∀ t s, ∃ lam : Fin (n₀ * mC) → Ql l,
          (gen (F.X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, (gen (F.X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))) :
    ∀ (T : Type) [Fintype T] (v : T → ι × Bool) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (v t).2 then P (v t).1 else F.cw • P (v t).1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        (∀ t, (if (v t).2 then γ t * g * (γ t)⁻¹ else F.cw⁻¹ * (γ t * g * (γ t)⁻¹) * F.cw) ∈
          AutomorphyLiftingStatement.loc L' (P (v t).1)) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (v t).2 then ((ρ (v t).1 (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (v t).1 (F.cw⁻¹ * (γ t * g * (γ t)⁻¹) * F.cw)).map (yk k)).toBlocks₂₂).map
                ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (v t').2 then ((ρ (v t').1 (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((ρ (v t').1 (F.cw⁻¹ * (γ t' * g * (γ t')⁻¹) * F.cw)).map (yk k)).toBlocks₂₂).map
                ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  intro T _ v γ P₀ N fN hmax hl hγ
  obtain ⟨τ, hτ⟩ : ∃ τ : T → G, ∀ t, τ t = if (v t).2 then γ t else F.cw⁻¹ * γ t := ⟨_, fun _ => rfl⟩
  have hτP : ∀ t, τ t • P₀ = P (v t).1 := by
    intro t
    have h := hγ t
    rw [hτ t]
    cases hs : (v t).2
    · simp only [hs, Bool.false_eq_true, if_false] at h ⊢
      rw [mul_smul, ← h, inv_smul_smul]
    · simp only [hs, if_true] at h ⊢
      exact h.symm
  obtain ⟨N', fN', hN'N, hN'⟩ := TwWdA.conj_fld τ L' N fL fN
  obtain ⟨γ', hγ'⟩ : ∃ γ' : T → G, ∀ t, γ' t = (F.δ (v t).1 (v t).2)⁻¹ * τ t := ⟨_, fun _ => rfl⟩
  have hPw : ∀ t, F.Pw (F.w (v t).1 (v t).2) = γ' t • P₀ := by
    intro t
    rw [hγ' t, mul_smul, hτP, hP (v t).1 (v t).2, inv_smul_smul]
  obtain ⟨g, hg, heps, hlam⟩ := hgen T (fun t => F.w (v t).1 (v t).2) γ' P₀ N' fN' hmax hl hPw
  obtain ⟨hgD, hgN⟩ := Subgroup.mem_inf.1 hg
  have hmem : ∀ t, (if (v t).2 then γ t * g * (γ t)⁻¹ else F.cw⁻¹ * (γ t * g * (γ t)⁻¹) * F.cw) ∈
      AutomorphyLiftingStatement.loc L' (P (v t).1) := by
    intro t
    rw [ite_conj_eq_conj_ite, ← hτ t]
    exact mem_loc (hτP t) hgD (hN' t g hgN)
  have hcp : ∀ t k, ((if (v t).2 then ((ρ (v t).1 (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
      else ((ρ (v t).1 (F.cw⁻¹ * (γ t * g * (γ t)⁻¹) * F.cw)).map (yk k)).toBlocks₂₂).map
        ((↑) : OE E → Ql l)).charpoly =
      (gen (F.X (F.w (v t).1 (v t).2) k) (γ' t * g * (γ' t)⁻¹)).val.charpoly := by
    intro t k
    rw [charpoly_block_eq₂ (hM k) (v t).1 (v t).2 _ (hmem t), conj_ite_conj_eq_conj, ← hτ t, ← hγ' t]
  refine ⟨g, Subgroup.mem_inf.2 ⟨hgD, hN'N hgN⟩, heps, hmem, fun t k => ?_⟩
  obtain ⟨lam, h1, h2, h3⟩ := hlam t k
  refine ⟨lam, (hcp t k).trans h1, h2, fun a t' x hx => h3 a t' x ?_⟩
  rw [hcp t' k] at hx
  exact hx

end TwWdD
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWdMain
open TwWSt1

theorem real_at {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {ι : Type} {E : Cf l} {Ks : ℕ} {F : Frm l n₀ mC ι E Ks}
    {c : ℕ} {w : F.W} (hPl : SemistableCompatibility.LocalWeightChangeData (F.H w) (F.C w) c Ks (F.S w))
    (hR : (∀ k : Fin Ks, k.val = 0 → SemistableCompatibility.Real (F.j w) (F.H w) (F.X w 0) ((F.S w k).pt (F.C w) 0)) ∧
      ∀ k : Fin Ks, SemistableCompatibility.Real (F.j w) (F.H w) (F.X w k.succ) ((F.S w k).pt (F.C w) 1))
    (k : Fin Ks) (e : Fin 2) {γ : PadicHodge.Γ l} (hH : γ ∈ F.H w) :
    (gen (F.X w (if e = 0 then k.castSucc else k.succ)) (PadicHodge.res (F.j w) γ)).val =
      ((F.S w k).pt (F.C w) (if e = 0 then 0 else 1) γ).val := by
  by_cases he : e = 0
  · simp only [he, if_true]
    by_cases hk : k.val = 0
    · have h0 : k.castSucc = 0 := Fin.ext (by simp [hk])
      rw [h0]
      exact congrArg Units.val (hR.1 k hk γ hH)
    · obtain ⟨k0, hk0⟩ : ∃ k0 : Fin Ks, k0.val + 1 = k.val := ⟨⟨k.val - 1, by omega⟩, by simp only; omega⟩
      have h0 : k.castSucc = k0.succ := Fin.ext (by simp; omega)
      rw [h0]
      exact (congrArg Units.val (hR.2 k0 γ hH)).trans
        (congrArg Units.val (TwWdA.pt_mid hPl k0 k hk0.symm hH).symm)
  · simp only [he, if_false]
    exact congrArg Units.val (hR.2 k γ hH)

end TwWdMain

theorem localStepsAtModelBlocks_holds : TwWSt1.LocalStepsAtModelBlocks := by
  intro l _ n₀ mC ι _ E Ks F L L' B a r r' R R' ν ν' 𝒞 c c₁ P a₀ rE rE' Rp ρ y₀ y₁ hOk yk hM
  obtain ⟨⟨-, -, -, -, -, -, -, hν, hν', -, hFd, -⟩, hc, hcw, hcw', hW, hRe, hwt, hgen, hδ, ⟨d, hd1, hd2⟩, -⟩ := hOk
  refine ⟨c, ι × Bool, inferInstance, fun w => w, fun w => TwWSt1.blockEmbedding₂ F w.1 w.2, fun w => F.H (F.w w.1 w.2),
    fun w => F.C (F.w w.1 w.2), fun w => F.S (F.w w.1 w.2), F.cw, hcw, hcw', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    obtain ⟨hPδ, -, hle, -⟩ := hδ i s
    exact ⟨TwWdA.ind_conj _ (hW _).2.2.1 (TwWdB.framePrime_eq_smul F P i s hPδ), hle, (hW _).2.2.2.2⟩
  · exact le_of_eq (by rw [hc, pow_add, mul_comm])
  · intro i s
    exact ⟨(i, s), rfl, fun w h => h⟩
  · rintro ⟨i, s⟩
    refine ⟨F.β i s, fun k e γ hγ => ?_⟩
    obtain ⟨hH, hL⟩ := Subgroup.mem_inf.1 hγ
    have hr := TwWdMain.real_at (hW (F.w i s)).2.2.2.2 (hRe (F.w i s)) k e hH
    dsimp only at hL ⊢
    by_cases he : e = 0
    · simp only [he, ↓reduceIte] at hr ⊢
      exact TwWdB.block_mul_frame_eq hFd hcw (hM _) i s γ hL _ hr
    · simp only [he, ↓reduceIte] at hr ⊢
      exact TwWdB.block_mul_frame_eq hFd hcw (hM _) i s γ hL _ hr
  · rintro ⟨i, s⟩
    obtain ⟨-, -, -, hB, hb, hbe, -⟩ := hδ i s
    exact ⟨hB, hb, hbe⟩
  · exact ⟨d, hd1, fun w k => hd2 w.1 w.2 k⟩
  · rintro ⟨i, s⟩ δ
    obtain ⟨h1, h2, h3⟩ := hwt (F.w i s) δ
    have hinv := inv_mem (hδ i s).2.1
    exact ⟨fun k hk => (h1 k hk).trans (hν' _ _ hinv).symm, fun k hk => (h2 k hk).trans (hν _ _ hinv).symm, h3⟩
  · exact TwWdD.gen_cl hFd.1.fd hM (fun i s => (hδ i s).1) hgen

end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace FrameDataStatements

structure Dat (l : ℕ) [Fact l.Prime] (n₀ mC Ks : ℕ) : Type 1 where
  W : Type
  fW : Fintype W
  Pw : W → Ideal Zb
  j : W → Qb →+* Ql l
  H : W → Subgroup (PadicHodge.Γ l)
  C : W → Fin n₀ → PadicHodge.LRep l mC
  S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC
  X : W → Fin (Ks + 1) → Rep (n₀ * mC) (Ol l)

def FrameDataValid {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ} (D : Dat l n₀ mC Ks) (L : Fld) (R' R : Rep (n₀ * mC) (Ol l))
    (ν' ν : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)) (c : ℕ) : Prop :=
  (∀ w, (D.Pw w).IsMaximal ∧ PadicHodge.Ind (D.j w) (D.Pw w) ∧ D.H w ≤ PadicHodge.localGaloisComap (D.j w) L (D.Pw w) ∧
    SemistableCompatibility.LocalWeightChangeData (D.H w) (D.C w) c Ks (D.S w)) ∧
  (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃! w, Same L (D.Pw w) P') ∧
  (∀ w, (∀ k : Fin Ks, k.val = 0 → SemistableCompatibility.Real (D.j w) (D.H w) (D.X w 0) ((D.S w k).pt (D.C w) 0)) ∧
    ∀ k : Fin Ks, SemistableCompatibility.Real (D.j w) (D.H w) (D.X w k.succ) ((D.S w k).pt (D.C w) 1)) ∧
  (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((D.S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (D.j w))) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((D.S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (D.j w))) ∧
    ∀ (k k' : Fin Ks), k'.val = k.val + 1 →
      Finset.univ.val.map ((D.S w k').wt 0 δ) = Finset.univ.val.map ((D.S w k).wt 1 δ)) ∧
  𝒞.Fam D.Pw (fun _ => R') (fun w => D.X w 0) ∧ 𝒞.Fam D.Pw (fun w => D.X w (Fin.last Ks)) (fun _ => R) ∧
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (D.Pw w) ≤ Gal N →
    ∀ σ ∈ insert R' (Set.range (D.X w)), IsRep (loc k (D.Pw w)) σ ∧ 𝒞 k (D.Pw w) σ ∧
      𝒞.TanAt k (D.Pw w) σ (PerfectRingCohomology.deg l k (D.Pw w) * (n₀ * mC * (n₀ * mC - 1) / 2))) ∧
  ∀ (T : Type) [Fintype T] (v : T → D.W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
    P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, D.Pw (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N,
      (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧ ∀ t s, ∃ lam : Fin (n₀ * mC) → Ql l,
        (gen (D.X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
        (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
        ∀ a t' x, (gen (D.X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
          lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))

def FamilyAtDepth {l : ℕ} [Fact l.Prime] {m : ℕ} (C : LocalRepCondition l m) {W : Type} (P : W → Ideal Zb) (r' r : W → Rep m (Ol l))
    (c : ℕ) (N : Fld) : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → W) (k : ι → Fld),
    (∀ i, FiniteDimensional ℚ (k i) ∧ loc (k i) (P (v i)) ≤ Gal N) →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : ι → Rep m B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (P (v i))) (s i) ∧ Cont (loc (k i) (P (v i))) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (P (v i)), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b.pt : B.R →+* Ql l) (r' (v i)) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b'.pt : B.R →+* Ql l) (r (v i)) ∧
      ∀ (z : Pt B) σ, IsPt (loc (k i) (P (v i))) (s i) (z : B.R →+* Ql l) σ → C (k i) (P (v i)) σ

def FamiliesOverCoefficientField {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (C : LocalRepCondition l m) {W : Type} (P : W → Ideal Zb)
    (r' r : W → Rep m (Ol l)) (c : ℕ) (L' : Fld) : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → W) (k : ι → Fld),
    (∀ i, FiniteDimensional ℚ (k i) ∧ ∃ γ : G, ∀ g, g ∈ Gal (k i) ↔ γ * g * γ⁻¹ ∈ Gal L') →
    ∃ (B : CompleteNoetherianLocalAlgebra E) (b b' : OPt B) (s : ι → Rep m B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (P (v i))) (s i) ∧ Cont (loc (k i) (P (v i))) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (P (v i)), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(l : B.R) ^ c}) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b.pt : B.R →+* Ql l) (r' (v i)) ∧
      IsPt (loc (k i) (P (v i))) (s i) (b'.pt : B.R →+* Ql l) (r (v i)) ∧
      ∀ (z : Pt B) σ, IsPt (loc (k i) (P (v i))) (s i) (z : B.R →+* Ql l) σ → C (k i) (P (v i)) σ

def Deep {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ} (D : Dat l n₀ mC Ks) (R' R : Rep (n₀ * mC) (Ol l))
    (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ) (Nf : Fld) : Prop :=
  (Gal Nf).Normal ∧
  (∀ w, PadicHodge.localGaloisComap (D.j w) Nf (D.Pw w) ≤ D.H w) ∧
  (∀ w (k : Fin Ks), ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ H' ≤ PadicHodge.localGaloisComap (D.j w) Nf (D.Pw w),
    IsOpen (H' : Set (PadicHodge.Γ l)) → ∀ E : Cf l, FiniteDimensional ℚ_[l] E → E₀ ≤ E →
      PeriodModule.StepCongruentAtDepth (D.S w k) (D.C w) H' E (c₁ + 2)) ∧
  (∀ w k, ∀ h ∈ Dec (D.Pw w) ⊓ Gal Nf, ∀ a b, ‖((gen (D.X w k) h).val - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ (c₁ + 1)) ∧
  FamilyAtDepth 𝒞 D.Pw (fun _ => R') (fun w => D.X w 0) (c₁ + 2) Nf ∧
  FamilyAtDepth 𝒞 D.Pw (fun w => D.X w (Fin.last Ks)) (fun _ => R) (c₁ + 2) Nf ∧
  ∀ w (k : Fld), FiniteDimensional ℚ k → loc k (D.Pw w) ≤ Gal Nf →
    ∀ σ ∈ insert R' (Set.range (D.X w)), IsRep (loc k (D.Pw w)) σ ∧ 𝒞 k (D.Pw w) σ ∧
      𝒞.TanAt k (D.Pw w) σ (PerfectRingCohomology.deg l k (D.Pw w) * (n₀ * mC * (n₀ * mC - 1) / 2))

def Large {l : ℕ} [Fact l.Prime] {n₀ mC Ks : ℕ} (D : Dat l n₀ mC Ks) (L : Fld) (R' R : Rep (n₀ * mC) (Ol l))
    (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ) (Nf L' : Fld) (E : Cf l) : Prop :=
  (∀ w (k : Fld), FiniteDimensional ℚ k → (∃ γ : G, ∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal L') →
    PeriodModule.Big (D.H w ⊓ PadicHodge.localGaloisComap (D.j w) k (D.Pw w)) E) ∧
  (∀ w (k : Fin Ks) a, (D.S w k).bθ a ∈ E) ∧ (∀ w (k : Fin Ks) i', (D.S w k).β i' ∈ E) ∧
  (∀ w (k : Fin Ks), ∀ H' ≤ PadicHodge.localGaloisComap (D.j w) Nf (D.Pw w), IsOpen (H' : Set (PadicHodge.Γ l)) →
    PeriodModule.StepCongruentAtDepth (D.S w k) (D.C w) H' E (c₁ + 2)) ∧
  (∀ w k, ∀ h ∈ Dec (D.Pw w) ⊓ Gal Nf, ∀ a b, (gen (D.X w k) h).val a b ∈ Set.range ((↑) : OE E → Ql l)) ∧
  (∀ g ∈ Gal (kp L), ∀ a b, r g a b ∈ Set.range ((↑) : OE E → Ql l) ∧ r' g a b ∈ Set.range ((↑) : OE E → Ql l)) ∧
  FamiliesOverCoefficientField E 𝒞 D.Pw (fun _ => R') (fun w => D.X w 0) (c₁ + 2) L' ∧
  FamiliesOverCoefficientField E 𝒞 D.Pw (fun w => D.X w (Fin.last Ks)) (fun _ => R) (c₁ + 2) L'

def NfEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC Ks : ℕ) (D : Dat l n₀ mC Ks) (L : Fld) (R' R : Rep (n₀ * mC) (Ol l))
  (ν' ν : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ) (N₀ : Fld), @PeriodModule.StepCongruentOnDeepGroups l _ → FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2) →
  FiniteDimensional ℚ N₀ → ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ Gal Nf ≤ Gal N₀ ∧ Deep D R' R 𝒞 c₁ Nf

def EEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC Ks : ℕ) (D : Dat l n₀ mC Ks) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R' R : Rep (n₀ * mC) (Ol l)) (ν' ν : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ)
  (Nf L' : Fld), FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2) → Pair False L B a r r' → FiniteDimensional ℚ Nf →
  Deep D R' R 𝒞 c₁ Nf → FieldTower₃ L L' → Fd L' →
  (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf) →
  ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ → ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧
    ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → Large D L R' R r r' 𝒞 c₁ Nf L' E

def FrmOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC Ks : ℕ) (D : Dat l n₀ mC Ks) (L : Fld) (B : Finset ℕ)
  (a : G → Ql l) (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l)
  (𝒞 : LocalRepCondition l (n₀ * mC)) (c₁ : ℕ) (Nf L' : Fld) (E : Cf l) (ι : Type) [Fintype ι] (P : ι → Ideal Zb)
  (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' → FrameDataValid D L R' R ν' ν 𝒞 (c₁ + 2) →
  FiniteDimensional ℚ Nf → Deep D R' R 𝒞 c₁ Nf → FieldTower₃ L L' → Fd L' → FiniteDimensional ℚ_[l] E →
  Large D L R' R r r' 𝒞 c₁ Nf L' E →
  (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
  (∀ i j, Same (kp L') (P i) (P j) → i = j) →
  (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
  (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
  IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
  (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
  ∃ F : TwWSt1.Frm l n₀ mC ι E Ks, TwWSt1.Ok F L L' B a r r' R R' ν ν' 𝒞 (c₁ + 2) c₁ P a₀ rE rE' Rp ρ y₀ y₁

theorem datEx {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} {L : Fld} {R' R : Rep (n₀ * mC) (Ol l)} {ν' ν : HodgeTateWeightFamily l}
    {𝒞 : LocalRepCondition l (n₀ * mC)} (h : SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞) :
    ∃ Ks : ℕ, ∀ c : ℕ, ∃ D : Dat l n₀ mC Ks, FrameDataValid D L R' R ν' ν 𝒞 c := by
  obtain ⟨Ks, hK⟩ := h
  refine ⟨Ks, fun c => ?_⟩
  obtain ⟨W, fW, P, j, H, C, S, X, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hK c
  exact ⟨⟨W, fW, P, j, H, C, S, X⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem loc_all {l : ℕ} [Fact l.Prime] {ι : Type} {L' Nf : Fld} {P : ι → Ideal Zb} (hN : (Gal Nf).Normal)
    (hP : ∀ i, AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal Nf)
    (hcov : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') :
    ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf := by
  intro P' hM hl g hg
  obtain ⟨i, γ, hγ, rfl⟩ := hcov P' hM hl
  have hg1 : γ⁻¹ * g * γ ∈ AutomorphyLiftingStatement.loc (kp L') (P i) := by
    refine ⟨?_, (Gal (kp L')).mul_mem ((Gal (kp L')).mul_mem ((Gal (kp L')).inv_mem hγ) hg.2) hγ⟩
    have h0 : g • γ • P i = γ • P i := MulAction.mem_stabilizer_iff.1 hg.1
    show (γ⁻¹ * g * γ) • P i = P i
    rw [mul_smul, mul_smul, h0, inv_smul_smul]
  have := hN.conj_mem _ (hP i hg1) γ
  simpa [mul_assoc] using this

theorem frmEx_of (hN : NfEx) (hE : EEx) (hF : FrmOf) : TwWSt1.FrmEx := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 hPr hEx hEx' hR hInv hTr hCut hAt hν hν' hRdy
  obtain ⟨Ks, hD⟩ := datEx hAt
  refine ⟨Ks, fun c₁ N₀ fN₀ => ?_⟩
  obtain ⟨D, hDo⟩ := hD (c₁ + 2)
  obtain ⟨Nf, fNf, hNf, hDp⟩ := hN l n₀ mC Ks D L R' R ν' ν 𝒞 c₁ N₀ hRdy hDo fN₀
  refine ⟨Nf, fNf, hNf, fun L' hT hFd E₀ fE₀ => ?_⟩
  by_cases hc : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → AutomorphyLiftingStatement.loc (kp L') P' ≤ Gal Nf
  · obtain ⟨E₁, fE₁, hle, hL⟩ := hE l n₀ mC Ks D L B a r r' R' R ν' ν 𝒞 c₁ Nf L' hDo hPr fNf hDp hT hFd hc E₀ fE₀
    exact ⟨E₁, fE₁, hle, fun E hE1 fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hP hd hcov ha hr hr' hloc hy =>
      hF l n₀ mC Ks D L B a r r' R R' ν ν' 𝒞 c₁ Nf L' E ι P a₀ rE rE' Rp ρ y₀ y₁ hPr hEx hEx' hR hInv hTr hCut hν hν'
        hDo fNf hDp hT hFd fE (hL E hE1 fE) hP hd hcov ha hr hr' hloc hy⟩
  · refine ⟨E₀, fE₀, le_rfl, fun E _ _ ι _ P a₀ rE rE' Rp ρ y₀ y₁ hP _ hcov _ _ _ _ _ => ?_⟩
    exact absurd (loc_all hDp.1 (fun i => le_trans (hP i).2.2 inf_le_right) hcov) hc

end FrameDataStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace CMFieldGaloisLemmas

def NormalisingElementExists : Prop := ∀ L L' : Fld, Fd L → Fd L' → FieldTower₃ L L' → ∃ cw : G, cw ∈ Gal (kp L') ∧ cw ∉ Gal L' ∧
  cw ∈ Gal (kp L) ∧ cw ∉ Gal L ∧ ∀ g, g ∈ Gal L' ↔ cw * g * cw⁻¹ ∈ Gal L'

def GaloisNormalInRealSubfield : Prop := ∀ K : Fld, Fd K → ∀ g ∈ Gal (kp K), ∀ h ∈ Gal K, g * h * g⁻¹ ∈ Gal K

def ConjugateFieldExists : Prop := ∀ (δ : G) (L' : Fld), FiniteDimensional ℚ L' → ∃ k : Fld, FiniteDimensional ℚ k ∧
  ∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal L'

def LocTr : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (δ : G) (k k' : Fld) (P : Ideal Zb),
  (∀ g, g ∈ Gal k ↔ δ * g * δ⁻¹ ∈ Gal k') →
  PadicHodge.localGaloisComap (j.comp ((δ⁻¹ : G) : Qb →+* Qb)) k' (δ • P) = PadicHodge.localGaloisComap j k P

def BetaEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) (E : Cf l) (a : G → Ql l) (r' : G → BlockMatrix₃ m (Ql l))
  (R' : Rep m (Ol l)), IsBlockInducedHom False L (Gal (kp L)) a r' → Ext L r' R' →
  (∀ g ∈ Gal (kp L), ∀ a b, r' g a b ∈ Set.range ((↑) : OE E → Ql l)) →
  (∀ g ∈ Gal (kp L), ∀ h ∈ Gal L, g * h * g⁻¹ ∈ Gal L) →
  ∀ δ ∈ Gal (kp L), ∃ β : GL (Fin m) (OE E),
    β.val.map ((↑) : OE E → Ql l) = (if δ ∈ Gal L then (r' δ).toBlocks₁₁ else (r' δ).toBlocks₂₁) ∧
    ∀ g ∈ Gal L, (if δ ∈ Gal L then (r' g).toBlocks₁₁ else (r' g).toBlocks₂₂) * β.val.map ((↑) : OE E → Ql l) =
      β.val.map ((↑) : OE E → Ql l) * (gen R' (δ⁻¹ * g * δ)).val

def MemMaximalIdealOfNormLtOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (x : OE E), ‖(x : Ql l)‖ < 1 → x ∈ maximalIdeal (OE E)

def ConjCongruentOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (c : ℕ) (β : GL (Fin m) (OE E))
  (X : Matrix (Fin m) (Fin m) (Ql l)), (∀ a b, X a b ∈ Set.range ((↑) : OE E → Ql l)) →
  (∀ a b, ‖(X - 1) a b‖ ≤ ‖(l : Ql l)‖ ^ c) →
  ∃ M : Matrix (Fin m) (Fin m) (OE E), M.map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
    β.val.map ((↑) : OE E → Ql l) * X ∧ ∀ a b, (M - 1) a b ∈ Ideal.span {(l : OE E) ^ c}

def FdFin : Prop := ∀ K : Fld, Fd K → FiniteDimensional ℚ K

def SmulMax : Prop := ∀ (l : ℕ) (g : G) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
  (g • P).IsMaximal ∧ (l : Zb) ∈ g • P

def InducedPlaceLiesOverEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (P : Ideal Zb), PadicHodge.Ind j P → (l : Zb) ∈ P

end CMFieldGaloisLemmas
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace FrameOfConjugatedEmbedding

theorem blk_map {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {x : BlockMatrix₃ m (OE E)} {y : BlockMatrix₃ m (Ql l)}
    (h : x.map ((↑) : OE E → Ql l) = y) :
    x.toBlocks₁₁.map ((↑) : OE E → Ql l) = y.toBlocks₁₁ ∧ x.toBlocks₂₂.map ((↑) : OE E → Ql l) = y.toBlocks₂₂ := by
  subst h; exact ⟨rfl, rfl⟩

theorem dec_conj {P Q : Ideal Zb} {δ g : G} (hP : P = δ • Q) (hg : g ∈ Dec P) : δ⁻¹ * g * δ ∈ Dec Q := by
  have h0 : g • P = P := MulAction.mem_stabilizer_iff.1 hg
  show (δ⁻¹ * g * δ) • Q = Q
  rw [mul_smul, mul_smul, ← hP, h0, hP, inv_smul_smul]

theorem dec_conj' {P Q : Ideal Zb} {δ g : G} (hP : P = δ • Q) (hg : g ∈ Dec Q) : δ * g * δ⁻¹ ∈ Dec P := by
  have h0 : g • Q = Q := MulAction.mem_stabilizer_iff.1 hg
  show (δ * g * δ⁻¹) • P = P
  rw [mul_smul, mul_smul, hP, inv_smul_smul, h0]

theorem nrm_conj {H : Subgroup G} (hN : H.Normal) {g : G} (δ : G) (hg : g ∈ H) : δ⁻¹ * g * δ ∈ H := by
  simpa using hN.conj_mem g hg δ⁻¹

theorem frmOf_of (hCw : CMFieldGaloisLemmas.NormalisingElementExists) (hNr : CMFieldGaloisLemmas.GaloisNormalInRealSubfield) (hKk : CMFieldGaloisLemmas.ConjugateFieldExists) (hLT : CMFieldGaloisLemmas.LocTr)
    (hBe : CMFieldGaloisLemmas.BetaEx) (hMx : CMFieldGaloisLemmas.MemMaximalIdealOfNormLtOne) (hCg : CMFieldGaloisLemmas.ConjCongruentOne) (hFd : CMFieldGaloisLemmas.FdFin)
    (hSm : CMFieldGaloisLemmas.SmulMax) (hLi : CMFieldGaloisLemmas.InducedPlaceLiesOverEll) : FrameDataStatements.FrmOf := by
  intro l _ n₀ mC Ks D L B a r r' R R' ν ν' 𝒞 c₁ Nf L' E ι _ P a₀ rE rE' Rp ρ y₀ y₁ hPr hEx hEx' hR hInv hTr hCut
    hν hν' hDo fNf hDp hT hFL' fE hLg hP hd hcov ha hr hr' hloc hy
  haveI := D.fW
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8⟩ := hDo
  obtain ⟨hNn, hNH, hNR, hNX, hNF0, hNF1, hNT⟩ := hDp
  obtain ⟨hLB, hLθ, hLβ, hLR, hLX, hLr, hLF0, hLF1⟩ := hLg
  have fL' : FiniteDimensional ℚ L' := hFd L' hFL'
  obtain ⟨cw, hcw1, hcw2, hcw3, hcw4, hcw5⟩ := hCw L L' hPr.fd hFL' hT
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti (GenericAtPFamily.le_of_tower₁₀ hT)
  have hkpL : Gal L ≤ Gal (kp L) := GenericAtPFamily.gal_anti inf_le_left
  have hkpL' : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have hmaxQ : ∀ i (s : Bool), (if s then P i else cw • P i).IsMaximal ∧
      (l : Zb) ∈ (if s then P i else cw • P i) := by
    intro i s
    cases s
    · exact hSm l cw (P i) (hP i).1 (hP i).2.1
    · exact ⟨(hP i).1, (hP i).2.1⟩
  choose w hw using fun (i : ι) (s : Bool) => (hD2 _ (hmaxQ i s).1 (hmaxQ i s).2).exists
  choose γ hγL hγP using hw
  let δ : ι → Bool → G := fun i s => if s then γ i s else cw⁻¹ * γ i s
  have hδ' : ∀ i (s : Bool), (if s then δ i s else cw * δ i s) = γ i s := by
    intro i s; cases s <;> simp [δ]
  have hPδ : ∀ i s, P i = δ i s • D.Pw (w i s) := by
    intro i s
    have h := hγP i s
    cases s
    · simp only [δ, Bool.false_eq_true, if_false] at h ⊢
      rw [mul_smul, ← h, inv_smul_smul]
    · simpa [δ] using h
  choose kk fkk hkk using fun i s => hKk (δ i s) L' fL'
  have hnL : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal L, g * h * g⁻¹ ∈ Gal L := hNr L hPr.fd
  have hδkp : ∀ i s, δ i s ∈ Gal (kp L) := by
    intro i s
    cases s
    · exact (Gal (kp L)).mul_mem ((Gal (kp L)).inv_mem hcw3) (hkpL (hγL i false))
    · exact hkpL (hγL i true)
  have hδL : ∀ i s, (δ i s ∈ Gal L ↔ s = true) := by
    intro i s
    cases s
    · refine ⟨fun h => absurd ?_ hcw4, fun h => absurd h (by simp)⟩
      have h2 : (cw⁻¹ * γ i false) * (γ i false)⁻¹ ∈ Gal L := (Gal L).mul_mem h ((Gal L).inv_mem (hγL i false))
      simpa using (Gal L).inv_mem h2
    · exact ⟨fun _ => rfl, fun _ => hγL i true⟩
  choose β hβ1 hβ2 using fun i s => hBe l (n₀ * mC) L E a r' R' hPr.gh' hEx'
    (fun g hg a b => (hLr g hg a b).2) hnL (δ i s) (hδkp i s)
  choose β₁ hβ₁1 hβ₁2 using fun i s => hBe l (n₀ * mC) L E a r R hPr.gh hEx
    (fun g hg a b => (hLr g hg a b).1) hnL (δ i s) (hδkp i s)

  have hkk' : ∀ i (s : Bool) g, g ∈ Gal (kk i s) ↔ γ i s * g * (γ i s)⁻¹ ∈ Gal L' := by
    intro i s g
    rw [hkk i s g]
    cases s
    · have e : γ i false * g * (γ i false)⁻¹ = cw * (δ i false * g * (δ i false)⁻¹) * cw⁻¹ := by
        simp [δ, mul_assoc]
      rw [e, ← hcw5]
    · simp [δ]
  have locEq : ∀ i (s : Bool), PadicHodge.localGaloisComap ((D.j (w i s)).comp
      (((if s then δ i s else cw * δ i s)⁻¹ : G) : Qb →+* Qb)) L' (if s then P i else cw • P i) =
      PadicHodge.localGaloisComap (D.j (w i s)) (kk i s) (D.Pw (w i s)) := by
    intro i s
    rw [hδ' i s, hγP i s]
    exact hLT l (D.j (w i s)) (γ i s) (kk i s) L' (D.Pw (w i s)) (hkk' i s)
  have locKk : ∀ i s, AutomorphyLiftingStatement.loc (kk i s) (D.Pw (w i s)) ≤ Gal Nf := by
    intro i s h hh
    have h1 : δ i s * h * (δ i s)⁻¹ ∈ AutomorphyLiftingStatement.loc (kp L') (P i) :=
      ⟨dec_conj' (hPδ i s) hh.1, hkpL' ((hkk i s h).1 hh.2)⟩
    have h2 := nrm_conj hNn (δ i s) ((hP i).2.2 h1).2
    simpa [mul_assoc] using h2
  have locHle : ∀ i s, PadicHodge.localGaloisComap (D.j (w i s)) (kk i s) (D.Pw (w i s)) ≤ PadicHodge.localGaloisComap (D.j (w i s)) Nf (D.Pw (w i s)) :=
    fun i s x hx => ⟨hx.1, locKk i s hx⟩
  have hlw : ∀ x, (l : Zb) ∈ D.Pw x := fun x => hLi l (D.j x) (D.Pw x) (hD1 x).2.1
  refine ⟨⟨D.W, D.Pw, D.j, D.H, D.C, D.S, D.X, cw, w, δ, kk, β, β₁⟩, ⟨hPr, hEx, hEx', hR, hInv, hTr, hCut, hν, hν', hT,
    hFL', fE, fun i => ⟨(hP i).1, (hP i).2.1, le_trans (hP i).2.2 inf_le_left⟩, hd, hcov, ha, hr, hr', hloc, hy⟩,
    rfl, hcw1, hcw2, fun x => ⟨(hD1 x).1, hlw x, (hD1 x).2.1, (hD1 x).2.2.1, (hD1 x).2.2.2⟩, hD3, hD4, hD8,
    ?_, ⟨c₁ + 2, le_of_eq (by rw [pow_add, mul_comm]), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s
    have hB := hLB (w i s) (kk i s) (fkk i s) ⟨γ i s, hkk' i s⟩
    rw [← locEq i s] at hB
    refine ⟨hPδ i s, ?_, (locEq i s).le.trans ((locHle i s).trans (hNH _)), hB, fun k a => hLθ _ k a,
      fun k i' => hLβ _ k i', fkk i s, hkk i s⟩
    show (if s then δ i s else cw * δ i s) ∈ Gal L
    rw [hδ' i s]; exact hγL i s
  · intro i s k
    haveI := fkk i s
    have h := hLR (w i s) k _ (locHle i s) (LarsenPink.isOpen_localGaloisSubgroup (hD1 (w i s)).2.1 (kk i s))
    rw [← locEq i s] at h
    exact h
  · intro i g hg
    obtain ⟨e1, e2⟩ := blk_map (hr' g (hkpL' hg.2))
    have ht := hβ2 i true g (hLL hg.2)
    have hf := hβ2 i false g (hLL hg.2)
    rw [if_pos ((hδL i true).2 rfl)] at ht
    rw [if_neg (fun h => by simpa using (hδL i false).1 h)] at hf
    exact ⟨by rw [e1]; exact ht, by rw [e2]; exact hf⟩
  · intro i g hg
    obtain ⟨e1, e2⟩ := blk_map (hr g (hkpL' hg.2))
    have ht := hβ₁2 i true g (hLL hg.2)
    have hf := hβ₁2 i false g (hLL hg.2)
    rw [if_pos ((hδL i true).2 rfl)] at ht
    rw [if_neg (fun h => by simpa using (hδL i false).1 h)] at hf
    exact ⟨by rw [e1]; exact ht, by rw [e2]; exact hf⟩
  · intro i s a' b'
    apply hMx l E
    have e1 := congrFun (congrFun (hβ₁1 i s) a') b'
    have e2 := congrFun (congrFun (hβ1 i s) a') b'
    simp only [Matrix.map_apply] at e1 e2
    show ‖((β₁ i s).val a' b' : Ql l) - ((β i s).val a' b' : Ql l)‖ < 1
    rw [e1, e2]
    split_ifs
    · exact hPr.cong _ (hδkp i s) _ _
    · exact hPr.cong _ (hδkp i s) _ _
  · obtain ⟨B', b, b', s, hdom, hs⟩ := hLF0 (ι × Bool) (fun p => w p.1 p.2) (fun p => kk p.1 p.2)
      (fun p => ⟨fkk p.1 p.2, δ p.1 p.2, hkk p.1 p.2⟩)
    exact ⟨B', b, b', fun i t => s (i, t), hdom, fun i t => hs (i, t)⟩
  · obtain ⟨B', b, b', s, hdom, hs⟩ := hLF1 (ι × Bool) (fun p => w p.1 p.2) (fun p => kk p.1 p.2)
      (fun p => ⟨fkk p.1 p.2, δ p.1 p.2, hkk p.1 p.2⟩)
    exact ⟨B', b, b', fun i t => s (i, t), hdom, fun i t => hs (i, t)⟩
  · intro i s
    exact hNT (w i s) (kk i s) (fkk i s) (locKk i s)
  · intro i s k g hg
    have hgN : g ∈ Gal Nf := ((hP i).2.2 ⟨hg.1, hkpL' hg.2⟩).2
    have hg' : (δ i s)⁻¹ * g * δ i s ∈ Dec (D.Pw (w i s)) ⊓ Gal Nf :=
      ⟨dec_conj (hPδ i s) hg.1, nrm_conj hNn (δ i s) hgN⟩
    exact hCg l (n₀ * mC) E (c₁ + 1) (β i s) _ (hLX (w i s) k _ hg') (hNX (w i s) k _ hg')

end FrameOfConjugatedEmbedding
end FramedDeformation
end
end
