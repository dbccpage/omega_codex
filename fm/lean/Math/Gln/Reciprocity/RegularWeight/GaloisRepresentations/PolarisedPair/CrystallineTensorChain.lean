import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.LocalChainTensor
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

def localTensorRep (a : LRep p n) (b : LRep p m) : LRep p (n * m) := fun g => W.krG (a g) (b g)

theorem localTensor_val (a : LRep p n) (b : LRep p m) (g : Γ p) : (localTensorRep a b g).val = W.kr (a g).val (b g).val := rfl

theorem kronecker_entry {T : Type} [CommRing T] (X : Matrix (Fin n) (Fin n) T) (Y : Matrix (Fin m) (Fin m) T)
    (u v : Fin (n * m)) : W.kr X Y u v = X (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 *
      Y (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2 := rfl

theorem norm_one_le (i k : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (Qp p)) i k‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem sc_le {x y d d' : Qp p} {ε : ℝ} (hd : ‖d‖ ≤ 1) (hx : ‖x - d‖ ≤ ε) (hy : ‖y - d'‖ ≤ ε) (hy1 : ‖y‖ ≤ 1) :
    ‖x * y - d * d'‖ ≤ ε := by
  have e : x * y - d * d' = (x - d) * y + d * (y - d') := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy1).trans hx
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hy

theorem norm_kr_sub_one_entry_le {X : Matrix (Fin n) (Fin n) (Qp p)} {Y : Matrix (Fin m) (Fin m) (Qp p)} {ε : ℝ}
    (hX : ∀ i k, ‖(X - 1) i k‖ ≤ ε) (hY : ∀ i k, ‖(Y - 1) i k‖ ≤ ε) (hY1 : ∀ i k, ‖Y i k‖ ≤ 1)
    (u v : Fin (n * m)) : ‖(W.kr X Y - 1) u v‖ ≤ ε := by
  rw [← W.finKronecker_one₃, Matrix.sub_apply, kronecker_entry, kronecker_entry]
  exact sc_le (norm_one_le _ _) (by rw [← Matrix.sub_apply]; exact hX _ _) (by rw [← Matrix.sub_apply]; exact hY _ _)
    (hY1 _ _)

theorem norm_kr_entry_le_one {X : Matrix (Fin n) (Fin n) (Qp p)} {Y : Matrix (Fin m) (Fin m) (Qp p)}
    (hX : ∀ i k, ‖X i k‖ ≤ 1) (hY : ∀ i k, ‖Y i k‖ ≤ 1) (u v : Fin (n * m)) : ‖W.kr X Y u v‖ ≤ 1 := by
  rw [kronecker_entry, norm_mul]; exact mul_le_one₀ (hX _ _) (norm_nonneg _) (hY _ _)

theorem integral_localTensor {H : Subgroup (Γ p)} {a : LRep p n} {b : LRep p m} (ha : IsIntegralRepOn H a) (hb : IsIntegralRepOn H b) :
    IsIntegralRepOn H (localTensorRep a b) := fun g hg u v => by rw [localTensor_val]; exact norm_kr_entry_le_one (ha g hg) (hb g hg) u v

theorem crystalline_deRham_hodgeTate_restrict_open (L : T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {a : LRep p n} (hH : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) :
    (Crys H a → Crys H' a) ∧ (DeR H a → DeR H' a) ∧ (IsHodgeTateLocal H a → ∀ γ M, HasHT H a γ M → HasHT H' a γ M) := by
  have R := L.res n H H' a a 1 1 ho (fun g hg => by simpa using hH hg) (fun g _ => by simp)
  exact ⟨R.1, R.2.2.1, fun h γ M hM => ((R.2.2.2.1 h).2 γ M).1 (by simpa using hM)⟩

structure Good (H₀ : Subgroup (Γ p)) (b : LRep p m) : Prop where
  crys : Crys H₀ b
  int : IsIntegralRepOn H₀ b
  cong : ∀ g ∈ H₀, ∀ i k, ‖((b g).val - 1) i k‖ ≤ ‖(p : Qp p)‖
  equi : ∀ ε > (0 : ℝ), ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H₀ → ∀ i k, ‖((b g).val - 1) i k‖ ≤ ε

theorem open_of_crys {H : Subgroup (Γ p)} {a : LRep p n} (h : Crys H a) : IsOpen (H : Set (Γ p)) := h.1.1

theorem conjStep_localTensor (L : T.HodgeTateDeRhamProperties p) {H₀ : Subgroup (Γ p)} {b : LRep p m} (hb : Good H₀ b) {a a' : LRep p n}
    (h : ConjStep a a') : ConjStep (localTensorRep a b) (localTensorRep a' b) := by
  obtain ⟨H, X, c, i, i', e⟩ := h
  have ho : IsOpen ((H ⊓ H₀ : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact (open_of_crys c).inter (open_of_crys hb.crys)
  refine ⟨H ⊓ H₀, W.krG X 1, (L.tens n m _ a b _ fun g _ => localTensor_val a b g).1 ((crystalline_deRham_hodgeTate_restrict_open L inf_le_left ho).1 c)
    ((crystalline_deRham_hodgeTate_restrict_open L inf_le_right ho).1 hb.crys), integral_localTensor (fun g hg => i g hg.1) (fun g hg => hb.int g hg.2),
    integral_localTensor (fun g hg => i' g hg.1) (fun g hg => hb.int g hg.2), fun g hg => Units.ext ?_⟩
  rw [localTensor_val, e g hg.1, Units.val_mul, Units.val_mul]
  show _ = W.kr X.val 1 * W.kr (a g).val (b g).val * W.kr X⁻¹.val (1 : GL (Fin m) (Qp p))⁻¹.val
  simp [W.finKronecker_mul₃]

theorem familyStep_localTensor (L : T.HodgeTateDeRhamProperties p) {H₀ : Subgroup (Γ p)} {b : LRep p m} (hb : Good H₀ b) {a a' : LRep p n}
    (h : FamStep a a') : FamStep (localTensorRep a b) (localTensorRep a' b) := by
  obtain ⟨H, X, 𝒜, r, M, x, y, d, cl, mem, cg, eq, cr, rx, ry⟩ := h
  have ho : IsOpen ((H ⊓ H₀ : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact (open_of_crys (cr x).1).inter (open_of_crys hb.crys)
  have cb := (crystalline_deRham_hodgeTate_restrict_open L (a := b) inf_le_right ho).1 hb.crys
  have hHT : IsHodgeTateLocal (H ⊓ H₀) b := L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ cb)
  refine ⟨H ⊓ H₀, X, 𝒜, fun x => localTensorRep (r x) b,
    fun γ => (M γ).bind fun a => (Classical.choose (hHT.2 γ)).map (a + ·), x, y, d, cl,
    fun g hg u v => ?_, fun x g hg u v => ?_, fun ε hε => ?_, fun x => ?_, congrArg (fun a => localTensorRep a b) rx, congrArg (fun a => localTensorRep a b) ry⟩
  · have e : (fun x => (((localTensorRep (r x) b g).val u v : Qp p) : ℂ_[p])) =
        (b g).val (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm v).2 •
          fun x => (((r x g).val (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1 : Qp p) : ℂ_[p]) :=
      funext fun x => by
        rw [Pi.smul_apply, Algebra.smul_def, UniformSpace.Completion.algebraMap_def,
          ← UniformSpace.Completion.coe_mul, localTensor_val, kronecker_entry, mul_comm]; rfl
    rw [e]; exact 𝒜.smul_mem (mem g hg.1 _ _) _
  · rw [localTensor_val]; exact norm_kr_sub_one_entry_le (cg x g hg.1) (hb.cong g hg.2) (hb.int g hg.2) u v
  · obtain ⟨U, hU, hu⟩ := eq ε hε
    obtain ⟨V, hV, hv⟩ := hb.equi ε hε
    refine ⟨U ⊓ V, by rw [Subgroup.coe_inf]; exact hU.inter hV, fun g hg hg' x u v => ?_⟩
    rw [localTensor_val]; exact norm_kr_sub_one_entry_le (hu g hg.1 hg'.1 x) (hv g hg.2 hg'.2) (hb.int g hg'.2) u v
  · obtain ⟨c, dr, ht⟩ := cr x
    have R := crystalline_deRham_hodgeTate_restrict_open L (a := r x) inf_le_left ho
    have T := L.tens n m (H ⊓ H₀) (r x) b _ fun g _ => localTensor_val (r x) b g
    have hx : IsHodgeTateLocal (H ⊓ H₀) (r x) := L.hodgeTateOfDeRham _ _ _ (R.2.1 dr)
    exact ⟨T.1 (R.1 c) cb, T.2.1 (R.2.1 dr) (L.cris_dR _ _ _ cb), fun γ => (T.2.2 hx hHT).2 γ _ _
      (R.2.2 (L.hodgeTateOfDeRham _ _ _ dr) γ _ (ht γ)) (Classical.choose_spec (hHT.2 γ)).2⟩

theorem rel_localTensor (L : T.HodgeTateDeRhamProperties p) {H₀ : Subgroup (Γ p)} {b : LRep p m} (hb : Good H₀ b) {a a' : LRep p n}
    (h : Rel a a') : Rel (localTensorRep a b) (localTensorRep a' b) :=
  by
  unfold PadicHodge.Rel at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (Or.imp (conjStep_localTensor L hb) (familyStep_localTensor L hb) s)

end DeRhamReciprocity.LocalChainTensor
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.LocalRelationTensor
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem near_one {b : LRep p m} {H : Subgroup (Γ p)} (hb : IsRepL H b) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ i k, ‖((b g).val - 1) i k‖ ≤ ε := by
  have h1 : b 1 = 1 := mul_eq_left.1 (by rw [← hb.2.1 1 H.one_mem 1 H.one_mem, one_mul])
  have hc : ContinuousAt (fun g => (b g).val) 1 := hb.2.2.continuousAt (hb.1.mem_nhds H.one_mem)
  have S : {g : Γ p | ∀ i k, ‖((b g).val - 1) i k‖ ≤ ε} ∈ nhds (1 : Γ p) := by
    simp only [Set.ofPred_forall]
    refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun k => ?_
    have hik : ContinuousAt (fun g => (b g).val i k) 1 :=
      ((continuous_apply (A := fun _ : Fin m => Qp p) k).comp
        (continuous_apply (A := fun _ : Fin m => Fin m → Qp p) i)).continuousAt.comp hc
    refine Filter.mem_of_superset (hik.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε)) fun g hg => ?_
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h1] at hg
    simpa [Matrix.sub_apply] using hg
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 S
  exact ⟨E.fixingSubgroup, by have := hE; exact E.fixingSubgroup_isOpen, fun g hg _ => hs hg⟩

theorem good {A : Rep m (Ol p)} {j : Qb →+* Ql p} {P : Ideal Zb} {k : Fld} (hj : Ind j P)
    (c : PadicHodge.D.cris m p k P A) : ∃ H₀, LocalChainTensor.Good H₀ (localPullbackRep j A) := by
  have hc : Crys (localGaloisComap j k P) (localPullbackRep j A) := c.2 j hj
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨U, hU, hu⟩ := near_one hc.1 _ hp
  have ho : IsOpen ((localGaloisComap j k P ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact hc.1.1.inter hU
  exact ⟨_, (LocalChainTensor.crystalline_deRham_hodgeTate_restrict_open (local_admissibility_laws p) inf_le_left ho).1 hc, fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _),
    fun g hg => hu g hg.2 hg.1, fun ε hε => (near_one hc.1 ε hε).imp fun V h => ⟨h.1, fun g hg hg' => h.2 g hg hg'.1⟩⟩

theorem pullback_tensor_eq_localTensor (j : Qb →+* Ql p) (r : Rep n (Ol p)) (w : Rep m (Ol p)) :
    localPullbackRep j (PolarisedDeformation.tn r w) = LocalChainTensor.localTensorRep (localPullbackRep j r) (localPullbackRep j w) :=
  funext fun g => Units.ext (PolarisedDeformation.kf.localPullback_tensorRep_val j r w g)

theorem isConnectedOverP_tensor {ρ B : Rep n (Ol p)} {A : Rep m (Ol p)} {K : Fld} (h : DeRhamReciprocity.IsConnectedOverP B ρ)
    (hA : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P A) : DeRhamReciprocity.IsConnectedOverP (PolarisedDeformation.tn B A) (PolarisedDeformation.tn ρ A) :=
  fun P j hP hp hj => by
    obtain ⟨k, -, -, c⟩ := hA P hP hp
    obtain ⟨H₀, g⟩ := good hj c
    rw [pullback_tensor_eq_localTensor, pullback_tensor_eq_localTensor]
    exact LocalChainTensor.rel_localTensor (local_admissibility_laws p) g (h P j hP hp hj)

end DeRhamReciprocity.LocalRelationTensor
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.CrystallineTensorStep
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem loc_le {K k : Fld} {P : Ideal Zb} (h : K ≤ k) : loc k P ≤ Gal K :=
  inf_le_right.trans (IntermediateField.fixingSubgroup_antitone h)

theorem loc_mono {k k' : Fld} {P : Ideal Zb} (h : k ≤ k') : loc k' P ≤ loc k P :=
  inf_le_inf_left _ (IntermediateField.fixingSubgroup_antitone h)

theorem isRep_mono {H H' : Subgroup G} {ρ : Rep n (Ol p)} (h : IsRep H ρ) (e : H' ≤ H) : IsRep H' ρ :=
  ⟨fun a ha b hb => h.1 a (e ha) b (e hb), h.2.mono e⟩

theorem iso_refl {H : Subgroup G} (ρ : Rep n (Ol p)) : Iso H (gen ρ) (gen ρ) := ⟨1, fun _ _ => by simp⟩

theorem iso_symm {H : Subgroup G} {ρ ρ' : Rep n (Ol p)} (h : Iso H (gen ρ) (gen ρ')) : Iso H (gen ρ') (gen ρ) := by
  obtain ⟨X, e⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [e g hg]; group⟩

theorem isPotCrystallineWithWeights_res {K L : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {ρ : Rep n (Ol p)} (fK : FiniteDimensional ℚ K)
    (fL : FiniteDimensional ℚ L) (KL : K ≤ L) (hρ : IsRep (Gal K) ρ) (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ ρ) : DeRhamReciprocity.IsPotCrystallineWithWeights L μ ρ :=
  fun P hP hp => by
    obtain ⟨⟨k, hk, fk, c⟩, d⟩ := h P hP hp
    have := fk
    exact ⟨⟨k ⊔ L, le_sup_right, inferInstance, (PadicHodge.laws'.res n p k (k ⊔ L) P ρ ρ ⟨fk, hP, hp⟩
      ⟨inferInstance, hP, hp⟩ (loc_mono le_sup_left) (isRep_mono hρ (loc_le hk))
      (isRep_mono hρ (loc_le (hk.trans le_sup_left))) (iso_refl ρ)).1 c⟩,
      (PadicHodge.laws'.res n p K L P ρ ρ ⟨fK, hP, hp⟩ ⟨fL, hP, hp⟩ (loc_mono KL) (isRep_mono hρ (loc_le le_rfl))
        (isRep_mono hρ (loc_le KL)) (iso_refl ρ)).2 μ d⟩

theorem isPotCrystallineWithWeights_iso {K : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {ρ ρ' : Rep n (Ol p)} (fK : FiniteDimensional ℚ K)
    (hρ : IsRep (Gal K) ρ) (hρ' : IsRep (Gal K) ρ') (hX : Iso (Gal K) (gen ρ) (gen ρ')) (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ ρ) :
    DeRhamReciprocity.IsPotCrystallineWithWeights K μ ρ' := fun P hP hp => by
  obtain ⟨⟨k, hk, fk, c⟩, d⟩ := h P hP hp
  obtain ⟨X, e⟩ := hX
  exact ⟨⟨k, hk, fk, (PadicHodge.laws'.res n p k k P ρ ρ' ⟨fk, hP, hp⟩ ⟨fk, hP, hp⟩ le_rfl (isRep_mono hρ (loc_le hk))
      (isRep_mono hρ' (loc_le hk)) ⟨X, fun g hg => e g (loc_le hk hg)⟩).1 c⟩,
    (PadicHodge.laws'.res n p K K P ρ ρ' ⟨fK, hP, hp⟩ ⟨fK, hP, hp⟩ le_rfl (isRep_mono hρ (loc_le le_rfl))
      (isRep_mono hρ' (loc_le le_rfl)) ⟨X, fun g hg => e g (loc_le le_rfl hg)⟩).2 μ d⟩

theorem isPotCrystallineWithWeights_tn {K : Fld} {μ ν : LocalLiftingRing.HodgeTateWeightFamily p} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)} (hρ : IsRep (Gal K) ρ)
    (hA : IsRep (Gal K) A) (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ ρ) (h' : DeRhamReciprocity.IsPotCrystallineWithWeights K ν A) :
    DeRhamReciprocity.IsPotCrystallineWithWeights K (fun j => PolarisedDeformation.multisetSumset (μ j) (ν j)) (PolarisedDeformation.tn ρ A) := fun P hP hp => by
  obtain ⟨⟨k1, h1, f1, c1⟩, d1⟩ := h P hP hp
  obtain ⟨⟨k2, h2, f2, c2⟩, d2⟩ := h' P hP hp
  have := f1
  have := f2
  have e1 := (PadicHodge.laws'.res n p k1 (k1 ⊔ k2) P ρ ρ ⟨f1, hP, hp⟩ ⟨inferInstance, hP, hp⟩ (loc_mono le_sup_left)
    (isRep_mono hρ (loc_le h1)) (isRep_mono hρ (loc_le (h1.trans le_sup_left))) (iso_refl ρ)).1 c1
  have e2 := (PadicHodge.laws'.res m p k2 (k1 ⊔ k2) P A A ⟨f2, hP, hp⟩ ⟨inferInstance, hP, hp⟩ (loc_mono le_sup_right)
    (isRep_mono hA (loc_le h2)) (isRep_mono hA (loc_le (h2.trans le_sup_right))) (iso_refl A)).1 c2
  exact ⟨⟨k1 ⊔ k2, h1.trans le_sup_left, inferInstance, PolarisedDeformation.kf.crystalline_tensorRep e1 e2⟩, PolarisedDeformation.kf.deRham_tensor d1 d2⟩

theorem step {K : Fld} {μ : LocalLiftingRing.HodgeTateWeightFamily p} {ρ ρ' : Rep n (Ol p)} (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ ρ) (hX : Iso (Gal K) (gen ρ) (gen ρ'))
    (P : Ideal Zb) (j : Qb →+* Ql p) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : Ind j P) :
    ConjStep (localPullbackRep j ρ) (localPullbackRep j ρ') := by
  obtain ⟨⟨k, hk, -, c⟩, -⟩ := h P hP hp
  obtain ⟨X, e⟩ := hX
  exact ⟨localGaloisComap j k P, X, c.2 j hj, fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _), fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _),
    fun g hg => e (res j g) (loc_le hk (Subgroup.mem_comap.1 hg))⟩

end DeRhamReciprocity.CrystallineTensorStep
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace DeRhamReciprocity
theorem potentiallyCrystallineLaws_holds : PotentiallyCrystallineLaws := by
  intro p n _ K ρ B μ hK rρ rB pρ pB rel
  have fK : FiniteDimensional ℚ K := hK.1.fd
  refine ⟨fun L KL hL => ⟨CrystallineTensorStep.isPotCrystallineWithWeights_res fK hL.1.fd KL rρ pρ, CrystallineTensorStep.isPotCrystallineWithWeights_res fK hL.1.fd KL rB pB, rel⟩,
    fun m A ν rA pA => ⟨CrystallineTensorStep.isPotCrystallineWithWeights_tn rρ rA pρ pA, CrystallineTensorStep.isPotCrystallineWithWeights_tn rB rA pB pA,
      LocalRelationTensor.isConnectedOverP_tensor rel fun P hP hp => (pA P hP hp).1⟩, fun ρ' B' rρ' rB' iρ iB => ?_⟩
  have pρ' := CrystallineTensorStep.isPotCrystallineWithWeights_iso fK rρ rρ' iρ pρ
  have pB' := CrystallineTensorStep.isPotCrystallineWithWeights_iso fK rB rB' iB pB
  exact ⟨pρ', pB', fun P j hP hp hj => Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Or.inl (CrystallineTensorStep.step pB' (CrystallineTensorStep.iso_symm iB) P j hP hp hj)))
    (Relation.ReflTransGen.trans (rel P j hP hp hj)
      (Relation.ReflTransGen.single (Or.inl (CrystallineTensorStep.step pρ iρ P j hP hp hj))))⟩
end DeRhamReciprocity

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace FlagRescalingStatements

def grd {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k := fun i j => if l i = l j then M i j else 0
def gradedForm {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k := fun i j => if l i + l j = 0 then M i j else 0

def ExistsStableSelfDualFlag : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ) (s : Γ →* GL (Fin n) k),
    (∀ g i j, l j < l i → (Q⁻¹ * r g * Q).val i j = 0) ∧
    (∀ i j, l i + l j < 0 → (Q.valᵀ * X * Q.val) i j = 0) ∧
    (∀ g, (s g).val = grd l (Q⁻¹ * r g * Q).val) ∧ (gradedForm l (Q.valᵀ * X * Q.val)).det ≠ 0 ∧
    PairingNormalForm s (gradedForm l (Q.valᵀ * X * Q.val))

def ExistsFlagGradedSemisimple : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin n) k),
  ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ) (s : Γ →* GL (Fin n) k),
    (∀ g i j, l j < l i → (Q⁻¹ * r g * Q).val i j = 0) ∧ (∀ g, (s g).val = grd l (Q⁻¹ * r g * Q).val) ∧
    ∀ V : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V, (s g).val *ᵥ v ∈ V) →
      ∃ V' : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V', (s g).val *ᵥ v ∈ V') ∧ IsCompl V V'

def SmithV : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [ValuationRing O] (n : ℕ)
  (A : Matrix (Fin n) (Fin n) O), ∃ (U V : GL (Fin n) O) (d : Fin n → O), A = U.val * Matrix.diagonal d * V.val

def UniformBoundBelowOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (f : G → Ql p), ContinuousOn f (Gal K) →
  (∀ g ∈ Gal K, ‖f g‖ < 1) → ∃ w : Ql p, w ≠ 0 ∧ ‖w‖ < 1 ∧ ∀ g ∈ Gal K, ‖f g‖ ≤ ‖w‖

def SdL : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (e : ℤ) (c : G) (R : Rep n (Ol p)), Fd K → GreenbergWilesCohomology.Conj c →
  IsRep (Gal K) R → IsSymmetricallyPolarised K e R → ∃ (S : Rep n (Ol p)) (X : GL (Fin n) (Ol p)),
    IsRep (Gal K) S ∧ Iso (Gal K) (gen R) (gen S) ∧ IsSymmetricUnimodularPairing K e c S X

def LatticeRescalingAlongFlag : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) (S : Rep n (Ol p)) (X : Matrix (Fin n) (Fin n) (Ol p))
  (Q : GL (Fin n) (kl p)) (l : Fin n → ℤ), IsRep (Gal K) S →
  (∀ g ∈ Gal K, ∀ i j, l j < l i → (Q⁻¹ * red S g * Q).val i j = 0) →
  (∀ i j, l i + l j < 0 → (Q.valᵀ * X.map (residue (Ol p)) * Q.val) i j = 0) →
  ∃ (P : GL (Fin n) (Ql p)) (S' : Rep n (Ol p)) (X' : Matrix (Fin n) (Fin n) (Ol p)),
    IsRep (Gal K) S' ∧ (∀ g ∈ Gal K, gen S' g = P⁻¹ * gen S g * P) ∧
    (∀ g ∈ Gal K, (red S' g).val = grd l (Q⁻¹ * red S g * Q).val) ∧
    X'.map (algebraMap (Ol p) (Ql p)) = P.valᵀ * X.map (algebraMap (Ol p) (Ql p)) * P.val ∧
    X'.map (residue (Ol p)) = gradedForm l (Q.valᵀ * X.map (residue (Ol p)) * Q.val)

end FlagRescalingStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace ConjugationLatticeValues
variable {p n : ℕ} [Fact p.Prime]

theorem conj_mul_mul_mem_gal {K : Fld} (hK : Fd K) {c g : G} (hc : GreenbergWilesCohomology.Conj c) (hg : g ∈ Gal K) : c * g * c ∈ Gal K := by
  have cm := hK.1
  have hc' : c ∈ Gal (kp K) := mem_Gal.2 fun x hx => by
    have h2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
    rw [IntermediateField.mem_fixedField_iff] at h2
    exact h2 c (Subgroup.subset_closure hc)
  have hle : Gal K ≤ Gal (kp K) := Gal_anti cm.le
  have n1 : c ∉ Gal K := cm.cx c hc
  have n2 : c * g ∉ Gal K := fun h => n1 (by
    have := (Gal K).mul_mem h ((Gal K).inv_mem hg)
    simpa using this)
  exact cm.two _ ((Gal (kp K)).mul_mem hc' (hle hg)) _ hc' n2 n1

theorem cc_one {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun x => φ.injective ?_
  show φ (c (c x)) = φ x
  rw [hφ, hφ]; simp

theorem conj_conj_of_complexConj {c : G} (hc : GreenbergWilesCohomology.Conj c) (g : G) : c * (c * g * c) * c = g := by
  have h := cc_one hc
  calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
    _ = g := by rw [h, one_mul, mul_one]

theorem rep_one {H : Subgroup G} {S : Rep n (Ol p)} (h : IsRep H S) : S 1 = 1 := by
  have e := h.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at e
  have : S 1 * S 1 = S 1 * 1 := by rw [mul_one]; exact e.symm
  exact mul_left_cancel this

def reductionHom₂ (H : Subgroup G) (S : Rep n (Ol p)) (h : IsRep H S) : H →* GL (Fin n) (kl p) where
  toFun g := red S g
  map_one' := by simp [red, rep_one h]
  map_mul' a b := by
    show red S (a * b : G) = red S a * red S b
    simp [red, h.1 a a.2 b b.2]

theorem reductionHom_apply (H : Subgroup G) (S : Rep n (Ol p)) (h : IsRep H S) (g : H) : reductionHom₂ H S h g = red S g := rfl

theorem eps_mem (g : G) (e : ℤ) : eps p g ^ e ∈ Ol p := by
  rw [mem_padicClosureIntegers_iff_norm_le_one₂, norm_zpow, AutomorphicRepresentationsGL.La.norm_eps, one_zpow]

def cyclotomicPowInteger (g : G) (e : ℤ) : Ol p := ⟨eps p g ^ e, eps_mem g e⟩

theorem cyclotomicPowInteger_unit (g : G) (e : ℤ) : IsUnit (cyclotomicPowInteger (p := p) g e) := by
  have h1 : ‖eps p g ^ e‖ = 1 := by rw [norm_zpow, AutomorphicRepresentationsGL.La.norm_eps, one_zpow]
  have h2 : (eps p g ^ e)⁻¹ ∈ Ol p := by rw [mem_padicClosureIntegers_iff_norm_le_one₂, norm_inv, h1, inv_one]
  have h0 : eps p g ^ e ≠ 0 := by intro z; rw [z, norm_zero] at h1; exact zero_ne_one h1
  have hm : cyclotomicPowInteger (p := p) g e * ⟨_, h2⟩ = 1 := by
    apply Subtype.ext
    show eps p g ^ e * (eps p g ^ e)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  exact isUnit_iff_exists_inv.2 ⟨_, hm⟩

theorem algebraMap_integers_injective₃ : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective

theorem matrix_map_algebraMap_injective {A B : Matrix (Fin n) (Fin n) (Ol p)}
    (h : A.map (algebraMap (Ol p) (Ql p)) = B.map (algebraMap (Ol p) (Ql p))) : A = B :=
  Matrix.map_injective algebraMap_integers_injective₃ h

theorem gen_val (S : Rep n (Ol p)) (g : G) : (gen S g).val = (S g).val.map (algebraMap (Ol p) (Ql p)) := rfl
theorem red_val (S : Rep n (Ol p)) (g : G) : (red S g).val = (S g).val.map (residue (Ol p)) := rfl

end ConjugationLatticeValues
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace IntegralPairingConjugation
open FlagRescalingStatements ConjugationLatticeValues
variable {p n : ℕ} [Fact p.Prime]

theorem map_smul_mat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A)
    (M : Matrix (Fin n) (Fin n) A) : (a • M).map f = f a • M.map f := by
  ext i j; simp

theorem pair_O {K : Fld} {e : ℤ} {c : G} {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X)
    {g : G} (hg : g ∈ Gal K) :
    cyclotomicPowInteger (p := p) g e • ((S g).valᵀ * X.val * (S (c * g * c)).val) = X.val := by
  apply matrix_map_algebraMap_injective
  have := h.2 g hg
  rw [gen_val, gen_val] at this
  rw [map_smul_mat, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  exact this

theorem pair_k {K : Fld} {e : ℤ} {c : G} {S : Rep n (Ol p)} {X : GL (Fin n) (Ol p)} (h : IsSymmetricUnimodularPairing K e c S X)
    {g : G} (hg : g ∈ Gal K) : residue (Ol p) (cyclotomicPowInteger (p := p) g e) • ((red S g).valᵀ * X.val.map (residue (Ol p)) *
      (red S (c * g * c)).val) = X.val.map (residue (Ol p)) := by
  have := congrArg (fun M => M.map (residue (Ol p))) (pair_O h hg)
  simp only [map_smul_mat, Matrix.map_mul, Matrix.transpose_map] at this
  rw [red_val, red_val]
  exact this

theorem det_unit_map (X : GL (Fin n) (Ol p)) : (X.val.map (residue (Ol p))).det ≠ 0 := by
  have hu : IsUnit X.val.det := Matrix.isUnit_det_of_left_inverse (Units.inv_mul X)
  show ((residue (Ol p)).mapMatrix X.val).det ≠ 0
  rw [← RingHom.map_det]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu

theorem unit_of_map {X : Matrix (Fin n) (Fin n) (Ol p)} (h : (X.map (residue (Ol p))).det ≠ 0) :
    IsUnit X.det := by
  change ((residue (Ol p)).mapMatrix X).det ≠ 0 at h
  rw [← RingHom.map_det] at h
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 h

theorem pair_conj {K : Fld} {e : ℤ} {c : G} {S S' : Rep n (Ol p)} {X : GL (Fin n) (Ol p)}
    {X' : Matrix (Fin n) (Fin n) (Ol p)} {P : GL (Fin n) (Ql p)} (hK : Fd K) (hc : GreenbergWilesCohomology.Conj c)
    (h : IsSymmetricUnimodularPairing K e c S X) (hgen : ∀ g ∈ Gal K, gen S' g = P⁻¹ * gen S g * P)
    (hXa : X'.map (algebraMap (Ol p) (Ql p)) = P.valᵀ * X.val.map (algebraMap (Ol p) (Ql p)) * P.val) :
    Pair K e c S' (X'.map (algebraMap (Ol p) (Ql p))) := by
  intro g hg
  have hp := h.2 g hg
  rw [hgen g hg, hgen _ (conj_mul_mul_mem_gal hK hc hg), hXa]
  have e1 : P.val * (P⁻¹ : GL (Fin n) (Ql p)).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e2 : (P⁻¹ : GL (Fin n) (Ql p)).valᵀ * P.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, e1, Matrix.transpose_one]
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((P⁻¹ : GL (Fin n) (Ql p)).valᵀ) (P.valᵀ), e2, Matrix.one_mul,
    ← Matrix.mul_assoc P.val ((P⁻¹ : GL (Fin n) (Ql p)).val), e1, Matrix.one_mul]
  conv_rhs => rw [← hp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem exists_normalForm_lattice_of_flag (hF : ExistsStableSelfDualFlag) (hR : LatticeRescalingAlongFlag) (hS : SdL) : NFe := by
  intro p n _ K e c R hK hc hR0 hP
  obtain ⟨S, X, hSr, hiso, hX⟩ := hS p n K e c R hK hc hR0 hP
  have hsym : (X.val.map (residue (Ol p)))ᵀ = X.val.map (residue (Ol p)) := by
    rw [← Matrix.transpose_map, hX.1]
  obtain ⟨Q, l, s, hst, hpz, hs, hdet, hnf⟩ := hF (kl p) n (Gal K)
    (fun g => ⟨c * g * c, conj_mul_mul_mem_gal hK hc g.2⟩) (fun g => residue (Ol p) (cyclotomicPowInteger (p := p) g.1 e))
    (reductionHom₂ (Gal K) S hSr) (X.val.map (residue (Ol p))) (fun g => Subtype.ext (conj_conj_of_complexConj hc g.1)) hsym
    (det_unit_map X) (fun g => (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (cyclotomicPowInteger_unit _ _))
    (fun g => pair_k hX g.2)
  obtain ⟨P, S', X', hS'r, hgen, hred, hXa, hXr⟩ := hR p n K S X.val Q l hSr
    (fun g hg i j h => hst ⟨g, hg⟩ i j h) hpz
  have hdX : IsUnit X'.det := unit_of_map (by rw [hXr]; exact hdet)
  have hX'sym : X'ᵀ = X' := by
    apply matrix_map_algebraMap_injective
    rw [Matrix.transpose_map, hXa, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.transpose_map, hX.1, Matrix.mul_assoc]
  obtain ⟨A, hA⟩ := hiso
  refine ⟨S', Matrix.GeneralLinearGroup.mk'' X' hdX, s, hS'r, ⟨P⁻¹ * A, fun h hh => ?_⟩,
    ⟨hX'sym, pair_conj hK hc hX hgen hXa⟩, fun g => ?_, ?_⟩
  · rw [hgen h hh, hA h hh]; group
  · apply Units.ext
    rw [hs g, reductionHom_apply, ← hred g g.2]
  · show PairingNormalForm s (X'.map (residue (Ol p)))
    rw [hXr]; exact hnf

end IntegralPairingConjugation
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace SemisimpleLatticeExistence
open FlagRescalingStatements ConjugationLatticeValues

theorem exists_semisimple_lattice_of_flag (hF : ExistsFlagGradedSemisimple) (hR : LatticeRescalingAlongFlag) : SSe := by
  intro p n _ K R _ hR0
  obtain ⟨Q, l, s, hst, hs, hss⟩ := hF (kl p) n (Gal K) (reductionHom₂ (Gal K) R hR0)
  obtain ⟨P, S', X', hS'r, hgen, hred, -, -⟩ := hR p n K R 0 Q l hR0
    (fun g hg i j h => hst ⟨g, hg⟩ i j h) (fun i j _ => by simp)
  have e : ∀ g : Gal K, (red S' g).val = (s g).val := fun g => by
    rw [hs g, reductionHom_apply, ← hred g g.2]
  refine ⟨S', hS'r, ⟨P⁻¹, fun h hh => by rw [hgen h hh]; group⟩, fun V hV => ?_⟩
  obtain ⟨V', hV', hc⟩ := hss V (fun g v hv => by rw [← e g]; exact hV g g.2 v hv)
  exact ⟨V', fun g hg v hv => by rw [e ⟨g, hg⟩]; exact hV' ⟨g, hg⟩ v hv, hc⟩

end SemisimpleLatticeExistence
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace ResidueLiftGL
open FlagRescalingStatements ConjugationLatticeValues
variable {p n : ℕ} [Fact p.Prime]

theorem lt_of_res {x : Ol p} (h : residue (Ol p) x = 0) : ‖(x : Ql p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
  rw [← PadicAlgCl.valuation_coe]; exact_mod_cast h

theorem norm_le (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2

theorem key_le {π x : Ql p} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (m j : ℤ) (k : ℕ) (hm : j ≤ m + k)
    (hx : ‖x‖ ≤ ‖π‖ ^ k) : ‖π ^ m * x‖ ≤ ‖π‖ ^ j := by
  have hp : 0 < ‖π‖ := norm_pos_iff.2 h0
  rw [norm_mul, norm_zpow]
  calc ‖π‖ ^ m * ‖x‖ ≤ ‖π‖ ^ m * ‖π‖ ^ k := mul_le_mul_of_nonneg_left hx (zpow_nonneg hp.le _)
    _ = ‖π‖ ^ (m + k) := by rw [zpow_add₀ hp.ne', zpow_natCast]
    _ ≤ ‖π‖ ^ j := zpow_le_zpow_right_of_le_one₀ hp h1.le hm

theorem key_lt {π x : Ql p} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (m : ℤ) (k : ℕ) (hm : 1 ≤ m + k)
    (hx : ‖x‖ ≤ ‖π‖ ^ k) : ‖π ^ m * x‖ < 1 :=
  (key_le h0 h1 m 1 k hm hx).trans_lt (by rw [zpow_one]; exact h1)

theorem key_one {π x : Ql p} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (m : ℤ) (k : ℕ) (hm : 0 ≤ m + k)
    (hx : ‖x‖ ≤ ‖π‖ ^ k) : ‖π ^ m * x‖ ≤ 1 :=
  (key_le h0 h1 m 0 k hm hx).trans (by rw [zpow_zero])

def liftGL (T : GL (Fin n) (Ql p)) (h1 : ∀ i j, T.val i j ∈ Ol p) (h2 : ∀ i j, (T⁻¹).val i j ∈ Ol p) :
    GL (Fin n) (Ol p) where
  val := Matrix.of fun i j => ⟨T.val i j, h1 i j⟩
  inv := Matrix.of fun i j => ⟨(T⁻¹).val i j, h2 i j⟩
  val_inv := by
    apply matrix_map_algebraMap_injective
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg Units.val (mul_inv_cancel T)
  inv_val := by
    apply matrix_map_algebraMap_injective
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg Units.val (inv_mul_cancel T)

theorem liftGL_map (T : GL (Fin n) (Ql p)) (h1 h2) :
    Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) (liftGL T h1 h2) = T := Units.ext (by ext i j; rfl)

theorem lift_mat (A : Matrix (Fin n) (Fin n) (kl p)) :
    ∃ B : Matrix (Fin n) (Fin n) (Ol p), B.map (residue (Ol p)) = A :=
  ⟨fun i j => (IsLocalRing.residue_surjective (A i j)).choose,
    by ext i j; exact (IsLocalRing.residue_surjective (A i j)).choose_spec⟩

theorem lift_GL (Q : GL (Fin n) (kl p)) :
    ∃ Qg : GL (Fin n) (Ol p), Matrix.GeneralLinearGroup.map (residue (Ol p)) Qg = Q := by
  obtain ⟨B, hB⟩ := lift_mat Q.val
  have hu : IsUnit B.det := IntegralPairingConjugation.unit_of_map (by
    rw [hB]; exact (Matrix.isUnit_det_of_left_inverse (Units.inv_mul Q)).ne_zero)
  exact ⟨Matrix.GeneralLinearGroup.mk'' B hu, Units.ext hB⟩

theorem root (w : Ql p) {N : ℕ} (hN : 0 < N) : ∃ π : Ql p, π ^ N = w := IsAlgClosed.exists_pow_nat_eq w hN

end ResidueLiftGL
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace DiagonalPowerMatrix
open FlagRescalingStatements ConjugationLatticeValues ResidueLiftGL
variable {p n : ℕ} [Fact p.Prime]

theorem unif_fam (hU : UniformBoundBelowOne) (K : Fld) {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → G → Ql p)
    (hc : ∀ k, ContinuousOn (F k) (Gal K)) (hb : ∀ k, ∀ g ∈ Gal K, ‖F k g‖ < 1) :
    ∃ w : Ql p, w ≠ 0 ∧ ‖w‖ < 1 ∧ ∀ k, ∀ g ∈ Gal K, ‖F k g‖ ≤ ‖w‖ := by
  choose w hw0 hw1 hw2 using fun k => hU p K (F k) (hc k) (hb k)
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖) Finset.univ_nonempty
  exact ⟨w k0, hw0 k0, hw1 k0, fun k g hg => (hw2 k g hg).trans (hk0 k (Finset.mem_univ _))⟩

theorem norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  have : ((p : ℕ) : Ql p) = (((p : ℕ) : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

def dg (π : Ql p) (h0 : π ≠ 0) (l : Fin n → ℤ) : GL (Fin n) (Ql p) where
  val := Matrix.diagonal fun i => π ^ l i
  inv := Matrix.diagonal fun i => π ^ (-l i)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
    rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]

theorem diagonalPow_conj_apply (π : Ql p) (h0 : π ≠ 0) (l : Fin n → ℤ) (T : GL (Fin n) (Ql p)) (i j : Fin n) :
    ((dg π h0 l)⁻¹ * T * dg π h0 l).val i j = π ^ (l j - l i) * T.val i j := by
  show (Matrix.diagonal (fun i => π ^ (-l i)) * T.val * Matrix.diagonal fun i => π ^ l i) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub₀ h0, zpow_neg]; ring

theorem diagonalPow_form_apply (π : Ql p) (h0 : π ≠ 0) (l : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) (Ql p)) (i j : Fin n) :
    ((dg π h0 l).valᵀ * B * (dg π h0 l).val) i j = π ^ (l i + l j) * B i j := by
  show ((Matrix.diagonal fun i => π ^ l i)ᵀ * B * Matrix.diagonal fun i => π ^ l i) i j = _
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_add₀ h0]; ring

theorem gen_mul {H : Subgroup G} {S : Rep n (Ol p)} (h : IsRep H S) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen S (a * b) = gen S a * gen S b := by
  simp [gen, h.1 a ha b hb]

theorem gen_inv {H : Subgroup G} {S : Rep n (Ol p)} (h : IsRep H S) {a : G} (ha : a ∈ H) :
    gen S a⁻¹ = (gen S a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gen_mul h (H.inv_mem ha) ha, inv_mul_cancel]
  simp [gen, rep_one h]

theorem generalLinear_map_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (Ol p) (Ql p))) :=
  fun _ _ h => Units.ext (matrix_map_algebraMap_injective (congrArg Units.val h))

end DiagonalPowerMatrix
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace RescaledLatticeReduction
open FlagRescalingStatements ConjugationLatticeValues ResidueLiftGL DiagonalPowerMatrix
variable {p n : ℕ} [Fact p.Prime]

theorem conj_map_algebraMap (Qg : GL (Fin n) (Ol p)) (S : Rep n (Ol p)) (g : G) :
    (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Qg)⁻¹ * gen S g *
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Qg =
    Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) (Qg⁻¹ * S g * Qg) := by
  rw [map_mul, map_mul, map_inv]; rfl

theorem conj_res (Qg : GL (Fin n) (Ol p)) (Q : GL (Fin n) (kl p))
    (hQg : Matrix.GeneralLinearGroup.map (residue (Ol p)) Qg = Q) (S : Rep n (Ol p)) (g : G) :
    Matrix.GeneralLinearGroup.map (residue (Ol p)) (Qg⁻¹ * S g * Qg) = Q⁻¹ * red S g * Q := by
  rw [map_mul, map_mul, map_inv, hQg]; rfl

theorem form_res (Qg : GL (Fin n) (Ol p)) (Q : GL (Fin n) (kl p))
    (hQg : Matrix.GeneralLinearGroup.map (residue (Ol p)) Qg = Q) (X : Matrix (Fin n) (Fin n) (Ol p)) :
    (Qg.valᵀ * X * Qg.val).map (residue (Ol p)) = Q.valᵀ * X.map (residue (Ol p)) * Q.val := by
  subst hQg
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl

theorem form_map_algebraMap (Qg : GL (Fin n) (Ol p)) (X : Matrix (Fin n) (Fin n) (Ol p)) :
    (Qg.valᵀ * X * Qg.val).map (algebraMap (Ol p) (Ql p)) =
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Qg).valᵀ *
        X.map (algebraMap (Ol p) (Ql p)) * (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Qg).val := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]; rfl

def fam (l : Fin n → ℤ) (T : G → Matrix (Fin n) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin n) (Ql p)) :
    Option (Fin n × Fin n × Bool) → G → Ql p
  | none => fun _ => (p : Ql p)
  | some (i, j, true) => fun g => if l j < l i then T g i j else 0
  | some (i, j, false) => fun _ => if l i + l j < 0 then B i j else 0

theorem fam_cont (K : Fld) (l : Fin n → ℤ) (T : G → Matrix (Fin n) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin n) (Ql p))
    (hT : ContinuousOn T (Gal K)) (k) : ContinuousOn (fam l T B k) (Gal K) := by
  rcases k with _ | ⟨i, j, _ | _⟩
  · exact continuousOn_const
  · exact continuousOn_const
  · by_cases h : l j < l i
    · simp only [fam, h, if_true]
      exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hT
    · simp only [fam, h, if_false]; exact continuousOn_const

theorem fam_lt (K : Fld) (l : Fin n → ℤ) (T : G → Matrix (Fin n) (Fin n) (Ql p)) (B : Matrix (Fin n) (Fin n) (Ql p))
    (hT : ∀ g ∈ Gal K, ∀ i j, l j < l i → ‖T g i j‖ < 1) (hB : ∀ i j, l i + l j < 0 → ‖B i j‖ < 1) (k) :
    ∀ g ∈ Gal K, ‖fam l T B k g‖ < 1 := by
  intro g hg
  rcases k with _ | ⟨i, j, _ | _⟩
  · exact norm_p_lt
  · by_cases h : l i + l j < 0
    · simp only [fam, h, if_true]; exact hB i j h
    · simp only [fam, h, if_false, norm_zero]; exact one_pos
  · by_cases h : l j < l i
    · simp only [fam, h, if_true]; exact hT g hg i j h
    · simp only [fam, h, if_false, norm_zero]; exact one_pos

def rescaledLatticeRep (K : Fld) (S : Rep n (Ol p)) (P : GL (Fin n) (Ql p))
    (hP : ∀ g ∈ Gal K, ∀ i j, (P⁻¹ * gen S g * P).val i j ∈ Ol p ∧ ((P⁻¹ * gen S g * P)⁻¹).val i j ∈ Ol p) :
    Rep n (Ol p) := fun g =>
  if h : g ∈ Gal K then liftGL (P⁻¹ * gen S g * P) (fun i j => (hP g h i j).1) (fun i j => (hP g h i j).2) else 1

theorem gen_rescaledLatticeRep {K : Fld} {S : Rep n (Ol p)} {P : GL (Fin n) (Ql p)}
    (hP : ∀ g ∈ Gal K, ∀ i j, (P⁻¹ * gen S g * P).val i j ∈ Ol p ∧ ((P⁻¹ * gen S g * P)⁻¹).val i j ∈ Ol p) {g : G} (h : g ∈ Gal K) :
    gen (rescaledLatticeRep K S P hP) g = P⁻¹ * gen S g * P := by
  show Matrix.GeneralLinearGroup.map _ (rescaledLatticeRep K S P hP g) = _
  unfold rescaledLatticeRep; rw [dif_pos h]; exact liftGL_map _ _ _

theorem isRep_resc {K : Fld} {S : Rep n (Ol p)} {P : GL (Fin n) (Ql p)}
    (hP : ∀ g ∈ Gal K, ∀ i j, (P⁻¹ * gen S g * P).val i j ∈ Ol p ∧ ((P⁻¹ * gen S g * P)⁻¹).val i j ∈ Ol p) (hS : IsRep (Gal K) S) :
    IsRep (Gal K) (rescaledLatticeRep K S P hP) := by
  refine ⟨fun a ha b hb => generalLinear_map_injective ?_, ?_⟩
  · rw [map_mul]
    show gen (rescaledLatticeRep K S P hP) (a * b) = gen (rescaledLatticeRep K S P hP) a * gen (rescaledLatticeRep K S P hP) b
    rw [gen_rescaledLatticeRep hP (mul_mem ha hb), gen_rescaledLatticeRep hP ha, gen_rescaledLatticeRep hP hb, gen_mul hS ha hb]; group
  · have c1 : Continuous fun M : Matrix (Fin n) (Fin n) (Ql p) => (P⁻¹).val * M * P.val :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (c1.comp_continuousOn hS.2).congr fun g hg => by
      rw [gen_rescaledLatticeRep hP hg]; simp [Units.val_mul]

def rescaledForm (π : Ql p) (l : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) (Ol p))
    (hB : ∀ i j, π ^ (l i + l j) * (B i j : Ql p) ∈ Ol p) : Matrix (Fin n) (Fin n) (Ol p) :=
  Matrix.of fun i j => ⟨_, hB i j⟩

end RescaledLatticeReduction
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace LatticeRescalingReduction
open FlagRescalingStatements ConjugationLatticeValues ResidueLiftGL DiagonalPowerMatrix RescaledLatticeReduction

theorem latticeRescalingAlongFlag_of (hU : UniformBoundBelowOne) : LatticeRescalingAlongFlag := by
  intro p n _ K S X Q l hS hst hpz
  obtain ⟨Qg, hQg⟩ := lift_GL Q
  set Qa := Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Qg with hQa
  set B := Qg.valᵀ * X * Qg.val with hB
  have sM : ∀ g ∈ Gal K, ∀ i j, l j < l i → ‖(Qa⁻¹ * gen S g * Qa).val i j‖ < 1 := by
    intro g hg i j h
    rw [hQa, conj_map_algebraMap]
    refine lt_of_res (x := (Qg⁻¹ * S g * Qg).val i j) ?_
    calc residue (Ol p) ((Qg⁻¹ * S g * Qg).val i j)
        = (Matrix.GeneralLinearGroup.map (residue (Ol p)) (Qg⁻¹ * S g * Qg)).val i j := rfl
      _ = (Q⁻¹ * red S g * Q).val i j := by rw [conj_res Qg Q hQg S g]
      _ = 0 := hst g hg i j h
  have sB : ∀ i j, l i + l j < 0 → ‖(B i j : Ql p)‖ < 1 := by
    intro i j h; apply lt_of_res
    have := congrFun (congrFun (form_res Qg Q hQg X) i) j
    rw [← hpz i j h, ← this]; rfl
  have hT : ContinuousOn (fun g => (Qa⁻¹ * gen S g * Qa).val) (Gal K) := by
    have c1 : Continuous fun M : Matrix (Fin n) (Fin n) (Ql p) => (Qa⁻¹).val * M * Qa.val :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (c1.comp_continuousOn hS.2).congr fun g _ => by simp [Units.val_mul]
  obtain ⟨w, hw0, hw1, hwb⟩ := unif_fam hU K (fam l (fun g => (Qa⁻¹ * gen S g * Qa).val) (B.map (algebraMap (Ol p) (Ql p))))
    (fam_cont K l _ _ hT) (fam_lt K l _ _ sM sB)
  have bM : ∀ g ∈ Gal K, ∀ i j, l j < l i → ‖(Qa⁻¹ * gen S g * Qa).val i j‖ ≤ ‖w‖ := fun g hg i j h => by
    simpa [fam, h] using hwb (some (i, j, true)) g hg
  have bB : ∀ i j, l i + l j < 0 → ‖(B i j : Ql p)‖ ≤ ‖w‖ := fun i j h => by
    simpa [fam, h] using hwb (some (i, j, false)) 1 (Gal K).one_mem
  set L := Finset.univ.sup fun i => (l i).natAbs with hLd
  have hL : ∀ i, -(L : ℤ) ≤ l i ∧ l i ≤ L := fun i => by
    have h1 : ((l i).natAbs : ℤ) ≤ L := by exact_mod_cast Finset.le_sup (f := fun i => (l i).natAbs) (Finset.mem_univ i)
    rw [Int.natCast_natAbs] at h1
    exact ⟨by linarith [neg_abs_le (l i)], by linarith [le_abs_self (l i)]⟩
  obtain ⟨π, hπ⟩ := root w (N := 2 * L + 1) (by omega)
  have h0 : π ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hπ; exact hw0 hπ.symm
  have hπw : ‖w‖ = ‖π‖ ^ (2 * L + 1) := by rw [← hπ, norm_pow]
  have h1 : ‖π‖ < 1 := by
    rw [hπw] at hw1; exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hw1
  set D := dg π h0 l with hD
  set P := Qa * D with hP
  have hconj : ∀ g, P⁻¹ * gen S g * P = D⁻¹ * (Qa⁻¹ * gen S g * Qa) * D := fun g => by
    rw [hP]; group
  have ent : ∀ g i j, (P⁻¹ * gen S g * P).val i j = π ^ (l j - l i) * (Qa⁻¹ * gen S g * Qa).val i j :=
    fun g i j => by rw [hconj, hD, diagonalPow_conj_apply]
  have intT : ∀ g i j, ‖(Qa⁻¹ * gen S g * Qa).val i j‖ ≤ 1 := fun g i j => by
    rw [hQa, conj_map_algebraMap]; exact norm_le ((Qg⁻¹ * S g * Qg).val i j)
  have hb2 : ∀ i j, l i - l j ≤ 2 * (L : ℤ) := fun i j => by have := hL i; have := hL j; omega
  have le1 : ∀ g ∈ Gal K, ∀ i j, ‖(P⁻¹ * gen S g * P).val i j‖ ≤ 1 := by
    intro g hg i j; rw [ent]
    by_cases h : l j < l i
    · exact key_one h0 h1 _ (2 * L + 1) (by have := hb2 i j; push_cast; omega) (by rw [← hπw]; exact bM g hg i j h)
    · exact key_one h0 h1 _ 0 (by push_cast; omega) (by rw [pow_zero]; exact intT g i j)
  have lt1 : ∀ g ∈ Gal K, ∀ i j, l i ≠ l j → ‖(P⁻¹ * gen S g * P).val i j‖ < 1 := by
    intro g hg i j hne; rw [ent]
    by_cases h : l j < l i
    · exact key_lt h0 h1 _ (2 * L + 1) (by have := hb2 i j; push_cast; omega) (by rw [← hπw]; exact bM g hg i j h)
    · exact key_lt h0 h1 _ 0 (by push_cast; omega) (by rw [pow_zero]; exact intT g i j)
  have hinv : ∀ g ∈ Gal K, (P⁻¹ * gen S g * P)⁻¹ = P⁻¹ * gen S g⁻¹ * P := fun g hg => by
    rw [gen_inv hS hg]; group
  have hPi : ∀ g ∈ Gal K, ∀ i j, (P⁻¹ * gen S g * P).val i j ∈ Ol p ∧ ((P⁻¹ * gen S g * P)⁻¹).val i j ∈ Ol p :=
    fun g hg i j => ⟨mem_padicClosureIntegers_iff_norm_le_one₂.2 (le1 g hg i j), by rw [hinv g hg]; exact mem_padicClosureIntegers_iff_norm_le_one₂.2 (le1 _ (inv_mem hg) i j)⟩
  have fB : ∀ i j, π ^ (l i + l j) * (B i j : Ql p) ∈ Ol p := fun i j => by
    apply mem_padicClosureIntegers_iff_norm_le_one₂.2
    by_cases h : l i + l j < 0
    · exact key_one h0 h1 _ (2 * L + 1) (by have := hL i; have := hL j; push_cast; omega) (by rw [← hπw]; exact bB i j h)
    · exact key_one h0 h1 _ 0 (by push_cast; omega) (by rw [pow_zero]; exact norm_le _)
  have fBlt : ∀ i j, l i + l j ≠ 0 → ‖π ^ (l i + l j) * (B i j : Ql p)‖ < 1 := fun i j hne => by
    by_cases h : l i + l j < 0
    · exact key_lt h0 h1 _ (2 * L + 1) (by have := hL i; have := hL j; push_cast; omega) (by rw [← hπw]; exact bB i j h)
    · exact key_lt h0 h1 _ 0 (by push_cast; omega) (by rw [pow_zero]; exact norm_le _)
  refine ⟨P, rescaledLatticeRep K S P hPi, rescaledForm π l B fB, isRep_resc hPi hS, fun g hg => gen_rescaledLatticeRep hPi hg, fun g hg => ?_, ?_, ?_⟩
  · ext i j
    unfold grd
    split_ifs with h
    · have e1 : (rescaledLatticeRep K S P hPi g).val i j = (Qg⁻¹ * S g * Qg).val i j := by
        apply algebraMap_integers_injective₃
        calc algebraMap (Ol p) (Ql p) ((rescaledLatticeRep K S P hPi g).val i j) = (gen (rescaledLatticeRep K S P hPi) g).val i j := rfl
          _ = (P⁻¹ * gen S g * P).val i j := by rw [gen_rescaledLatticeRep hPi hg]
          _ = (Qa⁻¹ * gen S g * Qa).val i j := by rw [ent, h, sub_self, zpow_zero, one_mul]
          _ = algebraMap (Ol p) (Ql p) ((Qg⁻¹ * S g * Qg).val i j) := by rw [hQa, conj_map_algebraMap]; rfl
      calc (red (rescaledLatticeRep K S P hPi) g).val i j = residue (Ol p) ((rescaledLatticeRep K S P hPi g).val i j) := rfl
        _ = residue (Ol p) ((Qg⁻¹ * S g * Qg).val i j) := by rw [e1]
        _ = (Matrix.GeneralLinearGroup.map (residue (Ol p)) (Qg⁻¹ * S g * Qg)).val i j := rfl
        _ = (Q⁻¹ * red S g * Q).val i j := by rw [conj_res Qg Q hQg S g]
    · show residue (Ol p) ((rescaledLatticeRep K S P hPi g).val i j) = 0
      apply res_zero
      calc ‖((rescaledLatticeRep K S P hPi g).val i j : Ql p)‖ = ‖(gen (rescaledLatticeRep K S P hPi) g).val i j‖ := rfl
        _ = ‖(P⁻¹ * gen S g * P).val i j‖ := by rw [gen_rescaledLatticeRep hPi hg]
        _ < 1 := lt1 g hg i j h
  · ext i j
    show π ^ (l i + l j) * (B i j : Ql p) = _
    have e : P.valᵀ * X.map (algebraMap (Ol p) (Ql p)) * P.val =
        D.valᵀ * B.map (algebraMap (Ol p) (Ql p)) * D.val := by
      rw [hP, hQa, hB, form_map_algebraMap, Units.val_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e, hD, diagonalPow_form_apply]; rfl
  · ext i j
    unfold gradedForm
    split_ifs with h
    · show residue (Ol p) ⟨π ^ (l i + l j) * (B i j : Ql p), fB i j⟩ = _
      have e : (⟨π ^ (l i + l j) * (B i j : Ql p), fB i j⟩ : Ol p) = B i j :=
        Subtype.ext (by show π ^ (l i + l j) * (B i j : Ql p) = B i j; rw [h, zpow_zero, one_mul])
      rw [e]
      exact congrFun (congrFun (form_res Qg Q hQg X) i) j
    · show residue (Ol p) ⟨π ^ (l i + l j) * (B i j : Ql p), fB i j⟩ = 0
      exact res_zero (fBlt i j h)

end LatticeRescalingReduction
end DeRhamReciprocity
end
end
section

noncomputable section
namespace DeRhamReciprocity
namespace LatticeRescalingAssembly
open FlagRescalingStatements

theorem latticeRescalingAlongFlag_holds (hU : UniformBoundBelowOne) : LatticeRescalingAlongFlag := LatticeRescalingReduction.latticeRescalingAlongFlag_of hU

theorem nFe_of_stableSelfDualFlag_sdL_unifB (hF : ExistsStableSelfDualFlag) (hS : SdL) (hU : UniformBoundBelowOne) : NFe :=
  IntegralPairingConjugation.exists_normalForm_lattice_of_flag hF (LatticeRescalingReduction.latticeRescalingAlongFlag_of hU) hS

theorem semisimpleReduction_of_flag_of_uniformBound (hF : ExistsFlagGradedSemisimple) (hU : UniformBoundBelowOne) : SSe :=
  SemisimpleLatticeExistence.exists_semisimple_lattice_of_flag hF (LatticeRescalingReduction.latticeRescalingAlongFlag_of hU)

end LatticeRescalingAssembly
end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements

def IsLevelBlockTriangular {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j, l j < l i → M i j = 0

def LevelSpan₂ {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : ℤ → Prop) : Submodule k (Fin n → k) where
  carrier := {v | ∀ i, ¬ P (l i) → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

def Inv {k : Type} [Field k] {n : ℕ} {Γ : Type} (M : Γ → Matrix (Fin n) (Fin n) k)
    (V : Submodule k (Fin n → k)) : Prop :=
  ∀ g, ∀ v ∈ V, M g *ᵥ v ∈ V

def IsIrreducibleLevelBlock {k : Type} [Field k] {n : ℕ} {Γ : Type} (M : Γ → Matrix (Fin n) (Fin n) k) (l : Fin n → ℤ)
    (a : ℤ) : Prop :=
  ∀ V : Submodule k (Fin n → k), Inv M V → V ≤ LevelSpan₂ l (· = a) → V = ⊥ ∨ V = LevelSpan₂ l (· = a)

def GradedPartIsRepresentation : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin n) k)
  (l : Fin n → ℤ), (∀ g, IsLevelBlockTriangular l (r g).val) → ∃ s : Γ →* GL (Fin n) k, ∀ g, (s g).val = grd l (r g).val

def IrreducibleBlocksSemisimple : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) (M : Γ → Matrix (Fin n) (Fin n) k)
  (l : Fin n → ℤ) (P : ℤ → Prop), (∀ g i j, l i ≠ l j → M g i j = 0) → (∀ a, P a → IsIrreducibleLevelBlock M l a) →
  ∀ V ≤ LevelSpan₂ l P, Inv M V → ∃ V' ≤ LevelSpan₂ l P, Inv M V' ∧ V ⊓ V' = ⊥ ∧ V ⊔ V' = LevelSpan₂ l P

def ExistsCompositionFlag : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin n) k),
  ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ), (∀ g, IsLevelBlockTriangular l (Q⁻¹ * r g * Q).val) ∧
    ∀ a, IsIrreducibleLevelBlock (fun g => grd l (Q⁻¹ * r g * Q).val) l a

def ExistsFormAdaptedFlag : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ), (∀ g, IsLevelBlockTriangular l (Q⁻¹ * r g * Q).val) ∧
    (∀ i j, l i + l j < 0 → (Q.valᵀ * X * Q.val) i j = 0) ∧ (gradedForm l (Q.valᵀ * X * Q.val)).det ≠ 0 ∧
    (∀ a, 0 < a → IsIrreducibleLevelBlock (fun g => grd l (Q⁻¹ * r g * Q).val) l a) ∧
    ∀ V ≤ LevelSpan₂ l (· = 0), Inv (fun g => grd l (Q⁻¹ * r g * Q).val) V →
      (∀ x ∈ V, ∀ y ∈ V, x ⬝ᵥ gradedForm l (Q.valᵀ * X * Q.val) *ᵥ y = 0) → V = ⊥

end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements
namespace LevelFiltration

theorem mem_levelSubspace {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : ℤ → Prop) (v : Fin n → k) :
    v ∈ LevelSpan₂ l P ↔ ∀ i, ¬ P (l i) → v i = 0 := Iff.rfl

theorem Lv_le_Lv_of_imp {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) {P R : ℤ → Prop} (h : ∀ a, P a → R a) :
    (LevelSpan₂ l P : Submodule k (Fin n → k)) ≤ LevelSpan₂ l R := by
  intro v hv i hi
  exact hv i (fun hp => hi (h _ hp))

theorem Lv_true_eq_top {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) :
    (LevelSpan₂ l (fun _ => True) : Submodule k (Fin n → k)) = ⊤ := by
  rw [eq_top_iff]
  intro v _ i hi
  exact absurd trivial hi

theorem mulVec_mem_levelSubspace {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : ℤ → Prop) (M : Matrix (Fin n) (Fin n) k)
    (hM : ∀ i j, l i ≠ l j → M i j = 0) (v : Fin n → k) (hv : v ∈ LevelSpan₂ l P) : M *ᵥ v ∈ LevelSpan₂ l P := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : l i = l j
  · rw [hv j (by rw [← h]; exact hi), mul_zero]
  · rw [hM i j h, zero_mul]

theorem gradedForm_eq_zero_of_levels {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    {P R : ℤ → Prop} (hPR : ∀ a b, P a → R b → a + b ≠ 0) (x y : Fin n → k) (hx : x ∈ LevelSpan₂ l P)
    (hy : y ∈ LevelSpan₂ l R) : x ⬝ᵥ gradedForm l Y *ᵥ y = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : P (l i)
  · rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases hj : R (l j)
    · simp [gradedForm, hPR _ _ hi hj]
    · rw [hy j hj, mul_zero]
  · rw [hx i hi, zero_mul]

theorem grd_off {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) k) :
    ∀ i j, l i ≠ l j → grd l M i j = 0 := by
  intro i j h
  simp [grd, h]

def conjugateHom₃ {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (Q : GL (Fin n) k) :
    Γ →* GL (Fin n) k where
  toFun g := Q⁻¹ * r g * Q
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; group

theorem levelSubspace_pos_sup_neg_sup_zero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) :
    (LevelSpan₂ l (0 < ·) ⊔ LevelSpan₂ l (· < 0) ⊔ LevelSpan₂ l (· = 0) : Submodule k (Fin n → k)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = (fun i => if 0 < l i then v i else 0) + (fun i => if l i < 0 then v i else 0) +
      (fun i => if l i = 0 then v i else 0) := by
    funext i
    simp only [Pi.add_apply]
    rcases lt_trichotomy (l i) 0 with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne']
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))) (Submodule.mem_sup_right ?_)
  · intro i hi; simp [hi]
  · intro i hi; simp [hi]
  · intro i hi; simp [hi]

end LevelFiltration
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements LevelFiltration
namespace StableFlagAssembly

theorem existsFlagGradedSemisimple_of (hG : GradedPartIsRepresentation) (hS : IrreducibleBlocksSemisimple) (hC : ExistsCompositionFlag) : ExistsFlagGradedSemisimple := by
  intro k _ n Γ _ r
  obtain ⟨Q, l, hB, hI⟩ := hC k n Γ r
  obtain ⟨s, hs⟩ := hG k n Γ (conjugateHom₃ r Q) l hB
  have hM : (fun g => (s g).val) = fun g => grd l (Q⁻¹ * r g * Q).val := funext hs
  refine ⟨Q, l, s, fun g i j h => hB g i j h, hs, ?_⟩
  intro V hV
  obtain ⟨V', -, hV', h1, h2⟩ := hS k n Γ (fun g => (s g).val) l (fun _ => True)
    (by intro g i j h; rw [hs g]; exact grd_off l _ i j h) (by intro a _; rw [hM]; exact hI a)
    V (by rw [Lv_true_eq_top]; exact le_top) hV
  rw [Lv_true_eq_top] at h2
  exact ⟨V', hV', IsCompl.of_eq h1 h2⟩

theorem existsStableSelfDualFlag_of (hG : GradedPartIsRepresentation) (hS : IrreducibleBlocksSemisimple) (hC : ExistsFormAdaptedFlag) : ExistsStableSelfDualFlag := by
  intro k _ n Γ _ θ χ r X hθ hX hd hχ hinv
  obtain ⟨Q, l, hB, hF, hdet, hI, hZ⟩ := hC k n Γ θ χ r X hθ hX hd hχ hinv
  obtain ⟨s, hs⟩ := hG k n Γ (conjugateHom₃ r Q) l hB
  have hM : (fun g => (s g).val) = fun g => grd l (Q⁻¹ * r g * Q).val := funext hs
  have hoff : ∀ g i j, l i ≠ l j → (s g).val i j = 0 := by
    intro g i j h; rw [hs g]; exact grd_off l _ i j h
  refine ⟨Q, l, s, fun g i j h => hB g i j h, hF, hs, hdet, ?_⟩
  refine ⟨LevelSpan₂ l (0 < ·), LevelSpan₂ l (· < 0), LevelSpan₂ l (· = 0), ?_, levelSubspace_pos_sup_neg_sup_zero l, ?_, ?_, ?_, ?_⟩
  · intro V hV g v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl <;> exact mulVec_mem_levelSubspace l _ _ (hoff g) v hv
  · intro x hx y hy
    have hle : LevelSpan₂ l (0 < ·) ⊔ LevelSpan₂ l (· = 0) ≤ (LevelSpan₂ l (0 ≤ ·) : Submodule k (Fin n → k)) :=
      sup_le (Lv_le_Lv_of_imp l (fun a h => by omega)) (Lv_le_Lv_of_imp l (fun a h => by omega))
    have hy' := hle hy
    exact gradedForm_eq_zero_of_levels l _ (fun a b ha hb => by omega) x y hx hy'
  · intro x hx y hy
    have hle : LevelSpan₂ l (· < 0) ⊔ LevelSpan₂ l (· = 0) ≤ (LevelSpan₂ l (· ≤ 0) : Submodule k (Fin n → k)) :=
      sup_le (Lv_le_Lv_of_imp l (fun a h => by omega)) (Lv_le_Lv_of_imp l (fun a h => by omega))
    have hy' := hle hy
    exact gradedForm_eq_zero_of_levels l _ (fun a b ha hb => by omega) x y hx hy'
  · intro V hVU hVi
    exact hS k n Γ (fun g => (s g).val) l (0 < ·) hoff (by intro a ha; rw [hM]; exact hI a ha) V hVU hVi
  · intro V hVZ hVi hiso
    exact hZ V hVZ (by rw [← hM]; exact hVi) hiso

end StableFlagAssembly
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements
namespace GradedMatrixHom

theorem grd_mul {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (A B : Matrix (Fin n) (Fin n) k)
    (hA : IsLevelBlockTriangular l A) (hB : IsLevelBlockTriangular l B) : grd l (A * B) = grd l A * grd l B := by
  ext i j
  simp only [grd, Matrix.mul_apply]
  by_cases h : l i = l j
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h1 : l i = l m
    · rw [if_pos h1, if_pos (h1 ▸ h)]
    · rw [if_neg h1, zero_mul]
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · rw [hB m j (by omega), mul_zero]
      · rw [hA i m (by omega), zero_mul]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro m _
    by_cases h1 : l i = l m
    · rw [if_neg (fun h2 => h (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem grd_one {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) :
    grd l (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  ext i j
  simp only [grd, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem gradedPartIsRepresentation_holds : GradedPartIsRepresentation := by
  intro k _ n Γ _ r l hB
  have hm : ∀ a b, grd l (r (a * b)).val = grd l (r a).val * grd l (r b).val := by
    intro a b
    rw [map_mul, Units.val_mul, grd_mul l _ _ (hB a) (hB b)]
  have h1 : grd l (r 1).val = 1 := by rw [map_one, Units.val_one, grd_one]
  have hu : ∀ g, grd l (r g).val * grd l (r g⁻¹).val = 1 := by
    intro g; rw [← hm, mul_inv_cancel, h1]
  have hu' : ∀ g, grd l (r g⁻¹).val * grd l (r g).val = 1 := by
    intro g; rw [← hm, inv_mul_cancel, h1]
  refine ⟨{ toFun := fun g => ⟨grd l (r g).val, grd l (r g⁻¹).val, hu g, hu' g⟩,
            map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · exact Units.ext h1
  · intro a b; exact Units.ext (hm a b)

end GradedMatrixHom
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements LevelFiltration
namespace BlockSemisimplicity

theorem inv_sup {k : Type} [Field k] {n : ℕ} {Γ : Type} {M : Γ → Matrix (Fin n) (Fin n) k}
    {A B : Submodule k (Fin n → k)} (hA : Inv M A) (hB : Inv M B) : Inv M (A ⊔ B) := by
  intro g v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hA g y hy)) (Submodule.mem_sup_right (hB g z hz))

theorem single_mem {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (i : Fin n) (c : k) :
    Pi.single i c ∈ (LevelSpan₂ l (· = l i) : Submodule k (Fin n → k)) := by
  intro j hj
  have hji : j ≠ i := fun h => hj (h ▸ rfl)
  simp [hji]

theorem Lv_le_of_forall_eq_le {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : ℤ → Prop) (W : Submodule k (Fin n → k))
    (h : ∀ a, P a → LevelSpan₂ l (· = a) ≤ W) : LevelSpan₂ l P ≤ W := by
  intro v hv
  rw [← Finset.univ_sum_single v]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : P (l i)
  · exact h _ hi (single_mem l i (v i))
  · rw [hv i hi, Pi.single_zero]
    exact Submodule.zero_mem _

theorem irreducibleBlocksSemisimple_holds : IrreducibleBlocksSemisimple := by
  intro k _ n Γ M l P hM hI V hVP hV
  have hinvE : ∀ (R : ℤ → Prop), Inv M (LevelSpan₂ l R) := fun R g v hv => mulVec_mem_levelSubspace l R (M g) (hM g) v hv
  let S : Set (Submodule k (Fin n → k)) := {W | W ≤ LevelSpan₂ l P ∧ Inv M W ∧ V ⊓ W = ⊥}
  have h0S : (⊥ : Submodule k (Fin n → k)) ∈ S := by
    refine ⟨bot_le, ?_, inf_bot_eq V⟩
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    simp [hv]
  obtain ⟨W, ⟨hWP, hWi, hVW⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule k (Fin n → k))).has_min S ⟨⊥, h0S⟩
  refine ⟨W, hWP, hWi, hVW, le_antisymm (sup_le hVP hWP) ?_⟩
  apply Lv_le_of_forall_eq_le
  intro a ha
  by_contra hne
  have hEi : Inv M (LevelSpan₂ l (· = a) ⊓ (V ⊔ W)) := by
    intro g v hv
    exact Submodule.mem_inf.mpr ⟨hinvE _ g v (Submodule.mem_inf.mp hv).1,
      inv_sup hV hWi g v (Submodule.mem_inf.mp hv).2⟩
  rcases hI a ha _ hEi inf_le_left with h0 | h0
  · refine hmax (W ⊔ LevelSpan₂ l (· = a)) ⟨sup_le hWP (Lv_le_Lv_of_imp l (fun b hb => hb ▸ ha)),
      inv_sup hWi (hinvE _), ?_⟩ (lt_of_le_of_ne le_sup_left ?_)
    · rw [eq_bot_iff]
      intro v hv
      obtain ⟨hvV, hvWE⟩ := Submodule.mem_inf.mp hv
      obtain ⟨w, hw, e, he, rfl⟩ := Submodule.mem_sup.mp hvWE
      have he2 : e ∈ LevelSpan₂ l (· = a) ⊓ (V ⊔ W) := by
        refine Submodule.mem_inf.mpr ⟨he, ?_⟩
        have hew : e = (w + e) - w := by abel
        rw [hew]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hvV) (Submodule.mem_sup_right hw)
      rw [h0, Submodule.mem_bot] at he2
      subst he2
      rw [add_zero] at hvV ⊢
      have hw2 : w ∈ V ⊓ W := Submodule.mem_inf.mpr ⟨hvV, hw⟩
      rwa [hVW] at hw2
    · intro h
      exact hne ((le_sup_right.trans h.ge).trans le_sup_right)
  · exact hne (inf_eq_left.mp h0)

end BlockSemisimplicity
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
namespace StableSubspaceChain

def ChainFrom {k : Type} [Field k] {n : ℕ} {Γ : Type} (M : Γ → Matrix (Fin n) (Fin n) k)
    (W : Submodule k (Fin n → k)) : Prop :=
  ∃ (m : ℕ) (F : ℕ → Submodule k (Fin n → k)), Monotone F ∧ F 0 = W ∧ F m = ⊤ ∧ (∀ t, Inv M (F t)) ∧
    ∀ t < m, ∀ W', Inv M W' → F t ≤ W' → W' ≤ F (t + 1) → W' = F t ∨ W' = F (t + 1)

theorem inv_top {k : Type} [Field k] {n : ℕ} {Γ : Type} (M : Γ → Matrix (Fin n) (Fin n) k) :
    Inv M (⊤ : Submodule k (Fin n → k)) := fun _ _ _ => Submodule.mem_top

theorem chainFrom_all {k : Type} [Field k] {n : ℕ} {Γ : Type} (M : Γ → Matrix (Fin n) (Fin n) k) :
    ∀ W : Submodule k (Fin n → k), Inv M W → ChainFrom M W := by
  intro W
  induction W using WellFoundedGT.induction with
  | _ W ih =>
  intro hW
  by_cases htop : W = ⊤
  · exact ⟨0, fun _ => ⊤, fun _ _ _ => le_rfl, htop.symm, rfl, fun _ => inv_top M,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  let S : Set (Submodule k (Fin n → k)) := {W' | Inv M W' ∧ W < W'}
  obtain ⟨W1, ⟨hW1i, hW1⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule k (Fin n → k))).has_min S ⟨⊤, inv_top M, lt_top_iff_ne_top.mpr htop⟩
  obtain ⟨m, F, hFm, hF0, hFt, hFi, hFmax⟩ := ih W1 hW1 hW1i
  let F' : ℕ → Submodule k (Fin n → k) := fun t => Nat.casesOn t W (fun s => F s)
  refine ⟨m + 1, F', ?_, rfl, hFt, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro t
    cases t with
    | zero => show W ≤ F 0; rw [hF0]; exact hW1.le
    | succ s => exact hFm (Nat.le_succ s)
  · intro t
    cases t with
    | zero => exact hW
    | succ s => exact hFi s
  · intro t ht W' hW' h1 h2
    cases t with
    | zero =>
      change W ≤ W' at h1
      change W' ≤ F 0 at h2
      rw [hF0] at h2
      rcases h1.lt_or_eq with h | h
      · right
        change W' = F 0
        rw [hF0]
        exact h2.eq_of_not_lt (hmin W' ⟨hW', h⟩)
      · left; exact h.symm
    | succ s => exact hFmax s (by omega) W' hW' h1 h2

end StableSubspaceChain
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
namespace ChainAdaptedSequence

def sq {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (hFm : Monotone F)
    (hF0 : F 0 = ⊥) : (t : ℕ) → {s : Set (Fin n → k) // LinearIndepOn k id s ∧ s ⊆ F t ∧
      (F t : Set (Fin n → k)) ⊆ Submodule.span k s}
  | 0 => ⟨∅, linearIndepOn_empty k id, Set.empty_subset _, by rw [hF0]; simp⟩
  | t + 1 =>
    ⟨Classical.choose (exists_linearIndepOn_id_extension (sq F hFm hF0 t).2.1
      (fun x hx => hFm (Nat.le_succ t) ((sq F hFm hF0 t).2.2.1 hx))), by
      obtain ⟨h1, _, h3, h4⟩ := Classical.choose_spec (exists_linearIndepOn_id_extension
        (sq F hFm hF0 t).2.1 (fun x hx => hFm (Nat.le_succ t) ((sq F hFm hF0 t).2.2.1 hx)))
      exact ⟨h4, h1, h3⟩⟩

theorem sq_succ {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (hFm : Monotone F)
    (hF0 : F 0 = ⊥) (t : ℕ) : (sq F hFm hF0 t).1 ⊆ (sq F hFm hF0 (t + 1)).1 := by
  show ((sq F hFm hF0 t).1 : Set (Fin n → k)) ⊆ Classical.choose _
  exact (Classical.choose_spec (exists_linearIndepOn_id_extension (sq F hFm hF0 t).2.1
    (fun x hx => hFm (Nat.le_succ t) ((sq F hFm hF0 t).2.2.1 hx)))).2.1

theorem sq_mono {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (hFm : Monotone F)
    (hF0 : F 0 = ⊥) {t t' : ℕ} (h : t ≤ t') : (sq F hFm hF0 t).1 ⊆ (sq F hFm hF0 t').1 := by
  have hmono : Monotone (fun t => (sq F hFm hF0 t).1) := monotone_nat_of_le_succ (sq_succ F hFm hF0)
  exact hmono h

theorem sq_zero {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (hFm : Monotone F)
    (hF0 : F 0 = ⊥) : (sq F hFm hF0 0).1 = ∅ := rfl

theorem span_sq {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (hFm : Monotone F)
    (hF0 : F 0 = ⊥) (t : ℕ) : Submodule.span k (sq F hFm hF0 t).1 = F t :=
  le_antisymm (Submodule.span_le.mpr (sq F hFm hF0 t).2.2.1)
    (fun _ hx => (sq F hFm hF0 t).2.2.2 hx)

end ChainAdaptedSequence
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open ChainAdaptedSequence Module
namespace AdaptedBasisMatrix

theorem toMatrix_mulVec {k : Type} [Field k] {n : ℕ} (b : Basis (Fin n) k (Fin n → k)) (v : Fin n → k) :
    b.toMatrix (Pi.basisFun k (Fin n)) *ᵥ v = fun i => b.repr v i := by
  funext i
  conv_rhs => rw [← (Pi.basisFun k (Fin n)).sum_repr v]
  simp [Matrix.mulVec, dotProduct, Basis.toMatrix_apply, map_sum, mul_comm]

theorem adapted {k : Type} [Field k] {n : ℕ} (F : ℕ → Submodule k (Fin n → k)) (m : ℕ)
    (hFm : Monotone F) (hF0 : F 0 = ⊥) (hFt : F m = ⊤) :
    ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ), (∀ i, 0 ≤ l i) ∧
      ∀ (t : ℕ) (v : Fin n → k), v ∈ F t ↔ Q⁻¹.val *ᵥ v ∈ LevelSpan₂ l (· < (t : ℤ)) := by
  classical
  set S := (sq F hFm hF0 m).1 with hS
  have hli : LinearIndependent k (fun x : S => (x : Fin n → k)) := (sq F hFm hF0 m).2.1
  have hsp : ⊤ ≤ Submodule.span k (Set.range (fun x : S => (x : Fin n → k))) := by
    rw [Subtype.range_coe, hS, span_sq, hFt]
  let b := Basis.mk hli hsp
  let _ : Fintype S := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card S = n := by rw [← Module.finrank_eq_card_basis b]; simp
  let e := Fintype.equivFinOfCardEq hcard
  let b' := b.reindex e
  have hex : ∀ x : S, ∃ t, x.val ∈ (sq F hFm hF0 t).1 := fun x => ⟨m, x.2⟩
  let lev : S → ℕ := fun x => Nat.find (hex x)
  have hlev : ∀ x : S, ∀ t, x.val ∈ (sq F hFm hF0 t).1 ↔ lev x ≤ t := by
    intro x t
    constructor
    · intro h; exact Nat.find_min' _ h
    · intro h; exact sq_mono F hFm hF0 h (Nat.find_spec (hex x))
  have hlev0 : ∀ x : S, 1 ≤ lev x := by
    intro x
    by_contra h
    have h0 := (hlev x 0).mpr (by omega)
    rw [sq_zero] at h0
    exact h0
  let Q : GL (Fin n) k := ⟨(Pi.basisFun k (Fin n)).toMatrix b', b'.toMatrix (Pi.basisFun k (Fin n)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨Q, fun i => (lev (e.symm i) : ℤ) - 1, fun i => by
    have := hlev0 (e.symm i)
    show (0 : ℤ) ≤ (lev (e.symm i) : ℤ) - 1
    omega, ?_⟩
  intro t v
  have hQ : Q⁻¹.val *ᵥ v = fun i => b'.repr v i := toMatrix_mulVec b' v
  have hspan : Submodule.span k (b '' {x | x.val ∈ (sq F hFm hF0 t).1}) = F t := by
    have himg : b '' {x | x.val ∈ (sq F hFm hF0 t).1} = (sq F hFm hF0 t).1 ∩ S := by
      ext y
      simp only [b, Basis.coe_mk, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h2⟩, h1, rfl⟩
    rw [himg]
    rcases le_total t m with h | h
    · rw [Set.inter_eq_left.mpr (sq_mono F hFm hF0 h), span_sq]
    · rw [Set.inter_eq_right.mpr (sq_mono F hFm hF0 h), span_sq, hFt]
      exact (eq_top_iff.mpr (hFt ▸ hFm h)).symm
  rw [← hspan, Basis.mem_span_image, hQ]
  constructor
  · intro h i hi
    show b'.repr v i = 0
    rw [Basis.repr_reindex_apply]
    by_contra hne
    have h1 := (hlev _ t).mp (h (Finsupp.mem_support_iff.mpr hne))
    exact hi (by show (lev (e.symm i) : ℤ) - 1 < t; omega)
  · intro h x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
    show x.val ∈ (sq F hFm hF0 t).1
    rw [hlev]
    by_contra hlt
    apply hx
    have h2 := h (e x) (by
      show ¬ ((lev (e.symm (e x)) : ℤ) - 1 < t)
      rw [Equiv.symm_apply_apply]; omega)
    simpa [b', Basis.repr_reindex_apply] using h2

end AdaptedBasisMatrix
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace UniformCongruenceBound

theorem unif : FlagRescalingStatements.UniformBoundBelowOne := by
  intro p _ K f hf hlt
  have hc : IsCompact ((Gal K : Subgroup G) : Set G) :=
    (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  obtain ⟨g0, hg0, hmax⟩ := hc.exists_isMaxOn ⟨1, (Gal K).one_mem⟩ hf.norm
  have hm : ‖f g0‖ < 1 := hlt g0 hg0
  have hm0 : 0 ≤ ‖f g0‖ := norm_nonneg _
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (Ql p)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖f g0‖ ^ N < ‖x‖ := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm
    exact (this.eventually (gt_mem_nhds hx0)).exists
  have hN1 : ‖f g0‖ ^ (N + 1) < ‖x‖ := by
    refine lt_of_le_of_lt ?_ hN
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hm0 _) hm.le
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos N)
  have hwx : ‖w‖ ^ (N + 1) = ‖x‖ := by rw [← norm_pow, hw]
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow (Nat.succ_ne_zero N)] at hw
    rw [← hw, norm_zero] at hx0
    exact lt_irrefl _ hx0
  · by_contra h
    rw [not_lt] at h
    have : (1 : ℝ) ≤ ‖w‖ ^ (N + 1) := one_le_pow₀ h
    rw [hwx] at this
    exact absurd hx1 (not_lt.2 this)
  · intro g hg
    refine le_trans (hmax hg) ?_
    by_contra h
    simp only [not_le] at h
    have := pow_lt_pow_left₀ h (norm_nonneg w) (Nat.succ_ne_zero N)
    rw [hwx] at this
    exact absurd hN1 (not_lt.2 this.le)

end UniformCongruenceBound
end DeRhamReciprocity
end
end
