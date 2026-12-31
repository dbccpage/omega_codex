import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorChains
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace PieceMapEquivariance
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem piece_map_commutes_action (h : NearbyCycleOperatorFacts Λ l) (t1 : T1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A) {I : Type}
    {U : I → ModelCorrespondence A A} (hU : Fam Λ U) (he : θ.Eqv U) (μ : ModelModification Λ A) {s s' : TruncationPiece μ.B.M} {a a' : AbstractPiece A.Pt} {b : ℤ}
    {ρ : MvPolynomial (Option I) ℤ →+* Module.End Λ (HS Λ μ.B s b)}
    {ρ' : MvPolynomial (Option I) ℤ →+* Module.End Λ (HS Λ μ.B s' b)}
    (hs : μ.Reps s a) (hs' : μ.Reps s' a') (ht : a.HasPieceMap a') (ha : a.IsStablePiece U) (ha' : a'.IsStablePiece U) (hi : θ.Inv a)
    (hi' : θ.Inv a') (hρ : θ.IsAct U μ s b ρ) (hρ' : θ.IsAct U μ s' b ρ') (p : MvPolynomial (Option I) ℤ)
    (z : HS Λ μ.B s b) : dgo Λ μ.B s s' b (ρ p z) = ρ' p (dgo Λ μ.B s s' b z) := by
  obtain ⟨h1m, -, -, h4, -⟩ := h.md O K hl hL
  have hpsi : IdentityModificationPullback.PsiDef Λ O K := fun A' A a d w => (h4 A' A a d w).1
  have hpush : (μ.B.φΨ Λ).IsPush := (h1m μ.B).2.2.2.1
  rw [← IdentityModificationPullback.pul_overId hpsi μ hpush]
  exact (t1 O K hl hL A θ I U hU he).2.1 μ μ (IdentityModificationPullback.overId μ) s s' a a' b ρ ρ' hs hs' ht ha ha' hi hi' hρ hρ' p z

end PieceMapEquivariance
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem t2_of (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (t1 : T1 Λ l) : T2 Λ l := by
  intro O K _ _ _ _ _ hl hL A θ I U hU he u f g b
  obtain ⟨-, -, -, -, -, -, -, i8, -, -⟩ := h1 O K hl hL A
  obtain ⟨j1, -, j3, -⟩ := t1 O K hl hL A θ I U hU he
  obtain ⟨-, -, ⟨del, hex, hdn⟩⟩ := h.og O K hl hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ a₃ ht hs1 hs2 hs3 hi1 hi2 hi3 ⟨μ₀, s₁, s₂, s₃, r₁, r₂, r₃⟩ k1 k3
    have to12 : a₁.HasPieceMap a₂ := by
      rintro y _ rfl
      rw [ht.F₁, ht.N₁, ht.a]
      exact ⟨id, fun hN _ => ⟨hN, id, fun hy => ht.le₁ hy⟩⟩
    have to23 : a₂.HasPieceMap a₃ := by
      rintro y _ rfl
      rw [ht.F₃, ht.N₃, ht.c, ht.b]
      exact ⟨id, fun hN _ => ⟨hN, fun hy => ht.le₂ hy, id⟩⟩
    obtain ⟨ρ₁, hρ₁, -⟩ := j1 μ₀ s₁ a₁ b r₁ hs1 hi1
    obtain ⟨ρ₂, hρ₂, -⟩ := j1 μ₀ s₂ a₂ b r₂ hs2 hi2
    obtain ⟨ρ₃, hρ₃, -⟩ := j1 μ₀ s₃ a₃ b r₃ hs3 hi3
    refine j3 μ₀ s₂ a₂ b ρ₂ u (f * g) r₂ hs2 hi2 hρ₂ fun z => ?_
    have T := i8 μ₀ s₁ s₂ s₃ a₁ a₂ a₃ r₁ r₂ r₃ ht
    have e12 := EichlerShimuraIwahori.PieceMapEquivariance.piece_map_commutes_action h t1 hl hL θ hU he μ₀ r₁ r₂ to12 hs1 hs2 hi1 hi2 hρ₁ hρ₂
    have e23 := EichlerShimuraIwahori.PieceMapEquivariance.piece_map_commutes_action h t1 hl hL θ hU he μ₀ r₂ r₃ to23 hs2 hs3 hi2 hi3 hρ₂ hρ₃
    obtain ⟨m, hm⟩ := k3 μ₀ s₃ ρ₃ r₃ hρ₃ (dgo Λ μ₀.B s₂ s₃ b z)
    have hz : dgo Λ μ₀.B s₂ s₃ b (ρ₂ (MvPolynomial.rename some u ^ m * g) z) = 0 := by rw [e23, hm]
    obtain ⟨w, hw⟩ := ((hex μ₀.B s₁ s₂ s₃ T b).1 _).1 hz
    obtain ⟨m', hm'⟩ := k1 μ₀ s₁ ρ₁ r₁ hρ₁ w
    refine ⟨m + m', ?_⟩
    have e : MvPolynomial.rename some u ^ (m + m') * (f * g) =
        (MvPolynomial.rename some u ^ m' * f) * (MvPolynomial.rename some u ^ m * g) := by ring
    rw [e, NearbyCycles.DiagonalOperatorPolynomial.mvPolynomial_action_mul_apply, ← hw, ← e12, hm', map_zero]
  · intro a a' hto hcase ha ha' hi hi' ⟨μ, s, s', hs, hs'⟩
    have hb := ((h2 O K hl hL A I U hU u u u b).2.1 a a' hto hcase).1 μ s s' hs hs'
    obtain ⟨ρ, hρ, -⟩ := j1 μ s a b hs ha hi
    obtain ⟨ρ', hρ', -⟩ := j1 μ s' a' b hs' ha' hi'
    have e := EichlerShimuraIwahori.PieceMapEquivariance.piece_map_commutes_action h t1 hl hL θ hU he μ hs hs' hto ha ha' hi hi' hρ hρ'
    constructor
    · intro k
      refine j3 μ s' a' b ρ' u f hs' ha' hi' hρ' fun z' => ?_
      obtain ⟨z, rfl⟩ := hb.2 z'
      obtain ⟨m, hm⟩ := k μ s ρ hs hρ z
      exact ⟨m, by rw [← e, hm, map_zero]⟩
    · intro k
      refine j3 μ s a b ρ u f hs ha hi hρ fun z => ?_
      obtain ⟨m, hm⟩ := k μ s' ρ' hs' hρ' (dgo Λ μ.B s s' b z)
      exact ⟨m, hb.1 (by rw [e, hm, map_zero])⟩
  · intro a k μ s ρ hs hρ z
    obtain ⟨m, hm⟩ := k μ s ρ hs hρ z
    refine ⟨m, ?_⟩
    rw [show MvPolynomial.rename some u ^ m * (f * g) = g * (MvPolynomial.rename some u ^ m * f) by ring,
      NearbyCycles.DiagonalOperatorPolynomial.mvPolynomial_action_mul_apply, hm, map_zero]
  · intro a f₀ k μ s ρ hs hρ z
    obtain ⟨m, hm⟩ := k μ s _ hs hρ.1 z
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_mul]
    exact hm

end EichlerShimuraIwahori.V
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing NearbyCycles.PieceMapComposition
variable (Λ : Type) [CommRing Λ] {l : ℕ}
theorem t3_of (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : _root_.EichlerShimuraIwahori.V.T3 Λ l := by
  classical
  intro O K _ _ _ _ _ hl hL ν n B S hs a j m e₁ he₁ hCb hStb hTm hTe₁ b
  obtain ⟨e, he0, he1, hTe⟩ : ∃ e : ℚ, 0 < e ∧ e < 1 ∧
      a.T ∩ {y | (m : ℝ) + e < S.Δ.deg j y} ⊆ a.T' := by
    refine ⟨_root_.Max.max e₁ (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt he₁ (by norm_num), ?_⟩
    rintro y ⟨h1, h2⟩
    have : (e₁ : ℝ) ≤ ((_root_.Max.max e₁ (1 / 2) : ℚ) : ℝ) := by exact_mod_cast le_max_left e₁ (1 / 2)
    exact hTe₁ ⟨h1, by simp only [Set.mem_ofPred_eq] at h2 ⊢; linarith⟩
  have hmd := h.md O K hl hL
  have hPBX : S.X.HasProperBaseChange Λ := hmd.2.1 S.X S.qp
  have hPB : ∀ μ : ModelModification Λ S.X, μ.B.HasProperBaseChange Λ := fun μ => (hmd.2.2.1 S.X μ).1 hPBX
  have hbdd : ∀ μ : ModelModification Λ S.X, _root_.EtaleCohomologyTheory.Bdd (μ.B.Ψ Λ) := fun μ => ⟨0, (hmd.1 μ.B).2.2.1⟩
  obtain ⟨A1c1, A1c2, A1c3, -, -, A1c6, A1c7, -, A1c9, A1U⟩ := h1 O K hl hL S.X
  have hFam : _root_.NearbyCycles.Fam Λ S.U := ⟨hPBX, S.comm⟩
  obtain ⟨U1, -, U3, U4⟩ := A1U S.Gn S.U hFam
  obtain ⟨M1, M2, M3, M4, -⟩ := h.mo O K hl hL ν S.X S.J S.Δ
  obtain ⟨μ₁, -, hcut, -⟩ := M1 (_root_.NearbyCycles.ModelModification.refl Λ S.X) {(j, (m : ℚ))} (by simp)
  have hcut1 := hcut _ (Finset.mem_singleton_self _)
  obtain ⟨μ₀, o₁, -, hrep⟩ := A1c1 ν S.J S.Δ μ₁ {a.F, a.N, a.T, a.T'} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hCb.1, hCb.2.1, hCb.2.2.1, hCb.2.2.2])
  have hcut0 : μ₀.Cut S.Δ j (m : ℚ) := (M2 μ₀ μ₁ o₁).2.2.1 j _ hcut1
  obtain ⟨s₀, hs₀⟩ := A1c2 μ₀ a (hrep _ (by simp)) (hrep _ (by simp)) (hrep _ (by simp)) (hrep _ (by simp))
  obtain ⟨W, hW⟩ := (M3 μ₀ j _ hcut0).1
  have := hs
  obtain ⟨e₀, he₀, hpz⟩ := h.pz O K hl hL ν S.X n S.J S.Δ j (m : ℚ) μ₀ W hcut0 hW
  have hsW : s₀.t.T ⊆ W := (A1c3 μ₀ _ _ _ _ hs₀.2.2.1 hW).1.2 fun y hy => by
    have := hTm hy
    simp only [Set.mem_ofPred_eq] at this ⊢
    exact_mod_cast this
  set e' : ℚ := min e₀ e with he'
  have he'0 : 0 < e' := lt_min he₀ he0
  obtain ⟨μ', o, -, hrep'⟩ := A1c1 ν S.J S.Δ μ₀ {{y | (((m : ℚ) + e' : ℚ) : ℝ) < S.Δ.deg j y}}
    (by simpa using _root_.NearbyCycles.IsCuttable.up j ((m : ℚ) + e'))
  obtain ⟨Tx, hTx⟩ := hrep' _ (Finset.mem_singleton_self _)
  simp only [Rat.cast_add] at hTx
  set Xs : Set S.X.Pt := {y | ((m : ℚ) : ℝ) + (e' : ℝ) < S.Δ.deg j y} with hXs
  set sa := s₀.pre o.r with hsa_def
  have hsa : μ'.Reps sa a := A1c6 μ' μ₀ o s₀ a hs₀
  have hz := hpz μ' o e' Tx hTx (min_le_left _ _) s₀ hsW b
  have hR'' : μ'.Reps ((s₀.pre o.r).wt ⟨(s₀.t.pre o.r).T, (s₀.t.pre o.r).T' ∪ Tx, (s₀.t.pre o.r).cT,
      (s₀.t.pre o.r).cT'.union hTx.1⟩) (upA a Xs) :=
    ⟨hsa.1, hsa.2.1, hsa.2.2.1, (A1c3 μ' _ _ _ _ hsa.2.2.2 hTx).2.1⟩
  set s'' := (s₀.pre o.r).wt ⟨(s₀.t.pre o.r).T, (s₀.t.pre o.r).T' ∪ Tx, (s₀.t.pre o.r).cT,
      (s₀.t.pre o.r).cT'.union hTx.1⟩ with hs''
  obtain ⟨sp, hsp⟩ := A1c2 μ' (upB a Xs) ⟨_, hsa.1⟩ ⟨_, hsa.2.1⟩ ⟨_, hsa.2.2.1⟩
    ⟨_, (A1c3 μ' _ _ _ _ hsa.2.2.2 (A1c3 μ' _ _ _ _ hsa.2.2.1 hTx).2.2).2.1⟩
  obtain ⟨⟨oi, hoi, -⟩, -⟩ := M4 μ'
  have hLe1 : sa.TruncationPieceLeOver (𝟙 _) sp := by
    have := A1c7 μ' μ' oi sp sa (upB a Xs) a hsp hsa (upB_to a Xs)
    rwa [hoi] at this
  have hLe2 : sp.TruncationPieceLeOver (𝟙 _) s'' := by
    have := A1c7 μ' μ' oi s'' sp (upA a Xs) (upB a Xs) hR'' hsp (upA_to a Xs)
    rwa [hoi] at this
  have hLe3 : sa.TruncationPieceLeOver (𝟙 _) sa := by
    have := A1c7 μ' μ' oi sa sa a a hsa hsa (_root_.NearbyCycles.PieceMapComposition.to_refl a)
    rwa [hoi] at this
  have hbij := ((h2 O K hl hL S.X S.Gn S.U hFam 0 0 0 b).2.1 (upA a Xs) (upB a Xs) (upA_to a Xs)
    (Or.inl ⟨rfl, rfl, upB_L a Xs⟩)).1 μ' s'' sp hR'' hsp
  have hzero : ∀ x, dgo Λ μ'.B sp sa b x = 0 := by
    intro x
    obtain ⟨x'', rfl⟩ := hbij.2 x
    rw [dgo_comp h.pc (hbdd μ') hLe2 hLe1 b x'', hz, LinearMap.zero_apply]
  have hε := h.um O K hl hL ν S.X S.J S.Δ (S.U (S.st j)) j ((m : ℚ) + e') ((m : ℚ) + e) (by positivity)
    (by
      intro y' y hr h3 h4
      rcases (S.mono _ j y' y hr).lt_or_eq with h5 | h5
      · exact h5
      · obtain ⟨k, hk⟩ := S.strict j y' y hr h5.symm
        rw [hk] at h3 h4
        push_cast at h3 h4
        have e1 : (e : ℝ) < 1 := by exact_mod_cast he1
        have e2 : (0 : ℝ) < e' := by exact_mod_cast he'0
        have h6 : (m : ℝ) < k := by linarith
        have h7 : (k : ℝ) < m + 1 := by linarith
        have h8 : m < k := by exact_mod_cast h6
        have h9 : k < m + 1 := by exact_mod_cast h7
        omega)
  obtain ⟨ε, hε0, hεg⟩ := hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((e : ℝ) / ε)
  have hNε : (e : ℝ) < N * ε := by rwa [div_lt_iff₀ hε0] at hN
  obtain ⟨G, hGrel, hGop⟩ := U4 μ' (List.replicate N (S.st j))
  obtain ⟨ρ', hρ', -⟩ := U1 μ' sa a b hsa hStb
  have hAdm : _root_.NearbyCycles.AbstractPiece.Adm (chainRel (fun g => (S.U g).Rel) (List.replicate N (S.st j))) a (upB a Xs) := by
    refine adm_upB _ a Xs (adm_chain _ a hStb _) ?_
    intro y' y hr h3 _ h5
    refine hTe ⟨h3, ?_⟩
    have e2 : (0 : ℝ) < e' := by exact_mod_cast he'0
    have h6 : (((m : ℚ) + e' : ℚ) : ℝ) ≤ S.Δ.deg j y := by
      have := h5
      simp only [hXs, Set.mem_ofPred_eq] at this
      push_cast at this ⊢
      linarith
    rcases grow_chain (fun g => (S.U g).Rel) (S.Δ.deg j) (fun g y' y hr => S.mono g j y' y hr) (S.st j) _ _ ε
      hεg N y' y hr h6 with h7 | h7
    · simp only [Set.mem_ofPred_eq]
      push_cast at h7
      exact h7
    · simp only [Set.mem_ofPred_eq]
      push_cast at h6
      linarith
  have hGadm : G.Adm sa sp := A1c9 S.X μ' μ' G sa sp a (upB a Xs) hsa hsp _ (fun y' y hr => hGrel y' y hr) hAdm
  obtain ⟨-, hop⟩ := (h.og O K hl hL).2.1 μ'.B μ'.B G (hPB μ') sa sa sp sa hLe3 hGadm hLe1
  obtain ⟨-, hGρ⟩ := hGop sa a b ρ' hsa hStb hρ'
  rw [prod_replicate] at hGρ
  have hkil : _root_.NearbyCycles.KillsAfterInverting ρ' S.u 1 := by
    intro z
    refine ⟨N, ?_⟩
    have hu : S.u ^ N * 1 = (∏ g ∈ _root_.Finset.univ.erase (S.st j), MvPolynomial.X g) ^ N *
        (MvPolynomial.X (S.st j)) ^ N := by
      rw [ExtremeCellSystem.u, ← Finset.mul_prod_erase _root_.Finset.univ (fun g => (MvPolynomial.X g : MvPolynomial S.Gn ℤ))
        (Finset.mem_univ (S.st j))]
      ring
    rw [hu, map_mul, Module.End.mul_apply, ← hGρ, hop b]
    simp only [LinearMap.comp_apply, hzero, map_zero]
  exact U3 μ' sa a b ρ' S.u 1 hsa hStb hρ' hkil
end EichlerShimuraIwahori.V
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace DegreeSetsAndUpSets
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def DegSet {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (T : Set A.Pt) : Prop :=
  ∀ y y', (∀ j, Δ.deg j y = Δ.deg j y') → (y ∈ T ↔ y' ∈ T)

theorem dgS_of_isCuttable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {T : Set A.Pt} (h : IsCuttable Δ T) :
    DegSet Δ T := by
  induction h with
  | up j r => intro y y' e; simp only [Set.mem_setOf_eq, e j]
  | dn j r => intro y y' e; simp only [Set.mem_setOf_eq, e j]
  | emp => intro y y' _; simp
  | all => intro y y' _; simp
  | sup _ _ ih ih' => intro y y' e; simp only [Set.mem_union, ih y y' e, ih' y y' e]
  | inf _ _ ih ih' => intro y y' e; simp only [Set.mem_inter_iff, ih y y' e, ih' y y' e]

variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem invariant_of_cb (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (a : AbstractPiece S.X.Pt) (h : a.IsCuttablePiece S.Δ) : θ.Inv a := by
  have e : ∀ y j, S.Δ.deg j (θ.pt y) = S.Δ.deg j y := fun y j => ok.1 j y
  intro y
  exact ⟨dgS_of_isCuttable h.1 _ _ (e y), dgS_of_isCuttable h.2.1 _ _ (e y), dgS_of_isCuttable h.2.2.1 _ _ (e y),
    dgS_of_isCuttable h.2.2.2 _ _ (e y)⟩

theorem low_eq (d : S.J → ℕ) (c : ℚ) : S.low d c = {y | ∀ j, (((d j : ℚ) - c : ℚ) : ℝ) < S.Δ.deg j y} := by
  ext y; simp [ExtremeCellSystem.low]

theorem upp_eq_setOf_exists_lt_deg (d : S.J → ℕ) (e : ℚ) : S.upp d e = {y | ∃ j, (((d j : ℚ) + e : ℚ) : ℝ) < S.Δ.deg j y} := by
  ext y; simp [ExtremeCellSystem.upp]

theorem isCuttable_low (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.low d c) := by
  rw [low_eq]; exact CuttableCellRepresentatives.isCuttable_allF S.Δ _

theorem isCuttable_upp (d : S.J → ℕ) (e : ℚ) : IsCuttable S.Δ (S.upp d e) := by
  rw [upp_eq_setOf_exists_lt_deg]; exact CuttableCellRepresentatives.isCuttable_exF S.Δ _

def UpSet (T : Set S.X.Pt) : Prop := ∀ g y' y, (S.U g).Rel y' y → y ∈ T → y' ∈ T

theorem upSet_low (d : S.J → ℕ) (c : ℚ) : UpSet S (S.low d c) :=
  fun g _ _ h hy j => lt_of_lt_of_le (hy j) (S.mono g j _ _ h)

theorem upSet_upp (d : S.J → ℕ) (e : ℚ) : UpSet S (S.upp d e) := by
  rintro g _ _ h ⟨j, hj⟩; exact ⟨j, lt_of_lt_of_le hj (S.mono g j _ _ h)⟩

theorem upSet_inter {T T' : Set S.X.Pt} (h : UpSet S T) (h' : UpSet S T') : UpSet S (T ∩ T') :=
  fun g _ _ hr hy => ⟨h g _ _ hr hy.1, h' g _ _ hr hy.2⟩

theorem upSet_setOf_lt_deg (j : S.J) (x : ℝ) : UpSet S {y | x < S.Δ.deg j y} :=
  fun g _ _ h hy => lt_of_lt_of_le hy (S.mono g j _ _ h)

theorem stable_cut_of_upSet {T T' : Set S.X.Pt} (h : UpSet S T) (h' : UpSet S T') : (AbstractPiece.cut T T').IsStablePiece S.U := by
  intro g y' y hr
  refine ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => h g _ _ hr hy, fun hy => h' g _ _ hr hy⟩⟩

theorem stable_col (d : S.J → ℕ) (c : ℚ) : (S.col d c).IsStablePiece S.U := by
  intro g y' y hr
  exact ⟨fun hy => upSet_upp S d 0 g _ _ hr hy, fun _ h2 => ⟨h2, fun hy => upSet_low S d c g _ _ hr hy, fun hy => hy.elim⟩⟩

theorem stable_cell (d : S.J → ℕ) : (S.cell₃ d).IsStablePiece S.U := by
  intro g y' y hr
  refine ⟨fun hy => upSet_upp S d 0 g _ _ hr hy, fun h1 h2 => ⟨?_, fun _ => trivial, fun hy => hy.elim⟩⟩
  simp only [ExtremeCellSystem.cell₃, Set.mem_setOf_eq, not_exists, not_not] at h1 ⊢
  simp only [ExtremeCellSystem.cell₃, ExtremeCellSystem.upp, Set.mem_setOf_eq, not_exists, not_lt, Rat.cast_zero, add_zero] at h2
  intro j
  exact le_antisymm (h2 j) ((h1 j) ▸ S.mono g j _ _ hr)

theorem collarPiece_degreeCompatible (d : S.J → ℕ) (c : ℚ) : (S.col d c).IsCuttablePiece S.Δ :=
  ⟨isCuttable_upp S d 0, isCuttable_upp S d 0, isCuttable_low S d c, IsCuttable.emp⟩

theorem cb_cell (d : S.J → ℕ) : (S.cell₃ d).IsCuttablePiece S.Δ := by
  refine ⟨isCuttable_upp S d 0, ?_, IsCuttable.all, IsCuttable.emp⟩
  convert CuttableCellRepresentatives.isCuttable_ne S.Δ (fun j => (d j : ℚ)) using 1
  ext y; simp [ExtremeCellSystem.cell₃]

end DegreeSetsAndUpSets
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace TwistActionFamily
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem fam_generatorCorrespondences [CharZero K] (hmd : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) : Fam Λ S.U :=
  ⟨(hmd O K hl hL).2.1 S.X S.qp, S.comm⟩

theorem exists_twist_isAct [CharZero K] (t1 : T1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ)
    (hF : Fam Λ S.U) (μ : ModelModification Λ S.X) (s : TruncationPiece μ.B.M) (a : AbstractPiece S.X.Pt) (b : ℤ) (hs : μ.Reps s a)
    (ha : a.IsStablePiece S.U) (hi : θ.Inv a) : ∃ ρ, θ.IsAct S.U μ s b ρ :=
  ((t1 O K hl hL S.X θ S.Gn S.U hF ok.2).1 μ s a b hs ha hi).exists

theorem equivT [CharZero K] (t1 : T1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ)
    (hF : Fam Λ S.U) (μ' μ : ModelModification Λ S.X) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M)
    (a a' : AbstractPiece S.X.Pt) (b : ℤ) (ρ ρ') (hs : μ.Reps s a) (hs' : μ'.Reps s' a') (ht : a.HasPieceMap a') (ha : a.IsStablePiece S.U)
    (ha' : a'.IsStablePiece S.U) (hi : θ.Inv a) (hi' : θ.Inv a') (hρ : θ.IsAct S.U μ s b ρ) (hρ' : θ.IsAct S.U μ' s' b ρ')
    (g : MvPolynomial (Option S.Gn) ℤ) (z : HS Λ μ.B s b) :
    o.pul s s' b (ρ g z) = ρ' g (o.pul s s' b z) :=
  (t1 O K hl hL S.X θ S.Gn S.U hF ok.2).2.1 μ' μ o s s' a a' b ρ ρ' hs hs' ht ha ha' hi hi' hρ hρ' g z

theorem action_eq_zero_of_pullback_eq_zero [CharZero K] (h1 : StA1 Λ l) (t1 : T1 Λ l) (hmo : ModEx Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (hF : Fam Λ S.U)
    (μ' μ : ModelModification Λ S.X) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (a : AbstractPiece S.X.Pt) (b : ℤ) (ρ ρ') (hs : μ.Reps s a)
    (ha : a.IsStablePiece S.U) (hi : θ.Inv a) (hρ : θ.IsAct S.U μ s b ρ) (hρ' : θ.IsAct S.U μ' (s.pre o.r) b ρ')
    (g : MvPolynomial (Option S.Gn) ℤ)
    (z : HS Λ μ.B s b) (h : ρ' g (o.pul s (s.pre o.r) b z) = 0) : ρ g z = 0 := by
  have hs' := (h1 O K hl hL S.X).2.2.2.2.2.1 μ' μ o s a hs
  have eq := equivT S Λ l t1 hl hL θ ok hF μ' μ o s (s.pre o.r) a a b ρ ρ' hs hs' (PieceAnnihilationDescent.to_refl a) ha ha hi hi
    hρ hρ' g z
  have inj := (((hmo O K hl hL ν S.X S.J S.Δ).2.1 μ' μ o).2.2.2.2.2.1 s b).1
  apply inj
  rw [eq, h, map_zero]

end TwistActionFamily
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace StablePieceIndex
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

def vIdx (d : S.J → ℕ) (I : Finset S.J) : Set S.X.Pt :=
  {y | ∃ j, (((d j : ℚ) + (if j ∈ I then 1 / 2 else 0) : ℚ) : ℝ) < S.Δ.deg j y}

def pIdx (d : S.J → ℕ) (I : Finset S.J) : AbstractPiece S.X.Pt := AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ vIdx S d I)

theorem vIdx_empty (d : S.J → ℕ) : vIdx S d ∅ = S.upp d 0 := by
  ext y; simp [vIdx, ExtremeCellSystem.upp]

theorem vIdx_univ (d : S.J → ℕ) : vIdx S d Finset.univ = S.upp d (1 / 2) := by
  ext y; simp [vIdx, ExtremeCellSystem.upp]

theorem isCuttable_vIdx (d : S.J → ℕ) (I : Finset S.J) : IsCuttable S.Δ (vIdx S d I) := CuttableCellRepresentatives.isCuttable_exF S.Δ _

theorem upSet_vIdx (d : S.J → ℕ) (I : Finset S.J) : UpSet S (vIdx S d I) := by
  rintro g _ _ h ⟨j, hj⟩; exact ⟨j, lt_of_lt_of_le hj (S.mono g j _ _ h)⟩

theorem vIdx_insert_subset (d : S.J → ℕ) (I : Finset S.J) (j : S.J) : vIdx S d (insert j I) ⊆ vIdx S d I := by
  intro y hy
  obtain ⟨i, hi⟩ := hy
  refine ⟨i, lt_of_le_of_lt (Rat.cast_le.mpr (add_le_add (le_refl _) ?_)) hi⟩
  by_cases h : i ∈ I
  · have h' : i ∈ insert j I := Finset.mem_insert_of_mem h
    rw [if_pos h, if_pos h']
  · rw [if_neg h]
    by_cases h' : i ∈ insert j I
    · rw [if_pos h']; norm_num
    · rw [if_neg h']

theorem lt_deg_of_not_mem_vIdx_insert (d : S.J → ℕ) (I : Finset S.J) (j : S.J) (hj : j ∉ I) (y : S.X.Pt) (h : y ∈ vIdx S d I)
    (h' : y ∉ vIdx S d (insert j I)) : ((d j : ℕ) : ℝ) < S.Δ.deg j y := by
  obtain ⟨i, hi⟩ := h
  by_cases e : i = j
  · subst e; simpa [hj] using hi
  · exact absurd ⟨i, by simpa [Finset.mem_insert, e] using hi⟩ h'

theorem indexedPiece_degreeCompatible (d : S.J → ℕ) (I : Finset S.J) : (pIdx S d I).IsCuttablePiece S.Δ :=
  ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d I)⟩

theorem stable_pIdx (d : S.J → ℕ) (I : Finset S.J) : (pIdx S d I).IsStablePiece S.U :=
  stable_cut_of_upSet S (upSet_low S d _) (upSet_inter S (upSet_low S d _) (upSet_vIdx S d I))

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem step [CharZero K] (h1 : StA1 Λ l) (t2 : T2 Λ l) (t3 : T3 Λ l) (hmd : ModelProperties Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hs : SmoothOfRelativeDimension n S.X.fG) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (d : S.J → ℕ)
    (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ) (I : Finset S.J) (j : S.J) (hj : j ∉ I)
    (h : θ.KlT Λ S.U S.u f (pIdx S d I) b) : θ.KlT Λ S.U S.u f (pIdx S d (insert j I)) b := by
  have hF := TwistActionFamily.fam_generatorCorrespondences S Λ l hmd hl hL
  have inv := invariant_of_cb S θ ok
  set D : Set S.X.Pt := {y | ((d j : ℕ) : ℝ) < S.Δ.deg j y} with hD
  have cD : IsCuttable S.Δ D := by
    convert IsCuttable.up (Δ := S.Δ) j (d j : ℚ) using 1
    ext y; simp [hD]
  set lo := S.low d (1 / 2)
  let a₃ : AbstractPiece S.X.Pt := AbstractPiece.cut (lo ∩ vIdx S d I) (lo ∩ vIdx S d (insert j I))
  let a' : AbstractPiece S.X.Pt := AbstractPiece.cut (lo ∩ vIdx S d I ∩ D) (lo ∩ vIdx S d (insert j I) ∩ D)
  have c₃ : a₃.IsCuttablePiece S.Δ := ⟨IsCuttable.emp, IsCuttable.emp, IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d I),
    IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d _)⟩
  have c' : a'.IsCuttablePiece S.Δ := ⟨IsCuttable.emp, IsCuttable.emp, IsCuttable.inf (IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d I)) cD,
    IsCuttable.inf (IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d _)) cD⟩
  have s₃ : a₃.IsStablePiece S.U := stable_cut_of_upSet S (upSet_inter S (upSet_low S d _) (upSet_vIdx S d I))
    (upSet_inter S (upSet_low S d _) (upSet_vIdx S d _))
  have s' : a'.IsStablePiece S.U := stable_cut_of_upSet S (upSet_inter S (upSet_inter S (upSet_low S d _) (upSet_vIdx S d I)) (upSet_setOf_lt_deg S j _))
    (upSet_inter S (upSet_inter S (upSet_low S d _) (upSet_vIdx S d _)) (upSet_setOf_lt_deg S j _))
  have k'0 : KlA Λ S.U S.u 1 a' b := t3 O K hl hL ν n B S hs a' j (d j) (1 / 2) (by norm_num) c' s'
    (fun y hy => hy.2) (by
      rintro y ⟨⟨⟨hlo, -⟩, -⟩, hy⟩
      refine ⟨⟨hlo, ⟨j, ?_⟩⟩, ?_⟩
      · simp only [Finset.mem_insert_self, if_true]
        have : ((d j : ℕ) : ℝ) + ((1 / 2 : ℚ) : ℝ) < S.Δ.deg j y := hy
        push_cast at this ⊢; linarith
      · show ((d j : ℕ) : ℝ) < S.Δ.deg j y
        have : ((d j : ℕ) : ℝ) + ((1 / 2 : ℚ) : ℝ) < S.Δ.deg j y := hy
        push_cast at this; linarith) b
  have k' : θ.KlT Λ S.U S.u 1 a' b := by
    have := (t2 O K hl hL S.X θ S.Gn S.U hF ok.2 S.u 1 1 b).2.2.2 a' 1 k'0
    rwa [map_one] at this
  have to₃ : a₃.HasPieceMap a' := by
    rintro y' y rfl
    exact ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => hy.1, fun hy => hy.1⟩⟩
  have L₃ : a'.L = a₃.L := by
    ext y
    simp only [AbstractPiece.L, a', a₃, AbstractPiece.cut, Set.compl_empty, Set.univ_inter, Set.mem_diff, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨h1, hd⟩, h2⟩; exact ⟨h1, fun h => h2 ⟨h, hd⟩⟩
    · rintro ⟨h1, h2⟩
      have hd : y ∈ D := lt_deg_of_not_mem_vIdx_insert S d I j hj y h1.2 fun h => h2 ⟨h1.1, h⟩
      exact ⟨⟨h1, hd⟩, fun h => h2 h.1⟩
  have ex3 := CuttableCellRepresentatives.exists_modification_reps_three Λ l h1 hl hL S.Δ a₃ a' a' c₃ c' c'
  have k₃ : θ.KlT Λ S.U S.u 1 a₃ b :=
    ((t2 O K hl hL S.X θ S.Gn S.U hF ok.2 S.u 1 1 b).2.1 a₃ a' to₃ (Or.inl ⟨rfl, rfl, L₃⟩) s₃ s'
      (inv _ c₃) (inv _ c') (let ⟨μ, x, y, _, hx, hy, _⟩ := ex3; ⟨μ, x, y, hx, hy⟩)).mpr k'
  have trp : AbstractPiece.IsAbstractPieceTriple (pIdx S d I) (pIdx S d (insert j I)) a₃ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.inter_subset_inter_right _ (vIdx_insert_subset S d I j), Set.inter_subset_left⟩
  have ex := CuttableCellRepresentatives.exists_modification_reps_three Λ l h1 hl hL S.Δ (pIdx S d I) (pIdx S d (insert j I)) a₃ (indexedPiece_degreeCompatible S d I)
    (indexedPiece_degreeCompatible S d _) c₃
  have := (t2 O K hl hL S.X θ S.Gn S.U hF ok.2 S.u f 1 b).1 _ _ _ trp (stable_pIdx S d I) (stable_pIdx S d _) s₃
    (inv _ (indexedPiece_degreeCompatible S d I)) (inv _ (indexedPiece_degreeCompatible S d _)) (inv _ c₃) ex h k₃
  rwa [mul_one] at this

end StablePieceIndex
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace PieceThickening
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets EichlerShimuraIwahori.StablePieceIndex
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem thick [CharZero K] (h1 : StA1 Λ l) (t2 : T2 Λ l) (t3 : T3 Λ l) (hmd : ModelProperties Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hs : SmoothOfRelativeDimension n S.X.fG) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (d : S.J → ℕ)
    (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ) (h : θ.KlT Λ S.U S.u f (S.col d (1 / 2)) b) :
    θ.KlT Λ S.U S.u f (S.thickenedCellPiece d) b := by
  have hF := TwistActionFamily.fam_generatorCorrespondences S Λ l hmd hl hL
  have inv := invariant_of_cb S θ ok
  have cb1 : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).IsCuttablePiece S.Δ :=
    ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, isCuttable_upp S d 0⟩
  have st1 : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).IsStablePiece S.U := stable_cut_of_upSet S (upSet_low S d _) (upSet_upp S d 0)
  have k1 : θ.KlT Λ S.U S.u f (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)) b := by
    have hto : (S.col d (1 / 2)).HasPieceMap (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)) := by
      rintro y' y rfl
      exact ⟨fun hy => hy.elim, fun _ h2 => ⟨h2, fun hy => hy, fun hy => absurd hy h2⟩⟩
    have ex := CuttableCellRepresentatives.exists_modification_reps_three Λ l h1 hl hL S.Δ _ _ _ (collarPiece_degreeCompatible S d (1 / 2)) cb1 cb1
    exact ((t2 O K hl hL S.X θ S.Gn S.U hF ok.2 S.u f 1 b).2.1 _ _ hto
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by simp [ExtremeCellSystem.col, AbstractPiece.cut]⟩)) (stable_col S d _) st1
      (inv _ (collarPiece_degreeCompatible S d _)) (inv _ cb1) (let ⟨μ, x, y, _, hx, hy, _⟩ := ex; ⟨μ, x, y, hx, hy⟩)).mp h
  have k2 : θ.KlT Λ S.U S.u f (pIdx S d ∅) b := by
    have e : pIdx S d ∅ = AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0) := by
      rw [pIdx, vIdx_empty]
    rw [e]
    have hto : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).HasPieceMap
        (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)) := by
      rintro y' y rfl
      exact ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => hy, fun hy => hy.2⟩⟩
    have L : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).L =
        (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).L := by
      ext y; simp only [AbstractPiece.L, AbstractPiece.cut, Set.mem_inter_iff, Set.mem_diff, Set.mem_compl_iff]; tauto
    have cb2 : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).IsCuttablePiece S.Δ :=
      ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, IsCuttable.inf (isCuttable_low S d _) (isCuttable_upp S d 0)⟩
    have st2 : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).IsStablePiece S.U :=
      stable_cut_of_upSet S (upSet_low S d _) (upSet_inter S (upSet_low S d _) (upSet_upp S d 0))
    have ex := CuttableCellRepresentatives.exists_modification_reps_three Λ l h1 hl hL S.Δ _ _ _ cb1 cb2 cb2
    exact ((t2 O K hl hL S.X θ S.Gn S.U hF ok.2 S.u f 1 b).2.1 _ _ hto (Or.inl ⟨rfl, rfl, L⟩) st1 st2
      (inv _ cb1) (inv _ cb2) (let ⟨μ, x, y, _, hx, hy, _⟩ := ex; ⟨μ, x, y, hx, hy⟩)).mp k1
  have key : ∀ I : Finset S.J, θ.KlT Λ S.U S.u f (pIdx S d I) b := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact k2
    | insert j I hj ih => exact step S Λ l h1 t2 t3 hmd hl hL hs θ ok d f b I j hj ih
  have e : S.thickenedCellPiece d = pIdx S d Finset.univ := by rw [ExtremeCellSystem.thickenedCellPiece, pIdx, vIdx_univ]
  rw [e]; exact key _

end PieceThickening
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace DegreeRaisingChain
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

def chainStep (g : S.Gn) (R : S.X.Pt → S.X.Pt → Prop) (y' y : S.X.Pt) : Prop := ∃ m, R y' m ∧ (S.U g).Rel m y

def raisesDegreeOnWindow (j : S.J) (lo hi ε : ℝ) (k : ℕ) (P : S.X.Pt → S.X.Pt → Prop) : Prop :=
  ∀ y' y, P y' y → S.Δ.deg j y ≤ S.Δ.deg j y' ∧
    (lo < S.Δ.deg j y → S.Δ.deg j y' ≤ hi → S.Δ.deg j y + k * ε ≤ S.Δ.deg j y')

theorem raisesDegreeOnWindow_zero_eq (j : S.J) (lo hi ε : ℝ) : raisesDegreeOnWindow S j lo hi ε 0 Eq := by
  rintro y' y rfl; simp

theorem raisesDegreeOnWindow_foldr (j : S.J) (lo hi ε : ℝ) (k : ℕ) (P : S.X.Pt → S.X.Pt → Prop) (hP : raisesDegreeOnWindow S j lo hi ε k P)
    (w : List S.Gn) : raisesDegreeOnWindow S j lo hi ε k (w.foldr (chainStep S) P) := by
  induction w with
  | nil => exact hP
  | cons g w ih =>
    rintro y' y ⟨m, hm, hr⟩
    obtain ⟨h1, h2⟩ := ih y' m hm
    have h0 := S.mono g j m y hr
    exact ⟨le_trans h0 h1, fun hlo hhi => by have := h2 (lt_of_lt_of_le hlo h0) hhi; linarith⟩

theorem raisesDegreeOnWindow_foldr_succ (j : S.J) (lo hi ε : ℝ)
    (hst : ∀ y' y, (S.U (S.st j)).Rel y' y → lo < S.Δ.deg j y → S.Δ.deg j y ≤ hi → S.Δ.deg j y + ε ≤ S.Δ.deg j y')
    (k : ℕ) (P : S.X.Pt → S.X.Pt → Prop) (hP : raisesDegreeOnWindow S j lo hi ε k P) (w : List S.Gn) (hw : S.st j ∈ w) :
    raisesDegreeOnWindow S j lo hi ε (k + 1) (w.foldr (chainStep S) P) := by
  induction w with
  | nil => exact absurd hw List.not_mem_nil
  | cons g w ih =>
    rintro y' y ⟨m, hm, hr⟩
    have h0 := S.mono g j m y hr
    by_cases hg : g = S.st j
    · subst hg
      obtain ⟨h1, h2⟩ := raisesDegreeOnWindow_foldr S j lo hi ε k P hP w y' m hm
      refine ⟨le_trans h0 h1, fun hlo hhi => ?_⟩
      have h3 := hst m y hr hlo (le_trans h0 (le_trans h1 hhi))
      have h4 := h2 (lt_of_lt_of_le hlo h0) hhi
      push_cast; linarith
    · have hw' : S.st j ∈ w := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h.symm hg
        · exact h
      obtain ⟨h1, h2⟩ := ih hw' y' m hm
      exact ⟨le_trans h0 h1, fun hlo hhi => by have := h2 (lt_of_lt_of_le hlo h0) hhi; linarith⟩

def wordAll (R : ℕ) : List S.Gn := (List.replicate R (Finset.univ : Finset S.Gn).toList).flatten

theorem raisesDegreeOnWindow_wordAll (j : S.J) (lo hi ε : ℝ)
    (hst : ∀ y' y, (S.U (S.st j)).Rel y' y → lo < S.Δ.deg j y → S.Δ.deg j y ≤ hi → S.Δ.deg j y + ε ≤ S.Δ.deg j y')
    (R : ℕ) : raisesDegreeOnWindow S j lo hi ε R ((wordAll S R).foldr (chainStep S) Eq) := by
  induction R with
  | zero => exact raisesDegreeOnWindow_zero_eq S j lo hi ε
  | succ R ih =>
    have e : wordAll S (R + 1) = (Finset.univ : Finset S.Gn).toList ++ wordAll S R := by
      simp [wordAll, List.replicate_succ]
    rw [e, List.foldr_append]
    exact raisesDegreeOnWindow_foldr_succ S j lo hi ε hst R _ ih _ (by simp)

theorem prod_wd (R : ℕ) : ((wordAll S R).map MvPolynomial.X).prod = S.u ^ R := by
  simp [wordAll, ExtremeCellSystem.u, List.map_flatten, List.prod_flatten, Finset.prod_map_toList]

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem adm_wd [CharZero K] (hum : UniformStrictGrowth l) (hmo : ModEx Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (d : S.J → ℕ) (c c' : ℚ) (hc' : 0 < c') (hcc : c' < c) (hc1 : c < 1) :
    ∃ R : ℕ, AbstractPiece.Adm ((wordAll S R).foldr (chainStep S) Eq) (S.col d c') (S.col d c) := by
  have hpos : ∀ j y, 0 ≤ S.Δ.deg j y := (hmo O K hl hL ν S.X S.J S.Δ).2.2.2.2.2.1
  have hc'r : (0 : ℝ) < c' := by exact_mod_cast hc'
  have hc1r : (c : ℝ) < 1 := by exact_mod_cast hc1
  have key : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ((c : ℝ) - c') < R * ε ∧ ∀ y' y, (S.U (S.st j)).Rel y' y →
      ((d j : ℝ) - c) < S.Δ.deg j y → S.Δ.deg j y ≤ (d j : ℝ) - c' → S.Δ.deg j y + ε ≤ S.Δ.deg j y' := by
    intro j
    obtain ⟨ε, hε, hu⟩ := hum O K hl hL ν S.X S.J S.Δ (S.U (S.st j)) j (max 0 ((d j : ℚ) - c)) ((d j : ℚ) - c')
      (le_max_left _ _) (by
        intro y' y hr ha hb
        refine lt_of_le_of_ne (S.mono _ j _ _ hr) fun heq => ?_
        obtain ⟨m, hm⟩ := S.strict j y' y hr heq.symm
        have ha' : ((d j : ℝ) - c) ≤ S.Δ.deg j y := le_trans (by push_cast; exact le_max_right _ _) ha
        have hb' : S.Δ.deg j y ≤ (d j : ℝ) - c' := by have := hb; push_cast at this; exact this
        rw [hm] at ha' hb'
        have h1 : m < d j := by
          have : (m : ℝ) < d j := by linarith
          exact_mod_cast this
        have h2 : ((m : ℕ) : ℝ) + 1 ≤ d j := by exact_mod_cast h1
        linarith)
    obtain ⟨R, hR⟩ := exists_nat_gt (((c : ℝ) - c') / ε)
    refine ⟨ε, hε, R, by rwa [div_lt_iff₀ hε] at hR, fun y' y hr hlo hhi => hu y' y hr ?_ (by push_cast; exact hhi)⟩
    push_cast; exact max_le (hpos j y) hlo.le
  choose ε hε R hR hst using key
  refine ⟨∑ j, R j, ?_⟩
  intro y' y hyy
  have hQ : ∀ j, raisesDegreeOnWindow S j ((d j : ℝ) - c) ((d j : ℝ) - c') (ε j) (∑ j, R j) ((wordAll S (∑ j, R j)).foldr (chainStep S) Eq) :=
    fun j => raisesDegreeOnWindow_wordAll S j _ _ _ (hst j) _
  refine ⟨fun hy => ?_, fun _ h2 => ⟨h2, fun hy => ?_, fun hy => hy.elim⟩⟩
  · obtain ⟨j, hj⟩ := hy
    exact ⟨j, lt_of_lt_of_le hj ((hQ j) y' y hyy).1⟩
  · have hy' : ∀ j, (d j : ℝ) - c < S.Δ.deg j y := hy
    show ∀ j, (d j : ℝ) - c' < S.Δ.deg j y'
    intro j
    by_contra hn
    push_neg at hn
    obtain ⟨-, h⟩ := hQ j y' y hyy
    have h3 := h (hy' j) hn
    have hRj : (R j : ℝ) ≤ ((∑ j, R j : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h4 := mul_le_mul_of_nonneg_right hRj (hε j).le
    have h5 := hR j
    have h6 := hy' j
    linarith

theorem to_cc (d : S.J → ℕ) (c : ℚ) (hc0 : 0 < c) : (S.col d c).HasPieceMap (S.cell₃ d) := by
  rintro y' y rfl
  refine ⟨fun hy => hy, fun hN hF' => ⟨hF', fun _ => ?_, fun hy => hy.elim⟩⟩
  have hc : (0 : ℝ) < c := by exact_mod_cast hc0
  intro j
  have : S.Δ.deg j y' = d j := by
    by_contra hne
    exact hN ⟨j, hne⟩
  rw [this]; linarith

theorem to_c2 (d : S.J → ℕ) (c c' : ℚ) (h : c' < c) : (S.col d c).HasPieceMap (S.col d c') := by
  rintro y' y rfl
  refine ⟨id, fun hN _ => ⟨hN, fun hy => ?_, id⟩⟩
  have hc : (c' : ℝ) < c := by exact_mod_cast h
  intro j
  have := (hy : ∀ j, (d j : ℝ) - c' < S.Δ.deg j y') j
  linarith

theorem upp_zero_subset_deg_ne (d : S.J → ℕ) : S.upp d 0 ⊆ {y | ∃ j, S.Δ.deg j y ≠ d j} := by
  rintro y ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have : (d j : ℝ) + ((0 : ℚ) : ℝ) < S.Δ.deg j y := hj
  rw [Rat.cast_zero, add_zero] at this
  exact this.ne'

end DegreeRaisingChain
end EichlerShimuraIwahori
end
end
