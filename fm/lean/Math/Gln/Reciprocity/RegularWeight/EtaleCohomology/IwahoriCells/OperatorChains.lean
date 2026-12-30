import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace PieceMapComposition
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K]
theorem dgo_comp (hp : PieceCalculus Λ) {A : IntegralModel₂ O K} (hb : Bdd (A.Ψ Λ)) {s₁ s₂ s₃ : TruncationPiece A.M}
    (h₂ : s₂.TruncationPieceLeOver (𝟙 _) s₁) (h₃ : s₃.TruncationPieceLeOver (𝟙 _) s₂) (b : ℤ) (x : HS Λ A s₁ b) :
    dgo Λ A s₂ s₃ b (dgo Λ A s₁ s₂ b x) = dgo Λ A s₁ s₃ b x := by
  show (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id (A.Ψ Λ))).act ((TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id (A.Ψ Λ))).act x b) b =
    (TruncationPiece.lo s₃ s₁ (DerivedArrowOver.id (A.Ψ Λ))).act x b
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 A.M)) (zero_add b) (zero_add b) (zero_add 0),
    hp.comp (𝟙 A.M) (Category.comp_id _) (zero_add 0) _ _ h₃ h₂ hb hb hb, DerivedArrowOver.id_comp]
end
section
variable {P : Type}
def chainRel {I : Type} (R : I → P → P → Prop) (w : List I) : P → P → Prop :=
  w.foldr (fun g (Q : P → P → Prop) y' y => ∃ m, Q y' m ∧ R g m y) Eq
theorem adm_chain {I : Type} (R : I → P → P → Prop) (c : AbstractPiece P) (hc : ∀ g, AbstractPiece.Adm (R g) c c) (w : List I) :
    AbstractPiece.Adm (chainRel R w) c c := by
  induction w with
  | nil =>
    intro y' y h
    cases h
    exact ⟨id, fun h1 _ => ⟨h1, id, id⟩⟩
  | cons g w ih =>
    rintro y' y ⟨m, h1, h2⟩
    obtain ⟨a1, a2⟩ := hc g m y h2
    obtain ⟨b1, b2⟩ := ih y' m h1
    refine ⟨fun hy => b1 (a1 hy), fun hy hy' => ?_⟩
    have hm : m ∉ c.F := fun hm => hy' (b1 hm)
    obtain ⟨c1, c2, c3⟩ := a2 hy hm
    obtain ⟨d1, d2, d3⟩ := b2 c1 hy'
    exact ⟨d1, fun h => d2 (c2 h), fun h => d3 (c3 h)⟩
theorem mono_chain {I : Type} (R : I → P → P → Prop) (D : P → ℝ) (hm : ∀ g y' y, R g y' y → D y ≤ D y')
    (w : List I) : ∀ y' y, chainRel R w y' y → D y ≤ D y' := by
  induction w with
  | nil =>
    intro y' y h
    cases h
    exact le_rfl
  | cons g w ih =>
    rintro y' y ⟨m, h1, h2⟩
    exact (hm g m y h2).trans (ih y' m h1)
theorem grow_chain {I : Type} (R : I → P → P → Prop) (D : P → ℝ) (hm : ∀ g y' y, R g y' y → D y ≤ D y')
    (g : I) (lo hi ε : ℝ) (hε : ∀ y' y, R g y' y → lo ≤ D y → D y ≤ hi → D y + ε ≤ D y') (N : ℕ) :
    ∀ y' y, chainRel R (List.replicate N g) y' y → lo ≤ D y → hi < D y' ∨ D y + N * ε ≤ D y' := by
  induction N with
  | zero =>
    intro y' y h _
    cases h
    right
    simp
  | succ N ih =>
    rintro y' y ⟨m, h1, h2⟩ hy
    have hmy := hm g m y h2
    by_cases hh : hi < D y
    · exact Or.inl (lt_of_lt_of_le hh (hmy.trans (mono_chain R D hm _ y' m h1)))
    · have h3 := hε m y h2 hy (not_lt.1 hh)
      rcases ih y' m h1 (hy.trans hmy) with h4 | h4
      · exact Or.inl h4
      · right
        push_cast
        linarith
theorem prod_replicate {I : Type} (g : I) (N : ℕ) :
    ((List.replicate N g).map MvPolynomial.X).prod = (MvPolynomial.X g : MvPolynomial I ℤ) ^ N := by
  simp [List.map_replicate, List.prod_replicate]
def upA (a : AbstractPiece P) (X : Set P) : AbstractPiece P := ⟨a.F, a.N, a.T, a.T' ∪ X, a.le⟩
def upB (a : AbstractPiece P) (X : Set P) : AbstractPiece P := ⟨a.F, a.N, a.T, a.T' ∪ (a.T ∩ X), a.le⟩
theorem to_refl (a : AbstractPiece P) : a.HasPieceMap a := by
  intro y' y h
  cases h
  exact ⟨id, fun h1 _ => ⟨h1, id, id⟩⟩
theorem upB_to (a : AbstractPiece P) (X : Set P) : (upB a X).HasPieceMap a := by
  intro y' y h
  cases h
  exact ⟨id, fun h1 _ => ⟨h1, id, fun h => Or.inl h⟩⟩
theorem upA_to (a : AbstractPiece P) (X : Set P) : (upA a X).HasPieceMap (upB a X) := by
  intro y' y h
  cases h
  exact ⟨id, fun h1 _ => ⟨h1, id, fun h => h.elim Or.inl fun h => Or.inr h.2⟩⟩
theorem upB_L (a : AbstractPiece P) (X : Set P) : (upB a X).L = (upA a X).L := by
  ext y
  simp only [AbstractPiece.L, upA, upB, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff]
  tauto
theorem adm_upB (R : P → P → Prop) (a : AbstractPiece P) (X : Set P) (hs : AbstractPiece.Adm R a a)
    (hg : ∀ y' y, R y' y → y' ∈ a.T → y ∈ a.T → y ∈ X → y' ∈ a.T') : AbstractPiece.Adm R a (upB a X) := by
  intro y' y hr
  obtain ⟨h1, h2⟩ := hs y' y hr
  refine ⟨h1, fun hn hf => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h2 hn hf
  exact ⟨c1, c2, fun h => h.elim c3 fun h => hg y' y hr (c2 h.1) h.1 h.2⟩
end
end PieceMapComposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing PieceMapComposition
variable (Λ : Type) [CommRing Λ] {l : ℕ}
theorem stA3 (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) : CollarNilpotence Λ l := by
  classical
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq a j m e₁ he₁ hCb hStb hTm hTe₁ b
  obtain ⟨e, he0, he1, hTe⟩ : ∃ e : ℚ, 0 < e ∧ e < 1 ∧
      a.T ∩ {y | (m : ℝ) + e < S.Δ.deg j y} ⊆ a.T' := by
    refine ⟨max e₁ (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt he₁ (by norm_num), ?_⟩
    rintro y ⟨h1, h2⟩
    have : (e₁ : ℝ) ≤ ((max e₁ (1 / 2) : ℚ) : ℝ) := by exact_mod_cast le_max_left e₁ (1 / 2)
    exact hTe₁ ⟨h1, by simp only [Set.mem_ofPred_eq] at h2 ⊢; linarith⟩
  have hmd := h.md O K hl hL
  have hPBX : S.X.HasProperBaseChange Λ := hmd.2.1 S.X S.qp
  have hPB : ∀ μ : ModelModification Λ S.X, μ.B.HasProperBaseChange Λ := fun μ => (hmd.2.2.1 S.X μ).1 hPBX
  have hbdd : ∀ μ : ModelModification Λ S.X, Bdd (μ.B.Ψ Λ) := fun μ => ⟨0, (hmd.1 μ.B).2.2.1⟩
  obtain ⟨A1c1, A1c2, A1c3, -, -, A1c6, A1c7, -, A1c9, A1U⟩ := h1 O K hl hL S.X
  have hFam : Fam Λ S.U := ⟨hPBX, S.comm⟩
  obtain ⟨U1, -, U3, U4⟩ := A1U S.Gn S.U hFam
  obtain ⟨M1, M2, M3, M4, -⟩ := h.mo O K hl hL ν S.X S.J S.Δ
  obtain ⟨μ₁, -, hcut, -⟩ := M1 (ModelModification.refl Λ S.X) {(j, (m : ℚ))} (by simp)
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
    (by simpa using IsCuttable.up j ((m : ℚ) + e'))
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
    have := A1c7 μ' μ' oi sa sa a a hsa hsa (to_refl a)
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
  have hAdm : AbstractPiece.Adm (chainRel (fun g => (S.U g).Rel) (List.replicate N (S.st j))) a (upB a Xs) := by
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
  have hkil : KillsAfterInverting ρ' S.u 1 := by
    intro z
    refine ⟨N, ?_⟩
    have hu : S.u ^ N * 1 = (∏ g ∈ Finset.univ.erase (S.st j), MvPolynomial.X g) ^ N *
        (MvPolynomial.X (S.st j)) ^ N := by
      rw [Sys.u, ← Finset.mul_prod_erase Finset.univ (fun g => (MvPolynomial.X g : MvPolynomial S.Gn ℤ))
        (Finset.mem_univ (S.st j))]
      ring
    rw [hu, map_mul, Module.End.mul_apply, ← hGρ, hop b]
    simp only [LinearMap.comp_apply, hzero, map_zero]
  exact U3 μ' sa a b ρ' S.u 1 hsa hStb hρ' hkil
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CuttableCellRepresentatives
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

section cut
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J)

theorem isCuttable_all {ι : Type} (s : Finset ι) (P : ι → Set A.Pt) (h : ∀ i ∈ s, IsCuttable Δ (P i)) :
    IsCuttable Δ {y | ∀ i ∈ s, y ∈ P i} := by
  classical
  induction s using Finset.induction_on with
  | empty => convert IsCuttable.all (Δ := Δ); ext y; simp
  | insert a s ha ih =>
    have e : {y | ∀ i ∈ insert a s, y ∈ P i} = P a ∩ {y | ∀ i ∈ s, y ∈ P i} := by
      ext y; simp
    rw [e]
    exact IsCuttable.inf (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCuttable_ex {ι : Type} (s : Finset ι) (P : ι → Set A.Pt) (h : ∀ i ∈ s, IsCuttable Δ (P i)) :
    IsCuttable Δ {y | ∃ i ∈ s, y ∈ P i} := by
  classical
  induction s using Finset.induction_on with
  | empty => convert IsCuttable.emp (Δ := Δ); ext y; simp
  | insert a s ha ih =>
    have e : {y | ∃ i ∈ insert a s, y ∈ P i} = P a ∪ {y | ∃ i ∈ s, y ∈ P i} := by
      ext y; simp
    rw [e]
    exact IsCuttable.sup (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCuttable_allF [Fintype J] (r : J → ℚ) : IsCuttable Δ {y | ∀ j, (r j : ℝ) < Δ.deg j y} := by
  convert isCuttable_all Δ Finset.univ (fun j => {y | (r j : ℝ) < Δ.deg j y}) (fun j _ => IsCuttable.up j (r j)) using 1
  ext y; simp

theorem isCuttable_exF [Fintype J] (r : J → ℚ) : IsCuttable Δ {y | ∃ j, (r j : ℝ) < Δ.deg j y} := by
  convert isCuttable_ex Δ Finset.univ (fun j => {y | (r j : ℝ) < Δ.deg j y}) (fun j _ => IsCuttable.up j (r j)) using 1
  ext y; simp

theorem isCuttable_ne [Fintype J] (r : J → ℚ) : IsCuttable Δ {y | ∃ j, Δ.deg j y ≠ r j} := by
  have e : {y | ∃ j, Δ.deg j y ≠ r j} = {y | ∃ j, (r j : ℝ) < Δ.deg j y} ∪ {y | ∃ j ∈ Finset.univ, y ∈
      {y | Δ.deg j y < r j}} := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact Or.inr ⟨j, h⟩
      · exact Or.inl ⟨j, h⟩
    · rintro (⟨j, h⟩ | ⟨j, h⟩)
      · exact ⟨j, h.ne'⟩
      · exact ⟨j, h.ne⟩
  rw [e]
  exact IsCuttable.sup (isCuttable_exF Δ r) (isCuttable_ex Δ _ _ fun j _ => IsCuttable.dn j (r j))
end cut

section sys
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)

theorem low_eq (d : S.J → ℕ) (c : ℚ) : S.low d c = {y | ∀ j, (((d j : ℚ) - c : ℚ) : ℝ) < S.Δ.deg j y} := by
  ext y; simp [Sys.low]

theorem upperDegreeLocus_eq (d : S.J → ℕ) (e : ℚ) : S.upp d e = {y | ∃ j, (((d j : ℚ) + e : ℚ) : ℝ) < S.Δ.deg j y} := by
  ext y; simp [Sys.upp]

theorem isCuttable_low (d : S.J → ℕ) (c : ℚ) : IsCuttable S.Δ (S.low d c) := by
  rw [low_eq]; exact isCuttable_allF S.Δ _

theorem isCuttable_upp (d : S.J → ℕ) (e : ℚ) : IsCuttable S.Δ (S.upp d e) := by
  rw [upperDegreeLocus_eq]; exact isCuttable_exF S.Δ _

def UpS (T : Set S.X.Pt) : Prop := ∀ g y' y, (S.U g).Rel y' y → y ∈ T → y' ∈ T

theorem upStable_lowerBoundLocus (d : S.J → ℕ) (c : ℚ) : UpS S (S.low d c) :=
  fun g _ _ h hy j => lt_of_lt_of_le (hy j) (S.mono g j _ _ h)

theorem upStable_upperDegreeLocus (d : S.J → ℕ) (e : ℚ) : UpS S (S.upp d e) := by
  rintro g _ _ h ⟨j, hj⟩; exact ⟨j, lt_of_lt_of_le hj (S.mono g j _ _ h)⟩

theorem upStable_inter {T T' : Set S.X.Pt} (h : UpS S T) (h' : UpS S T') : UpS S (T ∩ T') :=
  fun g _ _ hr hy => ⟨h g _ _ hr hy.1, h' g _ _ hr hy.2⟩

theorem upStable_lt_deg (j : S.J) (x : ℝ) : UpS S {y | x < S.Δ.deg j y} :=
  fun g _ _ h hy => lt_of_lt_of_le hy (S.mono g j _ _ h)

theorem stable_cut₃ {T T' : Set S.X.Pt} (h : UpS S T) (h' : UpS S T') : (AbstractPiece.cut T T').IsStablePiece S.U := by
  intro g y' y hr
  refine ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => h g _ _ hr hy, fun hy => h' g _ _ hr hy⟩⟩

theorem stable_col₂ (d : S.J → ℕ) (c : ℚ) : (S.col d c).IsStablePiece S.U := by
  intro g y' y hr
  exact ⟨fun hy => upStable_upperDegreeLocus S d 0 g _ _ hr hy, fun _ h2 => ⟨h2, fun hy => upStable_lowerBoundLocus S d c g _ _ hr hy, fun hy => hy.elim⟩⟩

theorem stable_cell₂ (d : S.J → ℕ) : (S.cell₃ d).IsStablePiece S.U := by
  intro g y' y hr
  refine ⟨fun hy => upStable_upperDegreeLocus S d 0 g _ _ hr hy, fun h1 h2 => ⟨?_, fun _ => trivial, fun hy => hy.elim⟩⟩
  simp only [Sys.cell₃, Set.mem_setOf_eq, not_exists, not_not] at h1 ⊢
  simp only [Sys.cell₃, Sys.upp, Set.mem_setOf_eq, not_exists, not_lt, Rat.cast_zero, add_zero] at h2
  intro j
  exact le_antisymm (h2 j) ((h1 j) ▸ S.mono g j _ _ hr)

theorem collarPiece_degreeCompatible (d : S.J → ℕ) (c : ℚ) : (S.col d c).IsCuttablePiece S.Δ :=
  ⟨isCuttable_upp S d 0, isCuttable_upp S d 0, isCuttable_low S d c, IsCuttable.emp⟩

theorem cell_piece_condition (d : S.J → ℕ) : (S.cell₃ d).IsCuttablePiece S.Δ := by
  refine ⟨isCuttable_upp S d 0, ?_, IsCuttable.all, IsCuttable.emp⟩
  convert isCuttable_ne S.Δ (fun j => (d j : ℚ)) using 1
  ext y; simp [Sys.cell₃]
end sys

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem exists_modification_reps_three [CharZero K] (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
    {J : Type} (Δ : DegreeFunctions ν A J) (a₁ a₂ a₃ : AbstractPiece A.Pt) (c₁ : a₁.IsCuttablePiece Δ) (c₂ : a₂.IsCuttablePiece Δ) (c₃ : a₃.IsCuttablePiece Δ) :
    ∃ (μ : ModelModification Λ A) (s₁ s₂ s₃ : TruncationPiece μ.B.M), μ.Reps s₁ a₁ ∧ μ.Reps s₂ a₂ ∧ μ.Reps s₃ a₃ := by
  classical
  obtain ⟨μ, -, -, hμ⟩ := (h1 O K hl hL A).1 ν J Δ (ModelModification.refl Λ A)
    {a₁.F, a₁.N, a₁.T, a₁.T', a₂.F, a₂.N, a₂.T, a₂.T', a₃.F, a₃.N, a₃.T, a₃.T'} (by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
      exacts [c₁.1, c₁.2.1, c₁.2.2.1, c₁.2.2.2, c₂.1, c₂.2.1, c₂.2.2.1, c₂.2.2.2, c₃.1, c₃.2.1, c₃.2.2.1, c₃.2.2.2])
  have rep : ∀ a : AbstractPiece A.Pt, a.F ∈ ({a₁.F, a₁.N, a₁.T, a₁.T', a₂.F, a₂.N, a₂.T, a₂.T', a₃.F, a₃.N, a₃.T, a₃.T'} :
      Finset (Set A.Pt)) → a.N ∈ ({a₁.F, a₁.N, a₁.T, a₁.T', a₂.F, a₂.N, a₂.T, a₂.T', a₃.F, a₃.N, a₃.T, a₃.T'} :
      Finset (Set A.Pt)) → a.T ∈ ({a₁.F, a₁.N, a₁.T, a₁.T', a₂.F, a₂.N, a₂.T, a₂.T', a₃.F, a₃.N, a₃.T, a₃.T'} :
      Finset (Set A.Pt)) → a.T' ∈ ({a₁.F, a₁.N, a₁.T, a₁.T', a₂.F, a₂.N, a₂.T, a₂.T', a₃.F, a₃.N, a₃.T, a₃.T'} :
      Finset (Set A.Pt)) → ∃ s, μ.Reps s a := fun a hF hN hT hT' =>
    (h1 O K hl hL A).2.1 μ a (hμ _ hF) (hμ _ hN) (hμ _ hT) (hμ _ hT')
  obtain ⟨s₁, h₁⟩ := rep a₁ (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s₂, h₂⟩ := rep a₂ (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s₃, h₃⟩ := rep a₃ (by simp) (by simp) (by simp) (by simp)
  exact ⟨μ, s₁, s₂, s₃, h₁, h₂, h₃⟩

end CuttableCellRepresentatives
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CellThickeningStep
open IntegralModel₂ MiddleDegreeVanishing CuttableCellRepresentatives
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)

def vIdx (d : S.J → ℕ) (I : Finset S.J) : Set S.X.Pt :=
  {y | ∃ j, (((d j : ℚ) + (if j ∈ I then 1 / 2 else 0) : ℚ) : ℝ) < S.Δ.deg j y}

def pIdx (d : S.J → ℕ) (I : Finset S.J) : AbstractPiece S.X.Pt := AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ vIdx S d I)

theorem vIdx_empty₂ (d : S.J → ℕ) : vIdx S d ∅ = S.upp d 0 := by
  ext y; simp [vIdx, Sys.upp]

theorem vIdx_univ₂ (d : S.J → ℕ) : vIdx S d Finset.univ = S.upp d (1 / 2) := by
  ext y; simp [vIdx, Sys.upp]

theorem isCuttable_vIdx (d : S.J → ℕ) (I : Finset S.J) : IsCuttable S.Δ (vIdx S d I) := isCuttable_exF S.Δ _

theorem upStable_vIdx (d : S.J → ℕ) (I : Finset S.J) : UpS S (vIdx S d I) := by
  rintro g _ _ h ⟨j, hj⟩; exact ⟨j, lt_of_lt_of_le hj (S.mono g j _ _ h)⟩

theorem vIdx_insert_subset₂ (d : S.J → ℕ) (I : Finset S.J) (j : S.J) : vIdx S d (insert j I) ⊆ vIdx S d I := by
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

theorem lt_deg_of_mem_vIdx_diff (d : S.J → ℕ) (I : Finset S.J) (j : S.J) (hj : j ∉ I) (y : S.X.Pt) (h : y ∈ vIdx S d I)
    (h' : y ∉ vIdx S d (insert j I)) : ((d j : ℕ) : ℝ) < S.Δ.deg j y := by
  obtain ⟨i, hi⟩ := h
  by_cases e : i = j
  · subst e; simpa [hj] using hi
  · exact absurd ⟨i, by simpa [Finset.mem_insert, e] using hi⟩ h'

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem famU [CharZero K] (hmd : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) : Fam Λ S.U :=
  ⟨(hmd O K hl hL).2.1 S.X S.qp, S.comm⟩

theorem indexedPiece_degreeCompatible (d : S.J → ℕ) (I : Finset S.J) : (pIdx S d I).IsCuttablePiece S.Δ :=
  ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, IsCuttable.inf (isCuttable_low S d _) (isCuttable_vIdx S d I)⟩

theorem stable_pIdx₂ (d : S.J → ℕ) (I : Finset S.J) : (pIdx S d I).IsStablePiece S.U :=
  stable_cut₃ S (upStable_lowerBoundLocus S d _) (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_vIdx S d I))

theorem step [CharZero K] (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h3 : CollarNilpotence Λ l) (hmd : ModelProperties Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hs : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (d : S.J → ℕ)
    (f : MvPolynomial S.Gn ℤ) (b : ℤ) (I : Finset S.J) (j : S.J) (hj : j ∉ I)
    (h : KlA Λ S.U S.u f (pIdx S d I) b) : KlA Λ S.U S.u f (pIdx S d (insert j I)) b := by
  have hF := famU S Λ l hmd hl hL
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
  have s₃ : a₃.IsStablePiece S.U := stable_cut₃ S (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_vIdx S d I))
    (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_vIdx S d _))
  have s' : a'.IsStablePiece S.U := stable_cut₃ S (upStable_inter S (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_vIdx S d I)) (upStable_lt_deg S j _))
    (upStable_inter S (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_vIdx S d _)) (upStable_lt_deg S j _))
  have k' : KlA Λ S.U S.u 1 a' b := h3 O K hl hL ν n q B r S hs hq a' j (d j) (1 / 2) (by norm_num) c' s'
    (fun y hy => hy.2) (by
      rintro y ⟨⟨⟨hlo, -⟩, -⟩, hy⟩
      refine ⟨⟨hlo, ⟨j, ?_⟩⟩, ?_⟩
      · simp only [Finset.mem_insert_self, if_true]
        have : ((d j : ℕ) : ℝ) + ((1 / 2 : ℚ) : ℝ) < S.Δ.deg j y := hy
        push_cast at this ⊢; linarith
      · show ((d j : ℕ) : ℝ) < S.Δ.deg j y
        have : ((d j : ℕ) : ℝ) + ((1 / 2 : ℚ) : ℝ) < S.Δ.deg j y := hy
        push_cast at this; linarith) b
  have to₃ : a₃.HasPieceMap a' := by
    rintro y' y rfl
    exact ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => hy.1, fun hy => hy.1⟩⟩
  have L₃ : a'.L = a₃.L := by
    ext y
    simp only [AbstractPiece.L, a', a₃, AbstractPiece.cut, Set.compl_empty, Set.univ_inter, Set.mem_diff, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨h1, hd⟩, h2⟩; exact ⟨h1, fun h => h2 ⟨h, hd⟩⟩
    · rintro ⟨h1, h2⟩
      have hd : y ∈ D := lt_deg_of_mem_vIdx_diff S d I j hj y h1.2 fun h => h2 ⟨h1.1, h⟩
      exact ⟨⟨h1, hd⟩, fun h => h2 h.1⟩
  have ex3 := exists_modification_reps_three Λ l h1 hl hL S.Δ a₃ a' a' c₃ c' c'
  have k₃ : KlA Λ S.U S.u 1 a₃ b :=
    (((h2 O K hl hL S.X S.Gn S.U hF S.u 1 1 b).2.1 a₃ a' to₃ (Or.inl ⟨rfl, rfl, L₃⟩)).2 s₃ s'
      (let ⟨μ, x, y, _, hx, hy, _⟩ := ex3; ⟨μ, x, y, hx, hy⟩)).mpr k'
  have trp : AbstractPiece.IsAbstractPieceTriple (pIdx S d I) (pIdx S d (insert j I)) a₃ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Set.inter_subset_inter_right _ (vIdx_insert_subset₂ S d I j), Set.inter_subset_left⟩
  have ex := exists_modification_reps_three Λ l h1 hl hL S.Δ (pIdx S d I) (pIdx S d (insert j I)) a₃ (indexedPiece_degreeCompatible S d I) (indexedPiece_degreeCompatible S d _) c₃
  have := ((h2 O K hl hL S.X S.Gn S.U hF S.u f 1 b).1 _ _ _ trp (stable_pIdx₂ S d I) (stable_pIdx₂ S d _) s₃ ex).1 h k₃
  rwa [mul_one] at this

theorem thick [CharZero K] (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h3 : CollarNilpotence Λ l) (hmd : ModelProperties Λ l) (hl : IsUnit (l : O))
    (hL : LiftP O K) (hs : SmoothOfRelativeDimension n S.X.fG) (hq : ¬ l ∣ q) (d : S.J → ℕ)
    (f : MvPolynomial S.Gn ℤ) (b : ℤ) (h : KlA Λ S.U S.u f (S.col d (1 / 2)) b) : KlA Λ S.U S.u f (S.thickCell d) b := by
  have hF := famU S Λ l hmd hl hL
  have cb1 : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).IsCuttablePiece S.Δ :=
    ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, isCuttable_upp S d 0⟩
  have st1 : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).IsStablePiece S.U := stable_cut₃ S (upStable_lowerBoundLocus S d _) (upStable_upperDegreeLocus S d 0)
  have k1 : KlA Λ S.U S.u f (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)) b := by
    have hto : (S.col d (1 / 2)).HasPieceMap (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)) := by
      rintro y' y rfl
      exact ⟨fun hy => hy.elim, fun _ h2 => ⟨h2, fun hy => hy, fun hy => absurd hy h2⟩⟩
    have ex := exists_modification_reps_three Λ l h1 hl hL S.Δ _ _ _ (collarPiece_degreeCompatible S d (1 / 2)) cb1 cb1
    exact (((h2 O K hl hL S.X S.Gn S.U hF S.u f 1 b).2.1 _ _ hto
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by simp [Sys.col, AbstractPiece.cut]⟩))).2 (stable_col₂ S d _) st1
      (let ⟨μ, x, y, _, hx, hy, _⟩ := ex; ⟨μ, x, y, hx, hy⟩)).mp h
  have k2 : KlA Λ S.U S.u f (pIdx S d ∅) b := by
    have e : pIdx S d ∅ = AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0) := by
      rw [pIdx, vIdx_empty₂]
    rw [e]
    have hto : (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).HasPieceMap (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)) := by
      rintro y' y rfl
      exact ⟨fun hy => hy.elim, fun _ _ => ⟨fun h0 => h0, fun hy => hy, fun hy => hy.2⟩⟩
    have L : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).L = (AbstractPiece.cut (S.low d (1 / 2)) (S.upp d 0)).L := by
      ext y; simp only [AbstractPiece.L, AbstractPiece.cut, Set.mem_inter_iff, Set.mem_diff, Set.mem_compl_iff]; tauto
    have cb2 : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).IsCuttablePiece S.Δ :=
      ⟨IsCuttable.emp, IsCuttable.emp, isCuttable_low S d _, IsCuttable.inf (isCuttable_low S d _) (isCuttable_upp S d 0)⟩
    have st2 : (AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d 0)).IsStablePiece S.U :=
      stable_cut₃ S (upStable_lowerBoundLocus S d _) (upStable_inter S (upStable_lowerBoundLocus S d _) (upStable_upperDegreeLocus S d 0))
    have ex := exists_modification_reps_three Λ l h1 hl hL S.Δ _ _ _ cb1 cb2 cb2
    exact (((h2 O K hl hL S.X S.Gn S.U hF S.u f 1 b).2.1 _ _ hto (Or.inl ⟨rfl, rfl, L⟩)).2 st1 st2
      (let ⟨μ, x, y, _, hx, hy, _⟩ := ex; ⟨μ, x, y, hx, hy⟩)).mp k1
  have key : ∀ I : Finset S.J, KlA Λ S.U S.u f (pIdx S d I) b := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact k2
    | insert j I hj ih => exact step S Λ l h1 h2 h3 hmd hl hL hs hq d f b I j hj ih
  have e : S.thickCell d = pIdx S d Finset.univ := by rw [Sys.thickCell, pIdx, vIdx_univ₂]
  rw [e]; exact key _

end CellThickeningStep
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorWordChain
open IntegralModel₂ MiddleDegreeVanishing CuttableCellRepresentatives
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)

def chainStep (g : S.Gn) (R : S.X.Pt → S.X.Pt → Prop) (y' y : S.X.Pt) : Prop := ∃ m, R y' m ∧ (S.U g).Rel m y

def raisesDegreeOnWindow (j : S.J) (lo hi ε : ℝ) (k : ℕ) (P : S.X.Pt → S.X.Pt → Prop) : Prop :=
  ∀ y' y, P y' y → S.Δ.deg j y ≤ S.Δ.deg j y' ∧
    (lo < S.Δ.deg j y → S.Δ.deg j y' ≤ hi → S.Δ.deg j y + k * ε ≤ S.Δ.deg j y')

theorem raisesDegreeOnWindow_zero_eq₂ (j : S.J) (lo hi ε : ℝ) : raisesDegreeOnWindow S j lo hi ε 0 Eq := by
  rintro y' y rfl; simp

theorem raisesDegreeOnWindow_foldr₂ (j : S.J) (lo hi ε : ℝ) (k : ℕ) (P : S.X.Pt → S.X.Pt → Prop) (hP : raisesDegreeOnWindow S j lo hi ε k P)
    (w : List S.Gn) : raisesDegreeOnWindow S j lo hi ε k (w.foldr (chainStep S) P) := by
  induction w with
  | nil => exact hP
  | cons g w ih =>
    rintro y' y ⟨m, hm, hr⟩
    obtain ⟨h1, h2⟩ := ih y' m hm
    have h0 := S.mono g j m y hr
    exact ⟨le_trans h0 h1, fun hlo hhi => by have := h2 (lt_of_lt_of_le hlo h0) hhi; linarith⟩

theorem raisesDegreeOnWindow_succ_foldr (j : S.J) (lo hi ε : ℝ)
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
      obtain ⟨h1, h2⟩ := raisesDegreeOnWindow_foldr₂ S j lo hi ε k P hP w y' m hm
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

theorem raisesDegreeOnWindow_wordAll₂ (j : S.J) (lo hi ε : ℝ)
    (hst : ∀ y' y, (S.U (S.st j)).Rel y' y → lo < S.Δ.deg j y → S.Δ.deg j y ≤ hi → S.Δ.deg j y + ε ≤ S.Δ.deg j y')
    (R : ℕ) : raisesDegreeOnWindow S j lo hi ε R ((wordAll S R).foldr (chainStep S) Eq) := by
  induction R with
  | zero => exact raisesDegreeOnWindow_zero_eq₂ S j lo hi ε
  | succ R ih =>
    have e : wordAll S (R + 1) = (Finset.univ : Finset S.Gn).toList ++ wordAll S R := by
      simp [wordAll, List.replicate_succ]
    rw [e, List.foldr_append]
    exact raisesDegreeOnWindow_succ_foldr S j lo hi ε hst R _ ih _ (by simp)

theorem prod_wd (R : ℕ) : ((wordAll S R).map MvPolynomial.X).prod = S.u ^ R := by
  simp [wordAll, Sys.u, List.map_flatten, List.prod_flatten, Finset.prod_map_toList]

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
    fun j => raisesDegreeOnWindow_wordAll₂ S j _ _ _ (hst j) _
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

end OperatorWordChain
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceAnnihilationDescent
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem to_refl {P : Type} (a : AbstractPiece P) : a.HasPieceMap a := by
  rintro y' y rfl; exact ⟨id, fun h _ => ⟨h, id, id⟩⟩

theorem rep_eq [CharZero K] (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} (μ : ModelModification Λ A)
    {T T' : Set μ.B.M} {S : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S) : T = T' :=
  subset_antisymm (((h1 O K hl hL A).2.2.1 μ T T' S S h h').1.mpr subset_rfl)
    (((h1 O K hl hL A).2.2.1 μ T' T S S h' h).1.mpr subset_rfl)

theorem over_ext {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o₁ o₂ : μ'.Over μ) (h : o₁.r = o₂.r) : o₁ = o₂ := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion μ.B.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) μ.B.sq.flip inferInstance
  obtain ⟨r1, w1, p1, d1, wd1⟩ := o₁
  obtain ⟨r2, w2, p2, d2, wd2⟩ := o₂
  simp only at h
  subst h
  have : d1 = d2 := by rw [← cancel_mono μ.B.g, wd1, wd2]
  subst this
  rfl

theorem pullback_dgo [CharZero K] (hmo : ModEx Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
    {J : Type} (Δ : DegreeFunctions ν A J) (μ' μ : ModelModification Λ A) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' s'' : TruncationPiece μ'.B.M)
    (h1 : s'.TruncationPieceLeOver o.r s) (h2 : s''.TruncationPieceLeOver (𝟙 _) s') (b : ℤ) :
    o.pul s s'' b = dgo Λ μ'.B s' s'' b ∘ₗ o.pul s s' b := by
  obtain ⟨oi, hoi, hoid⟩ := ((hmo O K hl hL ν A J Δ).2.2.2.1 μ').1
  obtain ⟨o'', hr, hc⟩ := ((hmo O K hl hL ν A J Δ).2.1 μ' μ o).2.2.2.2.1 μ' oi
  have e : o'' = o := over_ext Λ o'' o (by rw [hr, hoi, Category.id_comp])
  have := hc s s' s'' h1 (by rw [hoi]; exact h2) b
  rw [e] at this
  rw [this, hoid]

theorem ex_act [CharZero K] (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} {I : Type}
    {U : I → ModelCorrespondence A A} (hF : Fam Λ U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a)
    (ha : a.IsStablePiece U) : ∃ ρ, IsAct U μ s b ρ :=
  (((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).1 μ s a b hs ha).exists

theorem equiv [CharZero K] (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {A : IntegralModel₂ O K} {I : Type}
    {U : I → ModelCorrespondence A A} (hF : Fam Λ U) (μ' μ : ModelModification Λ A) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M)
    (a a' : AbstractPiece A.Pt) (b : ℤ) (ρ ρ') (hs : μ.Reps s a) (hs' : μ'.Reps s' a') (ht : a.HasPieceMap a') (ha : a.IsStablePiece U)
    (ha' : a'.IsStablePiece U) (hρ : IsAct U μ s b ρ) (hρ' : IsAct U μ' s' b ρ') (g : MvPolynomial I ℤ) (z : HS Λ μ.B s b) :
    o.pul s s' b (ρ g z) = ρ' g (o.pul s s' b z) :=
  ((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).2.1 μ' μ o s s' a a' b ρ ρ' hs hs' ht ha ha' hρ hρ' g z

theorem act_eq_zero_of_pullback_act_eq_zero [CharZero K] (h1 : StA1 Λ l) (hmo : ModEx Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) {I : Type} {U : I → ModelCorrespondence A A} (hF : Fam Λ U)
    (μ' μ : ModelModification Λ A) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (ρ ρ') (hs : μ.Reps s a)
    (ha : a.IsStablePiece U) (hρ : IsAct U μ s b ρ) (hρ' : IsAct U μ' (s.pre o.r) b ρ') (g : MvPolynomial I ℤ)
    (z : HS Λ μ.B s b) (h : ρ' g (o.pul s (s.pre o.r) b z) = 0) : ρ g z = 0 := by
  have hs' := (h1 O K hl hL A).2.2.2.2.2.1 μ' μ o s a hs
  have eq := equiv Λ l h1 hl hL hF μ' μ o s (s.pre o.r) a a b ρ ρ' hs hs' (to_refl a) ha ha hρ hρ' g z
  have inj := (((hmo O K hl hL ν A J Δ).2.1 μ' μ o).2.2.2.2.2.1 s b).1
  apply inj
  rw [eq, h, map_zero]

end PieceAnnihilationDescent
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CollarPieceInclusions
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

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

theorem upperDegreeLocus_subset_deg_ne (d : S.J → ℕ) : S.upp d 0 ⊆ {y | ∃ j, S.Δ.deg j y ≠ d j} := by
  rintro y ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have : (d j : ℝ) + ((0 : ℚ) : ℝ) < S.Δ.deg j y := hj
  rw [Rat.cast_zero, add_zero] at this
  exact this.ne'

theorem pair_eq_closed {X : SmallScheme₂} (t : ClosedPair X) (A : Set X) (hA : IsClosed A) (h : t.T = A) (h' : t.T' = ∅) : t = ClosedPair.cl A hA := by
  obtain ⟨T, T', _, _⟩ := t
  simp only at h h'
  subst h h'
  rfl

end CollarPieceInclusions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CollarAnnihilationStep
open IntegralModel₂ MiddleDegreeVanishing CuttableCellRepresentatives PieceAnnihilationDescent CollarPieceInclusions
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem coreCol [CharZero K] (h1 : StA1 Λ l) (hmd : ModelProperties Λ l) (hmo : ModEx Λ l) (hum : UniformStrictGrowth l) (hkl : ModificationLimitVanishing Λ l)
    (hog : OperatorDiagonal Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (d : S.J → ℕ) (f : MvPolynomial S.Gn ℤ) (b : ℤ)
    (c : ℚ) (hc0 : 0 < c) (hc1 : c < 1) (hcel : KlA Λ S.U S.u f (S.cell₃ d) b) (μ₁ : ModelModification Λ S.X)
    (s₁ s₀ : TruncationPiece μ₁.B.M) (hs₁ : μ₁.Reps s₁ (S.col d c)) (hs₀ : μ₁.Reps s₀ (S.cell₃ d))
    (hcut : ∀ j ∈ (Finset.univ : Finset S.J), μ₁.Cut S.Δ j (d j : ℚ)) (ρ₁) (hρ₁ : IsAct S.U μ₁ s₁ b ρ₁)
    (z₁ : HS Λ μ₁.B s₁ b) : ∃ m : ℕ, ρ₁ (S.u ^ m * f) z₁ = 0 := by
  have hF := CellThickeningStep.famU S Λ l hmd hl hL
  have A1 := h1 O K hl hL S.X
  have c4 := A1.2.2.2.1
  obtain ⟨oi, hoi, hoid⟩ := ((hmo O K hl hL ν S.X S.J S.Δ).2.2.2.1 μ₁).1
  obtain ⟨ρ₀, hρ₀⟩ := ex_act Λ l h1 hl hL hF μ₁ s₀ (S.cell₃ d) b hs₀ (stable_cell₂ S d)
  have eqv : ∀ g z, dgo Λ μ₁.B s₁ s₀ b (ρ₁ g z) = ρ₀ g (dgo Λ μ₁.B s₁ s₀ b z) := by
    intro g z
    rw [← hoid]
    exact equiv Λ l h1 hl hL hF μ₁ μ₁ oi s₁ s₀ _ _ b ρ₁ ρ₀ hs₁ hs₀ (to_cc S d c hc0) (stable_col₂ S d c) (stable_cell₂ S d)
      hρ₁ hρ₀ g z
  obtain ⟨m, hm⟩ := hcel μ₁ s₀ ρ₀ hs₀ hρ₀ (dgo Λ μ₁.B s₁ s₀ b z₁)
  have hx : dgo Λ μ₁.B s₁ s₀ b (ρ₁ (S.u ^ m * f) z₁) = 0 := by rw [eqv]; exact hm
  have hF0 : s₀.F = s₁.F := rep_eq Λ l h1 hl hL μ₁ hs₀.1 hs₁.1
  have hsub : ((s₁.Y : Set μ₁.B.M))ᶜ ⊆ (s₀.Y : Set μ₁.B.M)ᶜ :=
    (A1.2.2.1 μ₁ _ _ _ _ hs₁.2.1 hs₀.2.1).1.mpr (upperDegreeLocus_subset_deg_ne S d)
  have hY : s₀.Y ≤ s₁.Y := by
    intro x hx
    by_contra hn
    exact hsub hn hx
  have hsp : μ₁.B.spᶜ ⊆ s₀.Y := by
    intro x hx
    by_contra hn
    exact hx (hs₀.2.1.2.1 hn)
  have ht0 : s₀.t = spP μ₁.B :=
    pair_eq_closed s₀.t _ _ (rep_eq Λ l h1 hl hL μ₁ hs₀.2.2.1 (c4 μ₁).2) (rep_eq Λ l h1 hl hL μ₁ hs₀.2.2.2 (c4 μ₁).1)
  have hpts : ∀ y : μ₁.B.Pt, y.red.pt ∈ s₁.Y → (∀ j ∈ (Finset.univ : Finset S.J),
      S.Δ.deg j (y.map μ₁.a μ₁.ov) ≤ (((d j : ℚ)) : ℝ)) ∧ (y.red.pt ∈ s₀.Y ↔
      ∀ j ∈ (Finset.univ : Finset S.J), S.Δ.deg j (y.map μ₁.a μ₁.ov) = (((d j : ℚ)) : ℝ)) := by
    intro y hy
    have e1 := hs₁.2.1.2.2 y
    have e0 := hs₀.2.1.2.2 y
    refine ⟨fun j _ => ?_, fun h0 j _ => ?_, fun hall => ?_⟩
    · by_contra hn
      push_neg at hn
      refine (e1.mpr ⟨j, ?_⟩) hy
      show (d j : ℝ) + ((0 : ℚ) : ℝ) < _
      simpa using hn
    · by_contra hn
      exact (e0.mpr ⟨j, by simpa using hn⟩) h0
    · by_contra h0
      obtain ⟨j, hj⟩ := e0.mp h0
      exact hj (by simpa using hall j (Finset.mem_univ j))
  have hT : μ₁.Rep s₁.t.T {y | ∀ j ∈ (Finset.univ : Finset S.J), (((d j : ℚ)) : ℝ) - c < S.Δ.deg j y} := by
    convert hs₁.2.2.1 using 1
    ext y; simp [Sys.col, Sys.low]
  have hT'0 : s₁.t.T' = ∅ := rep_eq Λ l h1 hl hL μ₁ hs₁.2.2.2 (c4 μ₁).1
  obtain ⟨c₀, hc₀, hK⟩ := (hkl O K hl hL ν S.X S.J S.Δ Finset.univ (fun j => (d j : ℚ)) μ₁ s₁ s₀ hcut hsp hF0
    hY ht0 hpts b).2 c hc0 hT'0 hT _ hx
  have hc₀' : (0 : ℚ) < min c₀ (c / 2) := lt_min hc₀ (by linarith)
  have hcc : min c₀ (c / 2) < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨μ₂, o, -, hμ₂⟩ := A1.1 ν S.J S.Δ μ₁ {S.low d (min c₀ (c / 2))} (by
    intro S' hS'
    rw [Finset.mem_singleton] at hS'
    subst hS'
    exact isCuttable_low S d _)
  obtain ⟨T, hT2⟩ := hμ₂ _ (Finset.mem_singleton_self _)
  have hT2' : μ₂.Rep T {y | ∀ j ∈ (Finset.univ : Finset S.J), (((d j : ℚ)) : ℝ) - min c₀ (c / 2) < S.Δ.deg j y} := by
    convert hT2 using 1; ext y; simp [Sys.low]
  have hx2 := hK μ₂ o (min c₀ (c / 2)) T hT2' hc₀' (min_le_left _ _)
  have hs₂ : μ₂.Reps (s₁.pre o.r) (S.col d c) := A1.2.2.2.2.2.1 μ₂ μ₁ o s₁ _ hs₁
  have hs₂' : μ₂.Reps ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)) (S.col d (min c₀ (c / 2))) :=
    ⟨hs₂.1, hs₂.2.1, hT2, (c4 μ₂).1⟩
  obtain ⟨oi2, hoi2, -⟩ := ((hmo O K hl hL ν S.X S.J S.Δ).2.2.2.1 μ₂).1
  have le22' : ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)).TruncationPieceLeOver (𝟙 _) (s₁.pre o.r) := by
    have := A1.2.2.2.2.2.2.1 μ₂ μ₂ oi2 _ _ _ _ hs₂ hs₂' (to_c2 S d c _ hcc)
    rwa [hoi2] at this
  have le22 : (s₁.pre o.r).TruncationPieceLeOver (𝟙 _) (s₁.pre o.r) := by
    have := A1.2.2.2.2.2.2.1 μ₂ μ₂ oi2 _ _ _ _ hs₂ hs₂ (to_refl _)
    rwa [hoi2] at this
  have le21 : (s₁.pre o.r).TruncationPieceLeOver o.r s₁ := A1.2.2.2.2.2.2.1 μ₂ μ₁ o _ _ _ _ hs₁ hs₂ (to_refl _)
  obtain ⟨ρ₂, hρ₂⟩ := ex_act Λ l h1 hl hL hF μ₂ (s₁.pre o.r) (S.col d c) b hs₂ (stable_col₂ S d c)
  obtain ⟨R, hadm⟩ := OperatorWordChain.adm_wd S Λ l hum hmo hl hL d c _ hc₀' hcc hc1
  obtain ⟨G, hGrel, hGop⟩ := (A1.2.2.2.2.2.2.2.2.2 S.Gn S.U hF).2.2.2 μ₂ (OperatorWordChain.wordAll S R)
  have hGadm : G.Adm ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)) (s₁.pre o.r) :=
    A1.2.2.2.2.2.2.2.2.1 S.X μ₂ μ₂ G _ _ _ _ hs₂' hs₂ _ hGrel hadm
  have pb : μ₂.B.HasProperBaseChange Λ := ((hmd O K hl hL).2.2.1 S.X μ₂).1 ((hmd O K hl hL).2.1 S.X S.qp)
  have hfac := ((hog O K hl hL).2.1 μ₂.B μ₂.B G pb _ _ _ _ le22' hGadm le22).2 b
  have hGρ := (hGop _ (S.col d c) b ρ₂ hs₂ (stable_col₂ S d c) hρ₂).2
  rw [OperatorWordChain.prod_wd] at hGρ
  have hv : ρ₂ (S.u ^ R) (o.pul s₁ (s₁.pre o.r) b (ρ₁ (S.u ^ m * f) z₁)) = 0 := by
    rw [← hGρ, hfac]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    have hp := LinearMap.congr_fun (pullback_dgo Λ l hmo hl hL S.Δ μ₂ μ₁ o s₁ _ _ le21 le22' b) (ρ₁ (S.u ^ m * f) z₁)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hp
    rw [← hp, hx2, map_zero, map_zero]
  refine ⟨R + m, act_eq_zero_of_pullback_act_eq_zero Λ l h1 hmo hl hL S.Δ hF μ₂ μ₁ o s₁ (S.col d c) b ρ₁ ρ₂ hs₁ (stable_col₂ S d c) hρ₁ hρ₂ _ z₁ ?_⟩
  rw [pow_add, mul_assoc, map_mul]
  change ρ₂ (S.u ^ R) (ρ₂ (S.u ^ m * f) (o.pul s₁ (s₁.pre o.r) b z₁)) = 0
  rw [← equiv Λ l h1 hl hL hF μ₂ μ₁ o s₁ (s₁.pre o.r) _ _ b ρ₁ ρ₂ hs₁ hs₂ (to_refl _) (stable_col₂ S d c) (stable_col₂ S d c)
    hρ₁ hρ₂ (S.u ^ m * f) z₁]
  exact hv

end CollarAnnihilationStep
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CollarAnnihilation₂
open IntegralModel₂ MiddleDegreeVanishing CuttableCellRepresentatives PieceAnnihilationDescent
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem kills_collar_of_kills_cell [CharZero K] (h1 : StA1 Λ l) (hmd : ModelProperties Λ l) (hmo : ModEx Λ l) (hum : UniformStrictGrowth l) (hkl : ModificationLimitVanishing Λ l)
    (hog : OperatorDiagonal Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (d : S.J → ℕ) (f : MvPolynomial S.Gn ℤ) (b : ℤ)
    (c : ℚ) (hc0 : 0 < c) (hc1 : c < 1) (hcel : KlA Λ S.U S.u f (S.cell₃ d) b) :
    KlA Λ S.U S.u f (S.col d c) b := by
  classical
  intro μ s ρ hs hρ z
  have hF := CellThickeningStep.famU S Λ l hmd hl hL
  have A1 := h1 O K hl hL S.X
  have M := hmo O K hl hL ν S.X S.J S.Δ
  obtain ⟨μa, oa, hcuta, -⟩ := M.1 μ (Finset.univ.image fun j => (j, (d j : ℚ))) (by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact Nat.cast_nonneg _)
  obtain ⟨μ₁, o1, -, hrep⟩ := A1.1 ν S.J S.Δ μa {S.upp d 0, {y | ∃ j, S.Δ.deg j y ≠ d j}} (by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with h | h <;> subst h
    · exact isCuttable_upp S d 0
    · convert isCuttable_ne S.Δ (fun j => (d j : ℚ)) using 1
      ext y; simp)
  obtain ⟨o, -, -⟩ := (M.2.1 μa μ oa).2.2.2.2.1 μ₁ o1
  have hcut : ∀ j ∈ (Finset.univ : Finset S.J), μ₁.Cut S.Δ j (d j : ℚ) := fun j _ =>
    (M.2.1 μ₁ μa o1).2.2.1 j _ (hcuta (j, (d j : ℚ)) (by simp))
  obtain ⟨s₀, hs₀⟩ := A1.2.1 μ₁ (S.cell₃ d) (hrep _ (by simp [Sys.cell₃])) (hrep _ (by simp [Sys.cell₃]))
    ⟨_, (A1.2.2.2.1 μ₁).2⟩ ⟨_, (A1.2.2.2.1 μ₁).1⟩
  have hs₁ : μ₁.Reps (s.pre o.r) (S.col d c) := A1.2.2.2.2.2.1 μ₁ μ o s _ hs
  obtain ⟨ρ₁, hρ₁⟩ := ex_act Λ l h1 hl hL hF μ₁ (s.pre o.r) (S.col d c) b hs₁ (stable_col₂ S d c)
  obtain ⟨m, hm⟩ := CollarAnnihilationStep.coreCol S Λ l h1 hmd hmo hum hkl hog hl hL d f b c hc0 hc1 hcel μ₁ (s.pre o.r) s₀ hs₁ hs₀
    hcut ρ₁ hρ₁ (o.pul s (s.pre o.r) b z)
  exact ⟨m, act_eq_zero_of_pullback_act_eq_zero Λ l h1 hmo hl hL S.Δ hF μ₁ μ o s (S.col d c) b ρ ρ₁ hs (stable_col₂ S d c) hρ hρ₁ _ z hm⟩

end CollarAnnihilation₂

theorem stA4 (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l)
    (h3 : CollarNilpotence Λ l) : LimitCellToThickCell Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d f b
  exact ⟨fun c hc0 hc1 hcel => CollarAnnihilation₂.kills_collar_of_kills_cell S Λ l h1 h.md h.mo h.um h.kl h.og hl hL d f b c hc0 hc1 hcel,
    CellThickeningStep.thick S Λ l h1 h2 h3 h.md hl hL hs hq d f b⟩

end NearbyCycles
end
end
