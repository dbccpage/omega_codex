import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.EmbeddingClassesFinite
variable {p : ℕ} [Fact p.Prime]

theorem finite_quot {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) : Finite (Γ p ⧸ H) :=
  Subgroup.quotient_finite_of_isOpen H o

theorem cls_ex {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (Ks : ℕ) (hK : Nat.card (Γ p ⧸ H) ≤ Ks) :
    ∃ cls : Γ p → Fin Ks, (∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) ∧
      ∀ δ δ', cls δ = cls δ' → Classicality.SameFixedFieldEmbedding H δ δ' := by
  have := finite_quot o
  let e := Finite.equivFin (Γ p ⧸ H)
  refine ⟨fun δ => Fin.castLE hK (e (QuotientGroup.mk δ)), fun δ s hs => ?_, fun δ δ' h => ?_⟩
  · simp only [QuotientGroup.mk_mul_of_mem δ hs]
  · have h1 : (QuotientGroup.mk δ : Γ p ⧸ H) = QuotientGroup.mk δ' := e.injective (Fin.castLE_injective hK h)
    have h2 : δ⁻¹ * δ' ∈ H := QuotientGroup.eq.1 h1
    intro a ha
    have := ha _ h2
    rw [AlgEquiv.mul_apply] at this
    have e3 : δ' a = δ ((δ⁻¹ : Γ p) (δ' a)) := by simp
    rw [e3, this]

end EichlerShimuraIwahori.EmbeddingClassesFinite
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace EichlerShimuraIwahori.LocalOutputData
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}

structure LocOut (l n₀ m Ks : ℕ) [Fact l.Prime] where
  H : Subgroup (Γ l)
  C : LRep l m
  J : Matrix (Fin m) (Fin m) ℤ
  S : Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ m
  X : Fin (Ks + 1) → AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)

def LocOut.Ok {Ks : ℕ} (D : LocOut l n₀ m Ks) (c : ℕ) (K : Fld) (R' R : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)) (ν' ν : LocalLiftingRing.HodgeTateWeightFamily l)
    (P : Ideal Zb) (j : Qb →+* Ql l) : Prop :=
  (IsOpen (D.H : Set (Γ l)) ∧ D.H ≤ localGaloisComap j K P ∧ SemistableCompatibility.LocalWeightChangeData D.H (fun _ => D.C) c Ks D.S) ∧
  ((∀ k : Fin Ks, k.val = 0 → SemistableCompatibility.Real j D.H (D.X 0) ((D.S k).pt (fun _ => D.C) 0)) ∧
    ∀ k : Fin Ks, SemistableCompatibility.Real j D.H (D.X k.succ) ((D.S k).pt (fun _ => D.C) 1)) ∧
  (∀ δ : Γ l, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((D.S k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp j)) ∧
    (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((D.S k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp j)) ∧
    ∀ (k k' : Fin Ks), k'.val = k.val + 1 →
      Finset.univ.val.map ((D.S k').wt 0 δ) = Finset.univ.val.map ((D.S k).wt 1 δ)) ∧
  (SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 D.J) (localPullbackRep j R') (localPullbackRep j (D.X 0)) ∧
    SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 D.J) (localPullbackRep j (D.X (Fin.last Ks))) (localPullbackRep j R)) ∧
  (∃ U ≤ D.H, IsOpen (U : Set (Γ l)) ∧ SSt U (localPullbackRep j R') ∧
    ∀ V ≤ U, IsOpen (V : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric V (localPullbackRep j R')) ∧
  (∀ s, SSt D.H (localPullbackRep j (D.X s)) ∧ DeR D.H (localPullbackRep j (D.X s)) ∧ IsIntegralRepOn D.H (localPullbackRep j (D.X s)) ∧
    (∀ V ≤ D.H, IsOpen (V : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric V (localPullbackRep j (D.X s))) ∧
    ∀ δ : Γ l, ∃ M, HasHT D.H (localPullbackRep j (D.X s)) δ M ∧
      (M = ν' ((δ : Ql l →+* Ql l).comp j) ∨ M = ν ((δ : Ql l →+* Ql l).comp j))) ∧
  ∀ s, ∃ χs : Fin n₀ → Γ l → (Qp l)ˣ, SemistableCompatibility.GenData D.H D.C χs ∧
    ∀ h ∈ D.H, localPullbackRep j (D.X s) h = SemistableCompatibility.sumCharTensor χs (fun _ => D.C) h

end EichlerShimuraIwahori.LocalOutputData
end
end
section

open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.EmbeddingClassChain

theorem chain {Ks : ℕ} {α : Type} (w0 w1 : Fin Ks → α) (B : Fin Ks → Prop) (A A' : α)
    (hmid : ∀ (k k' : Fin Ks), k'.val = k.val + 1 → w0 k' = w1 k)
    (hfirst : ∀ k : Fin Ks, k.val = 0 → w0 k = A) (hlast : ∀ k : Fin Ks, k.val + 1 = Ks → w1 k = A')
    (hnot : ∀ k, ¬ B k → w1 k = w0 k) (huniq : ∀ k k', B k → B k' → k = k') :
    ∀ k, w1 k = A ∨ w1 k = A' := by
  have fwd : ∀ n (hn : n < Ks), (∀ k : Fin Ks, k.val ≤ n → ¬ B k) → w1 ⟨n, hn⟩ = A := by
    intro n
    induction n with
    | zero => intro hn h; rw [hnot _ (h _ le_rfl)]; exact hfirst _ rfl
    | succ n ih =>
      intro hn h
      rw [hnot _ (h _ le_rfl), hmid ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl]
      exact ih (by omega) fun k hk => h k (by omega)
  have bwd : ∀ d n (hn : n < Ks), n + d + 1 = Ks → (∃ k : Fin Ks, k.val ≤ n ∧ B k) → w1 ⟨n, hn⟩ = A' := by
    intro d
    induction d with
    | zero => intro n hn e _; exact hlast _ (by simpa using e)
    | succ d ih =>
      intro n hn e ⟨k, hk, hB⟩
      have h1 : n + 1 < Ks := by omega
      have := ih (n + 1) h1 (by omega) ⟨k, by omega, hB⟩
      rw [← this, hnot ⟨n + 1, h1⟩ fun hB' => by
        have := huniq _ _ hB hB'; rw [Fin.ext_iff] at this; simp at this; omega]
      exact (hmid ⟨n, hn⟩ ⟨n + 1, h1⟩ rfl).symm
  intro k
  by_cases h : ∃ k' : Fin Ks, k'.val ≤ k.val ∧ B k'
  · exact Or.inr (bwd (Ks - k.val - 1) k.val k.2 (by omega) h)
  · exact Or.inl (fwd k.val k.2 fun k' hk hB => h ⟨k', hk, hB⟩)

end EichlerShimuraIwahori.EmbeddingClassChain
end
end
section

open scoped Matrix Kronecker
open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.CharacterTupleTensor
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensor_congr {χ χ' : Fin n₀ → Γ p → (Qp p)ˣ} (C : Fin n₀ → LRep p m) {g : Γ p} (h : ∀ a, χ a g = χ' a g) :
    SemistableCompatibility.sumCharTensor χ C g = SemistableCompatibility.sumCharTensor χ' C g := by
  simp only [SemistableCompatibility.sumCharTensor, h]

theorem sumCharTensor_ten (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) :
    SemistableCompatibility.IsTensorOn Set.univ (dgL χ) C (SemistableCompatibility.sumCharTensor χ fun _ => C) := by
  intro g _
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp [SemistableCompatibility.sumCharTensor, SemistableCompatibility.reindexedKronecker₂, dgL, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.scalar_apply]

end EichlerShimuraIwahori.CharacterTupleTensor
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.LocalOutputExistence
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}

theorem stage2 (hL : SemistableCompatibility.T.SemistableLocalLaws) {ι : Ql l ≃+* ℂ} {K : Fld} {R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l}
    {P : Ideal Zb} {j : Qb →+* Ql l} (hP : Ind j P) (hM : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (drR : SemistableCompatibility.DrW K μ R) (drR' : SemistableCompatibility.DrW K μ' R') (pure : ∃ Hp w, SemistableCompatibility.IsWeilDelignePure ι w Hp (localPullbackRep j R'))
    {c Ks : ℕ} {H' : Subgroup (Γ l)} {C : LRep l m} {J : Matrix (Fin m) (Fin m) ℤ} {χ' χ : Fin n₀ → Γ l → (Qp l)ˣ}
    {cls : Γ l → Fin Ks} {S : Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ m} (le : H' ≤ localGaloisComap j K P)
    (rel : SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) (localPullbackRep j R) (SemistableCompatibility.sumCharTensor χ fun _ => C) ∧
      SemistableCompatibility.OrbitConnected (SemistableCompatibility.reindexedKronecker₂ 1 J) (localPullbackRep j R') (SemistableCompatibility.sumCharTensor χ' fun _ => C))
    (Y : SemistableCompatibility.LocalWeightChangeConclusion H' C (fun _ => C) J χ' χ c Ks cls S) :
    ∃ X, (LocalOutputData.LocOut.mk H' C J S X).Ok c K R' R μ' μ P j := by
  obtain ⟨o, pk, -, hht, r0, rL, -, -, -, gd, props⟩ := Y
  have pos := pk.pos
  let k0 : Fin Ks := ⟨0, pos⟩
  let kL : Fin Ks := ⟨Ks - 1, by omega⟩
  have pp : ∀ k (e : ℕ), e ≤ 1 → SSt H' ((S k).pt (fun _ => C) e) ∧ IsIntegralRepOn H' ((S k).pt (fun _ => C) e) ∧
      SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ 1 J) H' ((S k).pt (fun _ => C) e) ∧
      ∀ H'' ≤ H', IsOpen (H'' : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric H'' ((S k).pt (fun _ => C) e) := by
    intro k e he
    interval_cases e
    · exact props k _ (Set.mem_insert _ _)
    · exact props k _ (Set.mem_insert_of_mem _ rfl)
  have ex : ∀ k (e : ℕ), e ≤ 1 → ∃ σ : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l),
      ∀ g ∈ H', localPullbackRep j σ g = (S k).pt (fun _ => C) e g := fun k e he =>
    push_ex j (pp k e he).1.1 (pp k e he).2.1
  choose σ hσ using ex
  let X : Fin (Ks + 1) → AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l) := Fin.cases (σ k0 0 (by norm_num)) fun k => σ k 1 le_rfl
  have base : ∀ s : Fin (Ks + 1), ∃ k e, ∃ he : e ≤ 1, X s = σ k e he ∧ (e = 0 → k = k0) := fun s =>
    Fin.cases ⟨k0, 0, by norm_num, rfl, fun _ => rfl⟩ (fun k => ⟨k, 1, le_rfl, rfl, by simp⟩) s
  have htl : ∀ k e (he : e ≤ 1), IsHodgeTateLocal H' ((S k).pt (fun _ => C) e) := fun k e he =>
    HodgeTateLocalCondition.isHodgeTateLocal_of_sSt hL (pp k e he).1
  have mid : ∀ (k k' : Fin Ks), k'.val = k.val + 1 → ∀ g ∈ H',
      (S k').pt (fun _ => C) 0 g = (S k).pt (fun _ => C) 1 g := fun k k' e g hg =>
    CharacterTupleTensor.sumCharTensor_congr _ fun a => by
      show (S k').χ a g * (S k').θ a g ^ 0 = (S k).chi 1 a g
      rw [pow_zero, mul_one]; exact pk.mid k k' e a g hg
  have w01 : ∀ δ (k k' : Fin Ks), k'.val = k.val + 1 →
      Finset.univ.val.map ((S k').wt 0 δ) = Finset.univ.val.map ((S k).wt 1 δ) := fun δ k k' e =>
    (hht k' δ).1.uniq (((LocalPropertyRestriction.tr o (mid k k' e)).2.2.1 (htl k 1 le_rfl)).2 δ _ |>.1 (hht k δ).2)
  have sR' := HodgeTateLocalCondition.side hL hP (drR' P hM hl) le (pp k0 0 (by norm_num)).1 (pp k0 0 (by norm_num)).2.2.1
    (pp k0 0 (by norm_num)).2.1 ((hL l).2.2.1.symm _ _ _ _ (rel.2.trans (r0 k0 rfl)))
    (fun δ => Finset.univ.val.map ((S k0).wt 0 δ)) fun δ => (hht k0 δ).1
  have sR := HodgeTateLocalCondition.side hL hP (drR P hM hl) le (pp kL 1 le_rfl).1 (pp kL 1 le_rfl).2.2.1
    (pp kL 1 le_rfl).2.1 ((rL kL (by simp [kL]; omega)).trans ((hL l).2.2.1.symm _ _ _ _ rel.1))
    (fun δ => Finset.univ.val.map ((S kL).wt 1 δ)) fun δ => (hht kL δ).2
  have hnot : ∀ δ (k : Fin Ks), ¬ (S k).IsB δ → (S k).wt 1 δ = (S k).wt 0 δ := fun δ k hB => by
    funext x; simp [SemistableCompatibility.WeightChangeStepData.wt, ((pk.ok k).th _).2 δ hB]
  have chn : ∀ δ (k : Fin Ks), Finset.univ.val.map ((S k).wt 1 δ) = μ' ((δ : Ql l →+* Ql l).comp j) ∨
      Finset.univ.val.map ((S k).wt 1 δ) = μ ((δ : Ql l →+* Ql l).comp j) := fun δ =>
    EmbeddingClassChain.chain (fun k => Finset.univ.val.map ((S k).wt 0 δ)) (fun k => Finset.univ.val.map ((S k).wt 1 δ))
      (fun k => (S k).IsB δ) _ _ (w01 δ) (fun k hk => by obtain rfl : k = k0 := Fin.ext hk; exact sR'.1 δ)
      (fun k hk => by obtain rfl : k = kL := Fin.ext (by simp [kL]; omega); exact sR.1 δ)
      (fun k hB => by simp only [hnot δ k hB]) fun k k' a b => (pk.part δ).unique a b
  have eL : (Fin.last Ks) = kL.succ := Fin.ext (by simp [kL]; omega)
  obtain ⟨H₂, le₂, o₂, s₂⟩ := sR'.2
  obtain ⟨Hp, wp, hp⟩ := pure
  have op : IsOpen (Hp : Set (Γ l)) := by obtain ⟨r, N, hw, -⟩ := hp; exact hw.1.1
  refine ⟨X, ⟨o, le, pk⟩, ⟨fun k hk => ?_, fun k => hσ k 1 le_rfl⟩, fun δ => ⟨fun k hk => ?_, fun k hk => ?_, w01 δ⟩,
    ⟨?_, ?_⟩, ⟨H₂ ⊓ Hp, inf_le_left.trans le₂, o₂.inter op, (LocalPropertyRestriction.rs (o₂.inter op) inf_le_left).1 s₂,
      fun V hV oV => (hL l).2.2.2.1.gen ι wp _ Hp V _ hp (hV.trans inf_le_right) oV⟩, fun s => ?_, fun s => ?_⟩
  · obtain rfl : k = k0 := Fin.ext hk; exact hσ k0 0 _
  · obtain rfl : k = k0 := Fin.ext hk; exact sR'.1 δ
  · obtain rfl : k = kL := Fin.ext (by simp [kL]; omega); exact sR.1 δ
  · exact (rel.2.trans (r0 k0 rfl)).tail (Or.inl ⟨H', 1, (pp k0 0 (by norm_num)).1, (pp k0 0 (by norm_num)).2.2.1,
      (pp k0 0 (by norm_num)).2.1, LocalPropertyRestriction.integralLocal_of_le_of_eqOn (pp k0 0 (by norm_num)).2.1 le_rfl (hσ k0 0 _),
      fun g hg => by simp [X, hσ k0 0 _ g hg]⟩)
  · rw [eL]
    refine Relation.ReflTransGen.head (Or.inl ⟨H', 1, LocalPropertyRestriction.sSt_tr (pp kL 1 le_rfl).1 le_rfl o (hσ kL 1 le_rfl),
      LocalPropertyRestriction.localType_of_le_of_eqOn (pp kL 1 le_rfl).2.2.1 le_rfl o (hσ kL 1 le_rfl),
      LocalPropertyRestriction.integralLocal_of_le_of_eqOn (pp kL 1 le_rfl).2.1 le_rfl (hσ kL 1 le_rfl), (pp kL 1 le_rfl).2.1,
      fun g hg => by simp [X, hσ kL 1 le_rfl g hg]⟩) ?_
    exact (rL kL (by simp [kL]; omega)).trans ((hL l).2.2.1.symm _ _ _ _ rel.1)
  · obtain ⟨k, e, he, hX, h0⟩ := base s
    dsimp only
    rw [hX]
    have ee := hσ k e he
    refine ⟨LocalPropertyRestriction.sSt_tr (pp k e he).1 le_rfl o ee, (hL l).1.dR _ _ _ (LocalPropertyRestriction.sSt_tr (pp k e he).1 le_rfl o ee),
      LocalPropertyRestriction.integralLocal_of_le_of_eqOn (pp k e he).2.1 le_rfl ee,
      fun V hV oV => LocalPropertyRestriction.genL_tr ((pp k e he).2.2.2 V hV oV) oV fun g hg => ee g (hV hg), fun δ => ?_⟩
    have tt := ((LocalPropertyRestriction.tr o ee).2.2.1 (htl k e he)).2 δ
    interval_cases e
    · obtain rfl := h0 rfl
      exact ⟨_, (tt _).1 (hht k0 δ).1, Or.inl (sR'.1 δ)⟩
    · exact ⟨_, (tt _).1 (hht k δ).2, chn δ k⟩
  · obtain ⟨k, e, he, hX, -⟩ := base s
    dsimp only
    rw [hX]
    refine ⟨(S k).chi e, ?_, hσ k e he⟩
    interval_cases e
    · exact (gd k).1
    · exact (gd k).2

end EichlerShimuraIwahori.LocalOutputExistence
end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.HodgeTateEmbeddingFunction
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}

theorem emb_inj {j : Qb →+* Ql l} {δ δ' : Γ l}
    (h : (δ : Ql l →+* Ql l).comp j = (δ' : Ql l →+* Ql l).comp j) : δ = δ' := by
  have e1 : res j (δ⁻¹ * δ') = res j 1 := AlgEquiv.ext fun x => j.injective (by
    rw [res_spec, res_spec]
    have := congrArg (fun f => f x) h
    simp only [RingHom.comp_apply] at this
    have h2 : δ (j x) = δ' (j x) := this
    simp [AlgEquiv.mul_apply, ← h2])
  exact (inv_mul_eq_one.1 (res_inj j e1))

def htF (j : Qb →+* Ql l) (f : Γ l → Multiset ℤ) : (Qb →+* Ql l) → Multiset ℤ := fun j' =>
  if h : ∃ δ : Γ l, (δ : Ql l →+* Ql l).comp j = j' then f h.choose else 0

theorem htF_eq (j : Qb →+* Ql l) (f : Γ l → Multiset ℤ) (δ : Γ l) :
    htF j f ((δ : Ql l →+* Ql l).comp j) = f δ := by
  have h : ∃ δ' : Γ l, (δ' : Ql l →+* Ql l).comp j = (δ : Ql l →+* Ql l).comp j := ⟨δ, rfl⟩
  rw [htF, dif_pos h, emb_inj h.choose_spec]

theorem holds_at_field {K : Fld} {R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)} {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l} {lo hi : ℤ}
    (repR' : IsRep (Gal K) R') (drR' : SemistableCompatibility.DrW K μ' R') (box : ∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi)
    {c Ks : ℕ} {P : Ideal Zb} {j : Qb →+* Ql l} (hP : Ind j P) (D : LocalOutputData.LocOut l n₀ m Ks)
    (ok : D.Ok c K R' R μ' μ P j) {U : Subgroup (Γ l)} (hU : U ≤ D.H) (sU : SSt U (localPullbackRep j R'))
    (gU : ∀ V ≤ U, IsOpen (V : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric V (localPullbackRep j R'))
    {k : Fld} [FiniteDimensional ℚ k] (lk : AutomorphyLiftingStatement.loc k P ≤ Gal K) (hk : localGaloisComap j k P ≤ U) :
    ∀ σ ∈ insert R' (Set.range D.X), IsRep (AutomorphyLiftingStatement.loc k P) σ ∧ SemistableCompatibility.IsSemistableWeightsInRange (n₀ * m) lo hi k P σ ∧ SemistableCompatibility.GenAt k P σ := by
  rintro σ (rfl | ⟨s, rfl⟩)
  · refine ⟨repR'.mono lk, ⟨LocalPropertyAllPlaces.semistable_of_pullback hP hk (repR'.mono lk) sU, μ',
      deRham_restrict_iso (PadicHodge.local_admissibility_laws l) inferInstance (fun g hg => ⟨hg.1, lk hg⟩) ⟨1, by simp⟩ (drR' P hP.max (Ind.mem hP)),
      fun j' _ x hx => box j' x (Multiset.mem_add.2 (Or.inr hx))⟩, LocalPropertyAllPlaces.genAt_of hP hk gU⟩
  · obtain ⟨sS, dS, -, gS, hS⟩ := ok.2.2.2.2.2.1 s
    have hkH : localGaloisComap j k P ≤ D.H := hk.trans hU
    have hrep : IsRep (AutomorphyLiftingStatement.loc k P) (D.X s) :=
      isRep_of hP (LocalPropertyRestriction.isRepL_tr sS.1 hkH (isOpen_localGaloisSubgroup hP k) fun g _ => rfl)
    refine ⟨hrep, LocalPropertyAllPlaces.weightsInBox_of_hasHodgeTateWeights hP hkH hrep sS dS (htF j fun δ => (hS δ).choose)
      (fun γ => by rw [htF_eq]; exact (hS γ).choose_spec.1) fun j' _ x hx => ?_, LocalPropertyAllPlaces.genAt_of hP hkH gS⟩
    unfold htF at hx
    split_ifs at hx with h
    · have e := h.choose_spec
      dsimp only at hx
      rcases (hS h.choose).choose_spec.2 with e2 | e2 <;> rw [e2, e] at hx
      · exact box j' x (Multiset.mem_add.2 (Or.inr hx))
      · exact box j' x (Multiset.mem_add.2 (Or.inl hx))
    · simp at hx

end EichlerShimuraIwahori.HodgeTateEmbeddingFunction
end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.GlobalisationOfLocalData
variable {l : ℕ} [Fact l.Prime] {n₀ m : ℕ}

theorem semistableBox_and_tangentDim (hF : SemistableCompatibility.T.FamSt) (hT : SemistableCompatibility.T.TanAtS) {K : Fld} (fdK : FiniteDimensional ℚ K)
    {R R' : AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)} (repR : IsRep (Gal K) R) (repR' : IsRep (Gal K) R') {μ μ' : LocalLiftingRing.HodgeTateWeightFamily l}
    (drR' : SemistableCompatibility.DrW K μ' R') {lo hi : ℤ} (box : ∀ j, ∀ x ∈ μ j + μ' j, lo ≤ x ∧ x ≤ hi) (hlh : lo ≤ hi)
    {c Ks : ℕ} {W : Type} [Fintype W] (P : W → Ideal Zb) (j : W → Qb →+* Ql l) (hP : ∀ w, Ind (j w) (P w))
    (D : W → LocalOutputData.LocOut l n₀ m Ks) (ok : ∀ w, (D w).Ok c K R' R μ' μ (P w) (j w)) :
    (SemistableCompatibility.semistableBox l (n₀ * m) lo hi).Fam P (fun _ => R') (fun w => (D w).X 0) ∧
    (SemistableCompatibility.semistableBox l (n₀ * m) lo hi).Fam P (fun w => (D w).X (Fin.last Ks)) (fun _ => R) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ w (k : Fld), FiniteDimensional ℚ k → AutomorphyLiftingStatement.loc k (P w) ≤ Gal N →
      ∀ σ ∈ insert R' (Set.range (D w).X), IsRep (AutomorphyLiftingStatement.loc k (P w)) σ ∧ SemistableCompatibility.semistableBox l (n₀ * m) lo hi k (P w) σ ∧
        (SemistableCompatibility.semistableBox l (n₀ * m) lo hi).TanAt k (P w) σ (PerfectRingCohomology.deg l k (P w) * (n₀ * m * (n₀ * m - 1) / 2)) := by
  have := fdK
  have hU : ∀ w, ∃ U, U ≤ (D w).H ∧ IsOpen (U : Set (Γ l)) ∧ SSt U (localPullbackRep (j w) R') ∧
      ∀ V ≤ U, IsOpen (V : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric V (localPullbackRep (j w) R') := fun w => (ok w).2.2.2.2.1
  choose U hUle hUo hUs hUg using hU
  have kex : ∀ w, ∃ k', K ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap (j w) k' (P w) = localGaloisComap (j w) K (P w) ⊓ U w :=
    fun w => exact_fld (hP w) K (U w) (hUo w)
  choose k' hk1 hk2 hk3 using kex
  have : ∀ w, FiniteDimensional ℚ (k' w) := hk2
  let N : Fld := K ⊔ ⨆ w, k' w
  have fdN : FiniteDimensional ℚ N := inferInstance
  have key : ∀ w (k : Fld), AutomorphyLiftingStatement.loc k (P w) ≤ Gal N → AutomorphyLiftingStatement.loc k (P w) ≤ Gal K ∧ localGaloisComap (j w) k (P w) ≤ U w :=
    fun w k h => ⟨h.trans (Gal_anti le_sup_left), fun γ hγ => by
      have h1 : res (j w) γ ∈ Gal (k' w) := Gal_anti (le_sup_right.trans' (le_iSup k' w)) (h hγ)
      have h2 : γ ∈ localGaloisComap (j w) (k' w) (P w) := (mem_localGaloisSubgroup_iff (hP w)).2 h1
      rw [hk3 w] at h2
      exact h2.2⟩
  have at' : ∀ w (k : Fld), FiniteDimensional ℚ k → AutomorphyLiftingStatement.loc k (P w) ≤ Gal N →
      ∀ σ ∈ insert R' (Set.range (D w).X), IsRep (AutomorphyLiftingStatement.loc k (P w)) σ ∧ SemistableCompatibility.IsSemistableWeightsInRange (n₀ * m) lo hi k (P w) σ ∧
        SemistableCompatibility.GenAt k (P w) σ := fun w k fk h => by
    have := fk
    exact HodgeTateEmbeddingFunction.holds_at_field repR' drR' box (hP w) (D w) (ok w) (hUle w) (hUs w) (hUg w) (key w k h).1 (key w k h).2
  have atN := fun w => at' w N fdN loc_le
  refine ⟨hF l (n₀ * m) lo hi W N P _ _ hlh fun w => ⟨(atN w _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)).1,
      (atN w _ (Set.mem_insert _ _)).2.1, ⟨fdN, (hP w).max, Ind.mem (hP w)⟩, (atN w _ (Set.mem_insert _ _)).1,
      ⟨j w, _, hP w, (ok w).2.2.2.1.1⟩⟩,
    hF l (n₀ * m) lo hi W N P _ _ hlh fun w => ⟨repR.mono ((key w N loc_le).1),
      (atN w _ (Set.mem_insert_of_mem _ ⟨_, rfl⟩)).2.1, ⟨fdN, (hP w).max, Ind.mem (hP w)⟩,
      (atN w _ (Set.mem_insert_of_mem _ ⟨_, rfl⟩)).1, ⟨j w, _, hP w, (ok w).2.2.2.1.2⟩⟩,
    N, fdN, fun w k fk h σ hσ => ?_⟩
  have := fk
  obtain ⟨a, b, g⟩ := at' w k fk h σ hσ
  exact ⟨a, b, hT l (n₀ * m) lo hi k (P w) σ hlh ⟨fk, (hP w).max, Ind.mem (hP w)⟩ a b g⟩

end EichlerShimuraIwahori.GlobalisationOfLocalData
end
end
section

open scoped Matrix Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace EichlerShimuraIwahori.GenericClauseScalars
variable {l : ℕ} [Fact l.Prime]

def GenCl {W : Type} (P : W → Ideal Zb) {Ks n : ℕ} (X : W → Fin (Ks + 1) → AutomorphyLiftingStatement.Rep n (Ol l)) : Prop :=
  ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
    P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, P (v t) = γ t • P₀) → ∃ g ∈ Dec P₀ ⊓ Gal N,
      (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
      ∀ t s, ∃ lam : Fin n → Ql l, (gen (X (v t) s) (γ t * g * (γ t)⁻¹)).val.charpoly =
        ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
        (∀ a b (e : ℤ), |e| ≤ 2 * n + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
        ∀ a t' x, (gen (X (v t') s) (γ t' * g * (γ t')⁻¹)).val.charpoly.IsRoot x →
          lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))

def scU {m : ℕ} (x : (Qp l)ˣ) : GL (Fin m) (Qp l) :=
  Units.map (Matrix.scalar (Fin m) : Qp l →+* Matrix (Fin m) (Fin m) (Qp l)).toMonoidHom x

def GenClOf : Prop := ∀ (l n₀ m : ℕ) [Fact l.Prime] (W : Type) [Fintype W] [Nonempty W] (P : W → Ideal Zb)
  (j : W → Qb →+* Ql l) (Ks : ℕ) (X : W → Fin (Ks + 1) → AutomorphyLiftingStatement.Rep (n₀ * m) (Ol l)) (H : W → Subgroup (Γ l))
  (C : W → LRep l m) (χ : W → Fin (Ks + 1) → Fin n₀ → Γ l → (Qp l)ˣ) (κ : Γ l → (Qp l)ˣ) (u : Qp l)
  (E₁ : IntermediateField ℚ_[l] (Qp l)), 0 < n₀ → SemistableCompatibility.T.GenericEigenvalueElement l →
  (∀ w, Ind (j w) (P w) ∧ (P w).IsMaximal ∧ IsOpen (H w : Set (Γ l))) → (∀ w s, SemistableCompatibility.GenData (H w) (C w) (χ w s)) →
  (∀ w s, ∀ h ∈ H w, localPullbackRep (j w) (X w s) h = scU (κ h) * SemistableCompatibility.sumCharTensor (χ w s) (fun _ => C w) h) →
  FiniteDimensional ℚ_[l] E₁ → (∀ w s, ∀ h ∈ H w, ∀ a b, (SemistableCompatibility.sumCharTensor (χ w s) (fun _ => C w) h).val a b ∈ E₁) →
  SemistableCompatibility.IsIntegralCrystallineCharacter ⊤ κ u (fun _ => 0) → (∀ (e : ℤ) (U : Subgroup (Γ l)), IsOpen (U : Set (Γ l)) → ∃ g ∈ U, κ g ≠ epsL g ^ e) →
  (∀ g, κ g ≠ 1 → ∀ x : Qp l, x ≠ 0 → (minpoly ℚ_[l] x).natDegree ≤ (n₀ * m) ^ 2 * Module.finrank ℚ_[l] E₁ →
    ((κ g : (Qp l)ˣ) : Qp l) ^ 2 * x ∉ Set.range (algebraMap ℚ_[l] (Qp l))) →
  GenCl P X

end EichlerShimuraIwahori.GenericClauseScalars
end
end
