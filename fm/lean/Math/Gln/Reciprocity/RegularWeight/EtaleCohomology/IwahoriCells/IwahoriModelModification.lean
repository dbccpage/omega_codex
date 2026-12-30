import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.CornerCell
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace IwahoriModificationExistence
variable {Λ : Type} [CommRing Λ] {l : ℕ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem mu_ex (h1 : StA1 Λ l) (hmo : ModEx Λ l) (hmd : ModelProperties Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K)
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (hd : d ∈ S.Cl) (μP : ModelModification Λ w.XP) (hPF : μP.Fine w.ΔP)
    (TZ : Set μP.B.M) (hTZ : μP.Rep TZ w.pointsReducingIntoZ) :
    ∃ (μ : ModelModification Λ S.X) (p' : Cov μ.B μP.B), p'.π ≫ μP.a = μ.a ≫ w.p.π ∧ IsIso (μ.a ∣_ S.Y d) ∧
      (∃ s, μ.Reps s (S.starShriekPiece d i)) ∧ ∃ s, μ.Reps s (CornerBoundaryAdmissibility.cornerTubePiece S w) := by
  classical
  have hM := hmo O K hl hL ν S.X S.J S.Δ
  have hA := h1 O K hl hL S.X
  obtain ⟨μ₁, -, hF₁, hR₁⟩ := hA.1 ν S.J S.Δ (ModelModification.refl Λ S.X)
    {(S.starShriekPiece d i).F, (S.starShriekPiece d i).N, (S.starShriekPiece d i).T', (CornerBoundaryAdmissibility.cornerTubePiece S w).T} (by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact CornerCuttability.cornerClosed_isCuttable
      · exact CornerCuttability.isCuttable_corner_offSet
      · exact CuttableUnionRepresentatives.isCuttable_up S.Δ i (d i)
      · exact CornerCuttability.srT_isCuttable w)
  have hF1 := hF₁ hM.2.2.2.2.1
  obtain ⟨μ, o, p', hsq, hiso⟩ := hM.2.2.2.2.2.2 w.XP w.p μP μ₁
  have hI : IsIso (μ.a ∣_ S.Y d) :=
    hiso (S.Y d) w.YP (CornerCuttability.cellOpen_le_preimage_parahoricOpen hmd hl hL w hd) (hPF _ _ _ w.lim) (hF1 _ _ _ (S.lim d hd))
  have hRo : ∀ T Sx, μ₁.Rep T Sx → μ.Rep (o.r ⁻¹' T) Sx := fun T Sx h => (hM.2.1 μ μ₁ o).2.2.2.1 T Sx h
  obtain ⟨TF, hTF⟩ := hR₁ (S.starShriekPiece d i).F (by simp)
  obtain ⟨TN, hTN⟩ := hR₁ (S.starShriekPiece d i).N (by simp)
  obtain ⟨TT', hTT'⟩ := hR₁ (S.starShriekPiece d i).T' (by simp)
  obtain ⟨TT, hTT⟩ := hR₁ (CornerBoundaryAdmissibility.cornerTubePiece S w).T (by simp)
  have hsp := (((hmd O K hl hL).2.2.2.1 μ.B μP.B p'.π p'.d p'.w).2 p'.ov).2
  have hZ := PointMapFunctoriality.rep_sq w.p.π w.p.ov μP μ p'.π p'.ov hsq hsp hTZ
  refine ⟨μ, p', hsq, hI, hA.2.1 μ _ ⟨_, hRo _ _ hTF⟩ ⟨_, hRo _ _ hTN⟩ ⟨_, (hA.2.2.2.1 μ).2⟩ ⟨_, hRo _ _ hTT'⟩,
    hA.2.1 μ _ ⟨_, hRo _ _ hTF⟩ ⟨_, hRo _ _ hTN⟩ ⟨_, hRo _ _ hTT⟩ ⟨_, hZ⟩⟩

end IwahoriModificationExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace RestrictedPiecePreimage
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}

theorem req {A : IntegralModel₂ O K} {μ : ModelModification Λ A}
    (h3 : ∀ T T' Sx Sx', μ.Rep T Sx → μ.Rep T' Sx' → (T ⊆ T' ↔ Sx ⊆ Sx') ∧ μ.Rep (T ∪ T') (Sx ∪ Sx') ∧
      μ.Rep (T ∩ T') (Sx ∩ Sx')) {T T' : Set μ.B.M} {Sx : Set A.Pt} (h : μ.Rep T Sx) (h' : μ.Rep T' Sx) : T = T' :=
  subset_antisymm ((h3 _ _ _ _ h h').1.2 subset_rfl) ((h3 _ _ _ _ h' h).1.2 subset_rfl)

theorem sr_pre (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (μP : ModelModification Λ w.XP) (μ : ModelModification Λ S.X) (p' : Cov μ.B μP.B)
    (hsq : p'.π ≫ μP.a = μ.a ≫ w.p.π) (hsp : p'.π ⁻¹' μP.B.sp = μ.B.sp)
    (h3 : ∀ T T' Sx Sx', μ.Rep T Sx → μ.Rep T' Sx' → (T ⊆ T' ↔ Sx ⊆ Sx') ∧ μ.Rep (T ∪ T') (Sx ∪ Sx') ∧
      μ.Rep (T ∩ T') (Sx ∩ Sx'))
    (h3P : ∀ T T' Sx Sx', μP.Rep T Sx → μP.Rep T' Sx' → (T ⊆ T' ↔ Sx ⊆ Sx') ∧ μP.Rep (T ∪ T') (Sx ∪ Sx') ∧
      μP.Rep (T ∩ T') (Sx ∩ Sx'))
    (hspP : μP.Rep μP.B.sp Set.univ)
    (sP : TruncationPiece μP.B.M) (hsP : μP.Reps sP w.pm) (s : TruncationPiece μ.B.M) (hs : μ.Reps s (CornerBoundaryAdmissibility.cornerTubePiece S w)) :
    s.F = p'.π ⁻¹' sP.F ∧ (s.Y : Set μ.B.M) = p'.π ⁻¹' sP.Y ∧ s.t.T' = p'.π ⁻¹' sP.t.T' ∧ (sP.t.T : Set μP.B.M) = μP.B.sp ∧
      s.TruncationPieceLeOver p'.π sP := by
  have rq := fun {T : Set μP.B.M} {Sx : Set w.XP.Pt} (h : μP.Rep T Sx) =>
    PointMapFunctoriality.rep_sq w.p.π w.p.ov μP μ p'.π p'.ov hsq hsp h
  have eF : s.F = p'.π ⁻¹' sP.F := by
    have h := hs.1
    have e : (CornerBoundaryAdmissibility.cornerTubePiece S w).F = {y | y.map w.p.π w.p.ov ∈ w.tF} := CornerBoundaryAdmissibility.cornerClosed_eq w
    rw [e] at h
    exact req h3 h (rq hsP.1)
  have eY : (s.Y : Set μ.B.M) = p'.π ⁻¹' sP.Y := by
    have h := hs.2.1
    have e : (CornerBoundaryAdmissibility.cornerTubePiece S w).N = {y | y.map w.p.π w.p.ov ∈ w.tN} := CornerBoundaryAdmissibility.corner_offSet_eq_preimage w
    rw [e] at h
    have := req h3 h (rq hsP.2.1)
    rw [Set.preimage_compl] at this
    exact compl_injective this
  have eT' : s.t.T' = p'.π ⁻¹' sP.t.T' := req h3 hs.2.2.2 (rq hsP.2.2.2)
  have eT : (sP.t.T : Set μP.B.M) = μP.B.sp := req h3P hsP.2.2.1 hspP
  refine ⟨eF, eY, eT', eT, fun y => ⟨fun h => ?_, fun hY _ => ⟨?_, fun hT => ?_, fun hT => ?_⟩⟩⟩
  · rw [eF] at h; exact h
  · have : y ∈ (s.Y : Set μ.B.M) := hY
    rw [eY] at this; exact this
  · rw [eT]
    have : y ∈ p'.π ⁻¹' μP.B.sp := by rw [hsp]; exact hs.2.2.1.2.1 hT
    exact this
  · rw [eT'] at hT; exact hT

end RestrictedPiecePreimage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace IwahoriCoverData
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

theorem exists_weightedCorrespondence_of_cover {l : ℕ} (hgc : GcEx Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K}
    (p : Cov A' A) : ∃ γ : WeightedCorrespondence A A', (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) ∧
      ∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1 := by
  obtain ⟨c, hcR, hch, -⟩ := (hgc O K hl hL).2.1 A' A p
  obtain ⟨G, hGR, hGh, -⟩ := (hgc O K hl hL).1 A A' c (ModelModification.refl Λ A) (ModelModification.refl Λ A')
  have i1 : ∀ y : (ModelModification.refl Λ A).B.Pt, y.map (ModelModification.refl Λ A).a (ModelModification.refl Λ A).ov = y := fun y => PointMapFunctoriality.pt_map_id y
  have i2 : ∀ y : (ModelModification.refl Λ A').B.Pt, y.map (ModelModification.refl Λ A').a (ModelModification.refl Λ A').ov = y := fun y => PointMapFunctoriality.pt_map_id y
  have hid : ∀ v : (ModelModification.refl Λ A).B.Pt →₀ ℤ,
      Finsupp.mapDomain (fun y : (ModelModification.refl Λ A).B.Pt => y.map (ModelModification.refl Λ A).a (ModelModification.refl Λ A).ov) v = v := by
    intro v
    rw [show (fun y : (ModelModification.refl Λ A).B.Pt => y.map (ModelModification.refl Λ A).a (ModelModification.refl Λ A).ov) = id from funext i1]
    exact Finsupp.mapDomain_id
  refine ⟨G, fun y y' => (hGR y y').trans ((hcR _ _).trans ?_), fun y' => ?_⟩
  · constructor
    · intro h; apply Subtype.ext; have := congrArg Subtype.val h; simpa [Pt.map, ModelModification.refl] using this
    · intro h; apply Subtype.ext; have := congrArg Subtype.val h; simpa [Pt.map, ModelModification.refl] using this
  · have e2 : y'.map (ModelModification.refl Λ A').a (ModelModification.refl Λ A').ov = y' := Subtype.ext (Category.comp_id _)
    exact (hid _).symm.trans ((hGh y').trans ((congrArg (fun v => c.hk (Finsupp.single v 1)) e2).trans (hch y')))

structure SwapTransportData (Λ : Type) [CommRing Λ] {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J}
    (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (b : ℤ) where
  μ : ModelModification Λ S.X
  sc : TruncationPiece μ.B.M
  sr : TruncationPiece μ.B.M
  ρ : MvPolynomial S.Gn ℤ →+* Module.End Λ (HS Λ μ.B sc b)
  μP : ModelModification Λ w.XP
  sP : TruncationPiece μP.B.M
  ρ' : MvPolynomial (Option {g // g ≠ S.st i}) ℤ →+* Module.End Λ (HS Λ μP.B sP b)
  p' : Cov μ.B μP.B
  sq : p'.π ≫ μP.a = μ.a ≫ w.p.π
  γ : WeightedCorrespondence μP.B μ.B
  rel : ∀ y y', γ.Rel y y' ↔ y'.map p'.π p'.ov = y
  hk : ∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p'.π p'.ov) 1
  repsC : μ.Reps sc (S.starShriekPiece d i)
  repsR : μ.Reps sr (CornerBoundaryAdmissibility.cornerTubePiece S w)
  act : IsAct S.U μ sc b ρ
  repsP : μP.Reps sP w.pm
  actP : IsAct w.UP μP sP b ρ'
  fineP : μP.Fine w.ΔP
  isoX : IsIso (μ.a ∣_ S.Y d)
  hsp : p'.π ⁻¹' μP.B.sp = μ.B.sp

theorem nonempty_iwahoriCoverData {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} (w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i) (hd : d ∈ S.Cl)
    (b : ℤ) : Nonempty (SwapTransportData Λ w b) := by
  obtain ⟨μP, hPF, ⟨TF, hTF⟩, ⟨TN, hTN⟩, ⟨TZ, hTZ⟩, ⟨TU, hTU⟩, -⟩ := ParahoricModificationExistence.mP_ex h1 h.mo hl hL w
  have hAP := h1 O K hl hL w.XP
  obtain ⟨sP, hsP⟩ := hAP.2.1 μP w.pm ⟨_, hTF⟩ ⟨_, hTN⟩ ⟨_, hTU⟩ ⟨_, hTZ⟩
  have famP : Fam Λ w.UP := ⟨(h.md O K hl hL).2.1 w.XP w.qp, w.comm⟩
  obtain ⟨ρ', hρ', -⟩ := (hAP.2.2.2.2.2.2.2.2.2 _ w.UP famP).1 μP sP w.pm b hsP (CornerStability.pm_stable₂ w)
  obtain ⟨μ, p', hsq, hI, ⟨sc, hsc⟩, ⟨sr, hsr⟩⟩ := IwahoriModificationExistence.mu_ex h1 h.mo h.md hl hL w hd μP hPF TZ hTZ
  have hA := h1 O K hl hL S.X
  have fam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 S.X S.qp, S.comm⟩
  obtain ⟨ρ, hρ, -⟩ := (hA.2.2.2.2.2.2.2.2.2 _ S.U fam).1 μ sc (S.starShriekPiece d i) b hsc (CornerStability.corner_stable S d i)
  obtain ⟨γ, hγr, hγh⟩ := exists_weightedCorrespondence_of_cover h.gc hl hL p'
  have hsp := (((h.md O K hl hL).2.2.2.1 μ.B μP.B p'.π p'.d p'.w).2 p'.ov).2
  exact ⟨⟨μ, sc, sr, ρ, μP, sP, ρ', p', hsq, γ, hγr, hγh, hsc, hsr, hρ, hsP, hρ', hPF, hI, hsp⟩⟩

end IwahoriCoverData
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace PieceMapBijectivity
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem pbP (c : IwahoriCoverData.SwapTransportData Λ w b) : c.μP.B.HasProperBaseChange Λ :=
  ((h.md O K hl hL).2.2.1 w.XP c.μP).1 ((h.md O K hl hL).2.1 w.XP w.qp)

theorem pbX (c : IwahoriCoverData.SwapTransportData Λ w b) : c.μ.B.HasProperBaseChange Λ :=
  ((h.md O K hl hL).2.2.1 S.X c.μ).1 ((h.md O K hl hL).2.1 S.X S.qp)

theorem adm_γ (c : IwahoriCoverData.SwapTransportData Λ w b) : c.γ.Adm c.sP c.sr := by
  refine (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μ c.γ c.sP c.sr w.pm _ c.repsP c.repsR _ ?_ (CornerBoundaryAdmissibility.cover_admissible_cornerTubePiece w)
  intro y' y hR
  rw [(c.rel y' y).mp hR |>.symm, PointMapFunctoriality.pt_map_map, PointMapFunctoriality.pt_map_map]
  · exact PointMapFunctoriality.pt_map_congr _ c.sq _ _
  all_goals first | rw [Category.assoc, w.p.ov, c.μ.ov] | rw [Category.assoc, c.μP.ov, c.p'.ov]

theorem le_rc (c : IwahoriCoverData.SwapTransportData Λ w b) : c.sr.TruncationPieceLeOver (𝟙 _) c.sc := by
  obtain ⟨o, ho, -⟩ := ((h.mo O K hl hL) ν S.X S.J S.Δ).2.2.2.1 c.μ |>.1
  have := (h1 O K hl hL S.X).2.2.2.2.2.2.1 c.μ c.μ o c.sc c.sr _ _ c.repsC c.repsR (CornerBoundaryAdmissibility.corner_to_cornerTubePiece w)
  rw [ho] at this; exact this

theorem dgo_bij (h2 : AnnihilationTransfer Λ l) (c : IwahoriCoverData.SwapTransportData Λ w b) : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b) := by
  have fam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 S.X S.qp, S.comm⟩
  exact ((h2 O K hl hL S.X S.Gn S.U fam 0 0 0 b).2.1 (S.starShriekPiece d i) (CornerBoundaryAdmissibility.cornerTubePiece S w) (CornerBoundaryAdmissibility.corner_to_cornerTubePiece w)
    (Or.inl ⟨rfl, rfl, CornerBoundaryAdmissibility.sr_L w⟩)).1 c.μ c.sc c.sr c.repsC c.repsR

end PieceMapBijectivity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace SwapIsomorphism
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem dgo_comm (c : IwahoriCoverData.SwapTransportData Λ w b) (g : {g // g ≠ S.st i}) (G : WeightedCorrespondence c.μ.B c.μ.B) (hG : IsLift (S.U g.1) c.μ c.μ G)
    (x : HS Λ c.μ.B c.sc b) : dgo Λ c.μ.B c.sc c.sr b (G.op Λ c.sc c.sc b x) = G.op Λ c.sr c.sr b (dgo Λ c.μ.B c.sc c.sr b x) := by
  have pb := PieceMapBijectivity.pbX h h1 hl hL c
  have ac : G.Adm c.sc c.sc := (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ G c.sc c.sc _ _ c.repsC c.repsC _
    (fun y' y hR => (hG.1 y' y).mp hR) (CornerStability.corner_stable S d i g.1)
  have ar : G.Adm c.sr c.sr := (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ G c.sr c.sr _ _ c.repsR c.repsR _
    (fun y' y hR => (hG.1 y' y).mp hR) (CornerBoundaryAdmissibility.cornerTubePiece_adm w g)
  have lrc := PieceMapBijectivity.le_rc h h1 hl hL c
  have I1 := ((h.og O K hl hL).2.1 c.μ.B c.μ.B G pb c.sc c.sc c.sc c.sr (DegreeLocusLimit.le_self _) ac lrc).2 b
  have I2 := ((h.og O K hl hL).2.1 c.μ.B c.μ.B G pb c.sc c.sr c.sr c.sr lrc ar (DegreeLocusLimit.le_self _)).2 b
  rw [DegreeLocusLimit.dgo_id h hl hL] at I1 I2
  have := congrArg (fun f => f x) (I1.symm.trans I2)
  simpa using this

def Phi (c : IwahoriCoverData.SwapTransportData Λ w b) (hγ : Function.Bijective (c.γ.op Λ c.sP c.sr b))
    (hd : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b)) : HS Λ c.μP.B c.sP b ≃ₗ[Λ] HS Λ c.μ.B c.sc b :=
  (LinearEquiv.ofBijective _ hγ).trans (LinearEquiv.ofBijective _ hd).symm

theorem hU (c : IwahoriCoverData.SwapTransportData Λ w b) (hγ : Function.Bijective (c.γ.op Λ c.sP c.sr b))
    (hd : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b)) (g : {g // g ≠ S.st i}) (z : HS Λ c.μP.B c.sP b) :
    Phi c hγ hd (c.ρ' (X (some g)) z) = c.ρ (X g.1) (Phi c hγ hd z) := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 S.X S.X (S.U g.1) c.μ c.μ
  obtain ⟨GP, hP1, hP2, hP3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP (some g)) c.μP c.μP
  have hGl : IsLift (S.U g.1) c.μ c.μ G := ⟨hG1, hG2, hG3⟩
  have hPl : IsLift (w.UP (some g)) c.μP c.μP GP := ⟨hP1, hP2, hP3⟩
  rw [c.actP (some g) GP hPl, c.act g.1 G hGl]
  have hinj : Function.Injective fun y : c.μP.B.Pt => y.map c.μP.a c.μP.ov :=
    ((h.md O K hl hL).2.2.1 w.XP c.μP).2.1.1
  have a3 : GP.Adm c.sP c.sP := (h1 O K hl hL w.XP).2.2.2.2.2.2.2.2.1 w.XP c.μP c.μP GP c.sP c.sP _ _ c.repsP c.repsP _
    (fun y' y hR => (hP1 y' y).mp hR) (CornerStability.pm_stable₂ w (some g))
  have ar : G.Adm c.sr c.sr := (h1 O K hl hL S.X).2.2.2.2.2.2.2.2.1 S.X c.μ c.μ G c.sr c.sr _ _ c.repsR c.repsR _
    (fun y' y hR => (hG1 y' y).mp hR) (CornerBoundaryAdmissibility.cornerTubePiece_adm w g)
  have oc := HeckeOperatorCommutation.op_comm h.operatorComposition h.ol h.oz hl hL c.γ G GP
    (HeckeOperatorCommutation.hecke_comp_comm w.p c.μ c.μP c.p' c.sq c.γ c.hk _ _ G GP hGl hPl (w.p_comm g) hinj)
    (PieceMapBijectivity.pbP h h1 hl hL c) (PieceMapBijectivity.pbX h h1 hl hL c) c.sP c.sr (PieceMapBijectivity.adm_γ h h1 hl hL c) ar a3
    c.repsR.2.2.1.2.1 b z
  let E := LinearEquiv.ofBijective _ hd
  apply E.injective
  change E (E.symm (c.γ.op Λ c.sP c.sr b (GP.op Λ c.sP c.sP b z))) =
    dgo Λ c.μ.B c.sc c.sr b (G.op Λ c.sc c.sc b (E.symm (c.γ.op Λ c.sP c.sr b z)))
  rw [E.apply_symm_apply, oc, dgo_comm h h1 hl hL c g G hGl]
  have e3 : dgo Λ c.μ.B c.sc c.sr b (E.symm (c.γ.op Λ c.sP c.sr b z)) = c.γ.op Λ c.sP c.sr b z :=
    E.apply_symm_apply _
  rw [e3]

end SwapIsomorphism
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace SwapFirstStep
variable {Λ : Type} [CommRing Λ]

theorem a7_step1 (h7 : SwapAlgebra Λ) {Gn : Type} [Fintype Gn] [DecidableEq Gn] (i : Gn) (g₁ g₂ : {g // g ≠ i}) (q e : ℕ)
    (a c : ℤ) (Q : MvPolynomial Gn ℤ) (QP : MvPolynomial (Option {g // g ≠ i}) ℤ)
    (halg : ∀ (R : Type 1) [CommRing R] (u : Gn → Rˣ) (t : R), IsUnit (q : R) →
      (u i : R) * t = (a : R) * (u i : R) ^ 2 + (q : R) ^ e * ((u g₁.1 : R) * u g₂.1) →
      Associated (MvPolynomial.aeval (fun g : Option {g // g ≠ i} => g.elim t fun g => (u g.1 : R)) QP)
        (MvPolynomial.aeval (fun g => (u g : R)) Q) ∧
      t ^ 2 - (c : R) * ((u g₁.1 : R) * u g₂.1) ∣ MvPolynomial.aeval (fun g => (u g : R)) Q)
    (hq : IsUnit (q : Λ)) {M M' : Type 1} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M']
    (ρ : MvPolynomial Gn ℤ →+* Module.End Λ M) (ρ' : MvPolynomial (Option {g // g ≠ i}) ℤ →+* Module.End Λ M')
    (Φ : M' ≃ₗ[Λ] M)
    (hU : ∀ g z, Φ (ρ' (X (some g)) z) = ρ (X g.1) (Φ z))
    (hc : ∀ z, Φ.symm (ρ (X i) (Φ (ρ' (X none) z))) = ρ' (X none) (Φ.symm (ρ (X i) (Φ z))))
    (hr : ∀ z, Φ.symm (ρ (X i) (Φ (ρ' (X none) z))) =
      a • Φ.symm (ρ (X i) (ρ (X i) (Φ z))) + ((q : ℤ) ^ e) • ρ' (X (some g₁)) (ρ' (X (some g₂)) z))
    (N : ℕ) (hK : KillsAfterInverting ρ (∏ g, X g) (Q ^ N)) : KillsAfterInverting ρ' (∏ g, X (some g)) (QP ^ N) := by
  have h1 : ∀ g, ConjugatedOperatorAction.conjAct Φ ρ' (X (some g)) = ρ (X g.1) := by
    intro g; ext z; rw [ConjugatedOperatorAction.conjAct_apply, hU, LinearEquiv.apply_symm_apply]
  have h2 : ρ (X i) * ConjugatedOperatorAction.conjAct Φ ρ' (X none) = ConjugatedOperatorAction.conjAct Φ ρ' (X none) * ρ (X i) := by
    ext z
    have := congrArg Φ (hc (Φ.symm z))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    simpa [Module.End.mul_apply, ConjugatedOperatorAction.conjAct_apply] using this
  have h3 : ρ (X i) * ConjugatedOperatorAction.conjAct Φ ρ' (X none) =
      ρ (C a * X i ^ 2 + (q : MvPolynomial Gn ℤ) ^ e * (X g₁.1 * X g₂.1)) := by
    ext z
    have := congrArg Φ (hr (Φ.symm z))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_add, map_zsmul,
      map_zsmul, LinearEquiv.apply_symm_apply, hU, hU, LinearEquiv.apply_symm_apply] at this
    rw [Module.End.mul_apply, ConjugatedOperatorAction.conjAct_apply, this]
    simp [map_add, map_mul, map_pow, Module.End.mul_apply, pow_two, eq_intCast MvPolynomial.C, Module.End.intCast_apply]
    simp only [← Nat.cast_pow, Module.End.natCast_apply, natCast_zsmul]
  have k := (h7 Gn i g₁ g₂ q e a c Q QP halg hq M ρ (ConjugatedOperatorAction.conjAct Φ ρ') h1 h2 h3 N).1 hK
  intro z
  obtain ⟨m, hm⟩ := k (Φ z)
  refine ⟨m, Φ.injective ?_⟩
  rw [ConjugatedOperatorAction.conjAct_apply, LinearEquiv.symm_apply_apply] at hm
  rw [hm, map_zero]

end SwapFirstStep
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CornerGeometricInput : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ q _ _ S d i w => ∀ b : ℤ,
  ∃ (μ : ModelModification Λ S.X) (s : TruncationPiece μ.B.M) (ρ : MvPolynomial S.Gn ℤ →+* Module.End Λ (HS Λ μ.B s b))
    (μP : ModelModification Λ w.XP) (sP : TruncationPiece μP.B.M) (ρ' : MvPolynomial (Option {g // g ≠ S.st i}) ℤ →+* Module.End Λ (HS Λ μP.B sP b))
    (Φ : HS Λ μP.B sP b ≃ₗ[Λ] HS Λ μ.B s b),
    μ.Reps s (S.starShriekPiece d i) ∧ IsAct S.U μ s b ρ ∧ μP.Reps sP w.pm ∧ IsAct w.UP μP sP b ρ' ∧
    (∀ g z, Φ (ρ' (X (some g)) z) = ρ (X g.1) (Φ z)) ∧
    (∀ z, Φ.symm (ρ (X (S.st i)) (Φ (ρ' (X none) z))) = ρ' (X none) (Φ.symm (ρ (X (S.st i)) (Φ z)))) ∧
    ∀ z, Φ.symm (ρ (X (S.st i)) (Φ (ρ' (X none) z))) =
      w.a false • Φ.symm (ρ (X (S.st i)) (ρ (X (S.st i)) (Φ z))) + ((q : ℤ) ^ w.b false) • ρ' (X (some w.g₁)) (ρ' (X (some w.g₂)) z)

theorem stB1_of_geo {k : ℕ} [Coef Λ l k] (h1 : StA1 Λ l) (h7 : SwapAlgebra Λ) (hmd : ModelProperties Λ l) (hg : CornerGeometricInput Λ l) : SwapAnnihilationFromCorner Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w N b hK
  obtain ⟨μ, s, ρ, μP, sP, ρ', Φ, hs1, hρ, hsP, hρ', hU, hc, hr⟩ := hg O K hl hL ν n q B r S hs hq d i hd hd' w b
  have hfam : Fam Λ w.UP := ⟨(hmd O K hl hL).2.1 w.XP w.qp, w.comm⟩
  refine ((h1 O K hl hL w.XP).2.2.2.2.2.2.2.2.2 _ w.UP hfam).2.2.1 μP sP _ b ρ' _ _ hsP (CornerStability.pm_stable₂ w) hρ' ?_
  classical
  rw [CellStability₂.uP_eq]
  have hK' := hK μ s ρ hs1 hρ
  exact SwapFirstStep.a7_step1 h7 (S.st i) w.g₁ w.g₂ q (w.b false) (w.a false) w.c S.Q w.QP (w.alg false)
    (ConjugatedOperatorAction.unit_q hq) ρ ρ' Φ hU hc hr N hK'
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def IsPullbackBijectiveOnPieces : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => ∀ (b : ℤ) (c : IwahoriCoverData.SwapTransportData Λ w b),
  Function.Bijective (c.γ.op Λ c.sP c.sr b)

def SwapRelation : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ q _ _ S _ i w => ∀ (b : ℤ) (c : IwahoriCoverData.SwapTransportData Λ w b)
  (hγ : Function.Bijective (c.γ.op Λ c.sP c.sr b)) (hd : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b)),
  (∀ z, (SwapIsomorphism.Phi c hγ hd).symm (c.ρ (X (S.st i)) (SwapIsomorphism.Phi c hγ hd (c.ρ' (X none) z))) =
    c.ρ' (X none) ((SwapIsomorphism.Phi c hγ hd).symm (c.ρ (X (S.st i)) (SwapIsomorphism.Phi c hγ hd z)))) ∧
  ∀ z, (SwapIsomorphism.Phi c hγ hd).symm (c.ρ (X (S.st i)) (SwapIsomorphism.Phi c hγ hd (c.ρ' (X none) z))) =
    w.a false • (SwapIsomorphism.Phi c hγ hd).symm (c.ρ (X (S.st i)) (c.ρ (X (S.st i)) (SwapIsomorphism.Phi c hγ hd z))) +
      ((q : ℤ) ^ w.b false) • c.ρ' (X (some w.g₁)) (c.ρ' (X (some w.g₂)) z)

theorem cornerGeometricInput_of_swapRelation (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (ra : IsPullbackBijectiveOnPieces Λ l) (rb : SwapRelation Λ l) : CornerGeometricInput Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w b
  obtain ⟨c⟩ := IwahoriCoverData.nonempty_iwahoriCoverData h h1 hl hL w hd b
  have hγ := ra O K hl hL ν n q B r S hs hq d i hd hd' w b c
  have hdg := PieceMapBijectivity.dgo_bij h h1 hl hL h2 c
  obtain ⟨hc, hr⟩ := rb O K hl hL ν n q B r S hs hq d i hd hd' w b c hγ hdg
  exact ⟨c.μ, c.sc, c.ρ, c.μP, c.sP, c.ρ', SwapIsomorphism.Phi c hγ hdg, c.repsC, c.act, c.repsP, c.actP,
    SwapIsomorphism.hU h h1 hl hL c hγ hdg, hc, hr⟩

theorem swapAnnihilationFromCorner_of_swapRelation {k : ℕ} [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (h7 : SwapAlgebra Λ)
    (ra : IsPullbackBijectiveOnPieces Λ l) (rb : SwapRelation Λ l) : SwapAnnihilationFromCorner Λ l :=
  stB1_of_geo Λ l h1 h7 h.md (cornerGeometricInput_of_swapRelation Λ l h h1 h2 ra rb)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace RestrictedPieceLimit
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

theorem reps_L {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (hs : μ.Reps s a) (y : μ.B.Pt) :
    y.red.pt ∈ s.L ↔ y.map μ.a μ.ov ∈ a.L := by
  have e1 := hs.2.1.2.2 y
  have e2 := hs.2.2.1.2.2 y
  have e3 := hs.2.2.2.2.2 y
  simp only [TruncationPiece.L, AbstractPiece.L, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff] at e1 ⊢
  rw [← e1, ← e2, ← e3]
  simp

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem iwahoriCover_isLimitPiece_parahoric (c : IwahoriCoverData.SwapTransportData Λ w b) : IsSmoothLocusPiece c.μP.B c.sP ∧ (c.sP.Y : Set c.μP.B.M) ⊆ c.μP.a ⁻¹ᵁ w.YP := by
  have := c.fineP _ _ _ w.lim
  exact SmoothLimitRepresentative.isLimitPiece_of_offSet_superset c.μP w.lim ((h1 O K hl hL w.XP).2.2.1 c.μP) c.sP w.pm c.repsP fun y hy => by
    simp only [Set.mem_ofPred_eq, not_forall] at hy
    exact hy

theorem sr_pts (c : IwahoriCoverData.SwapTransportData Λ w b) (y : c.μ.B.Pt) (hy : y.red.pt ∈ c.sr.L) :
    ∀ j, S.Δ.deg j (y.map c.μ.a c.μ.ov) = d j := by
  have h2 := (reps_L c.μ c.sr _ c.repsR y).mp hy
  rw [CornerBoundaryAdmissibility.sr_L w] at h2
  obtain ⟨hN, -, hi⟩ := h2
  have hj := (CornerBoundaryAdmissibility.not_N _).mp hN
  intro j
  by_cases e : j = i
  · subst e; exact le_antisymm (not_lt.mp hi) (CornerStability.deg_ge w _ hj)
  · exact hj j e

theorem iwahoriCover_isLimitPiece_cornerTube (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) : IsSmoothLocusPiece c.μ.B c.sr ∧ c.sr.L ⊆ c.μ.a ⁻¹ᵁ S.Y d := by
  have hI := c.isoX
  have hdens := ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.2.2.2
  have hsub : c.sr.L ⊆ c.μ.a ⁻¹ᵁ S.Y d := by
    refine CuttableUnionRepresentatives.sub_of_pts hdens ?_ ?_ ((S.Y d).2.preimage c.μ.a.continuous) fun y hy => ?_
    · exact c.sr.Y.2.isLocallyClosed.inter
        (c.sr.t.cT.isLocallyClosed.inter c.sr.t.cT'.isOpen_compl.isLocallyClosed)
    · exact fun x hx => c.repsR.2.2.1.2.1 hx.2.1
    · show c.μ.a y.red.pt ∈ S.Y d
      rw [← PointMapFunctoriality.red_map_pt y c.μ.a c.μ.ov]
      exact ((S.lim d hd).mem _).mpr (sr_pts h h1 hl hL c y hy)
  exact ⟨⟨c.repsR.1.2.1, fun x hx => by_contra fun h' => hx (c.repsR.2.1.2.1 h'), c.repsR.2.2.1.2.1,
    c.μ.a ⁻¹ᵁ S.Y d, SmoothLimitRepresentative.smooth_pre c.μ (S.lim d hd), hsub⟩, hsub⟩

end RestrictedPieceLimit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace SpecialPointUniqueness
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

theorem degree_add_ite_false : (fun j => d j + if (false = true ∧ j = i) then 1 else 0) = d := by
  funext j; simp

theorem iwahoriCover_closedPoint_map_comm (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) :
    (x.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov = (x.map c.μ.a c.μ.ov).map w.p.π w.p.ov := by
  rw [PointMapFunctoriality.closedPoint_map_map, PointMapFunctoriality.closedPoint_map_map]
  · exact PointMapFunctoriality.closedPoint_map_congr _ c.sq _ _
  all_goals first | rw [Category.assoc, w.p.ov, c.μ.ov] | rw [Category.assoc, c.μP.ov, c.p'.ov]

include h h1 hl hL

theorem uniq (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) (x₁ x₂ : c.μ.B.SpecialFibrePoints₂) (h₁ : c.μ.a x₁.pt ∈ S.Y d)
    (h₂ : c.μ.a x₂.pt ∈ S.Y d) (e : x₁.map c.p'.π c.p'.ov = x₂.map c.p'.π c.p'.ov)
    (hP : c.μP.a (x₁.map c.p'.π c.p'.ov).pt ∈ w.YP) (hZ : c.μP.a (x₁.map c.p'.π c.p'.ov).pt ∉ w.Z) :
    x₁ = x₂ := by
  have hI := c.isoX
  have hinj := ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1
  have hx : (x₁.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov = (x₂.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov := by rw [e]
  obtain ⟨x₀, -, hu⟩ := w.bij false ((x₁.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov)
    (by rw [PointMapFunctoriality.closedPoint_map_pt]; exact hP) (by rw [PointMapFunctoriality.closedPoint_map_pt]; exact hZ)
  rw [degree_add_ite_false] at hu
  have a1 := hu (x₁.map c.μ.a c.μ.ov) ⟨by rw [PointMapFunctoriality.closedPoint_map_pt]; exact h₁, (iwahoriCover_closedPoint_map_comm c x₁).symm⟩
  have a2 := hu (x₂.map c.μ.a c.μ.ov) ⟨by rw [PointMapFunctoriality.closedPoint_map_pt]; exact h₂, by rw [hx]; exact (iwahoriCover_closedPoint_map_comm c x₂).symm⟩
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μ.a c.μ.ov (S.Y d) hinj (by rw [PointMapFunctoriality.closedPoint_map_pt]; exact h₁) (a1.trans a2.symm)

end SpecialPointUniqueness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace PointSquareBijection
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

theorem pt_sq (c : IwahoriCoverData.SwapTransportData Λ w b) (y : c.μ.B.Pt) :
    (y.map c.p'.π c.p'.ov).map c.μP.a c.μP.ov = (y.map c.μ.a c.μ.ov).map w.p.π w.p.ov := by
  rw [PointMapFunctoriality.pt_map_map, PointMapFunctoriality.pt_map_map]
  · exact PointMapFunctoriality.pt_map_congr _ c.sq _ _
  all_goals first | rw [Category.assoc, w.p.ov, c.μ.ov] | rw [Category.assoc, c.μP.ov, c.p'.ov]

include h h1 hl hL

theorem fwd (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) (x' : c.μ.B.SpecialFibrePoints₂) (hx : x'.pt ∈ c.sr.L) :
    (x'.map c.p'.π c.p'.ov).pt ∈ c.sP.L ∧ c.μ.a x'.pt ∈ S.Y d := by
  obtain ⟨y, hy, -⟩ := hL c.μ.B x' ⊤ (by simp)
  have hyL : y.red.pt ∈ c.sr.L := hy ▸ hx
  have hdeg := RestrictedPieceLimit.sr_pts h h1 hl hL c y hyL
  have hj : ∀ j, j ≠ i → S.Δ.deg j (y.map c.μ.a c.μ.ov) = d j := fun j _ => hdeg j
  refine ⟨?_, ?_⟩
  · rw [← hy, ← PointMapFunctoriality.red_map]
    refine (RestrictedPieceLimit.reps_L c.μP c.sP w.pm c.repsP _).mpr ?_
    rw [pt_sq c]
    refine ⟨fun ⟨j, hne⟩ => hne ((w.deg_p j _).trans (hdeg j.1)), trivial, fun hZ => ?_⟩
    have := (CornerStability.mem_Z w _ hj).mp hZ
    rw [hdeg i] at this
    exact lt_irrefl _ this.1
  · rw [← hy, ← PointMapFunctoriality.red_map_pt y c.μ.a c.μ.ov]
    exact ((S.lim d hd).mem _).mpr hdeg

theorem bwd (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μP.B.SpecialFibrePoints₂) (hx : x.pt ∈ c.sP.L) :
    ∃ x' : c.μ.B.SpecialFibrePoints₂, x'.pt ∈ c.sr.L ∧ x'.map c.p'.π c.p'.ov = x := by
  have hIP := c.fineP _ _ _ w.lim
  have hinjP := ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1
  obtain ⟨y, hy, -⟩ := hL c.μP.B x ⊤ (by simp)
  have hyL := (RestrictedPieceLimit.reps_L c.μP c.sP w.pm c.repsP y).mp (hy ▸ hx)
  obtain ⟨hN, -, hZ⟩ := hyL
  have hall : ∀ j, w.ΔP.deg j (y.map c.μP.a c.μP.ov) = d j.1 := fun j => by_contra fun h' => hN ⟨j, h'⟩
  have hP : (x.map c.μP.a c.μP.ov).pt ∈ w.YP := by
    rw [← hy, ← PointMapFunctoriality.red_map]; exact (w.lim.mem _).mpr hall
  have hPZ : (x.map c.μP.a c.μP.ov).pt ∉ w.Z := by
    rw [← hy, ← PointMapFunctoriality.red_map]; exact hZ
  obtain ⟨x₀, ⟨hx₀, hx₀p⟩, -⟩ := w.bij false (x.map c.μP.a c.μP.ov) hP hPZ
  rw [SpecialPointUniqueness.degree_add_ite_false] at hx₀
  obtain ⟨x', hx'⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μ ((h.md O K hl hL).2.2.1 S.X c.μ).2.1 x₀
  have e : x'.map c.p'.π c.p'.ov = x := by
    refine PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μP.a c.μP.ov w.YP hinjP ?_ ?_
    · rw [SpecialPointUniqueness.iwahoriCover_closedPoint_map_comm c, hx', hx₀p]; exact hP
    · rw [SpecialPointUniqueness.iwahoriCover_closedPoint_map_comm c, hx', hx₀p]
  refine ⟨x', ?_, e⟩
  obtain ⟨y', hy', -⟩ := hL c.μ.B x' ⊤ (by simp)
  have hdeg : ∀ j, S.Δ.deg j (y'.map c.μ.a c.μ.ov) = d j := by
    refine ((S.lim d hd).mem _).mp ?_
    rw [PointMapFunctoriality.red_map, hy', hx']; exact hx₀
  rw [← hy']
  refine (RestrictedPieceLimit.reps_L c.μ c.sr _ c.repsR y').mpr ?_
  rw [CornerBoundaryAdmissibility.sr_L w]
  refine ⟨(CornerBoundaryAdmissibility.not_N _).mpr fun j _ => hdeg j, trivial, fun hlt => ?_⟩
  have : (d i : ℝ) < S.Δ.deg i (y'.map c.μ.a c.μ.ov) := hlt
  rw [hdeg i] at this
  exact lt_irrefl _ this

end PointSquareBijection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace CoverPullbackBijective
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem mem_parahoricOpen_and_notMem_divisor (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μP.B.SpecialFibrePoints₂) (hx : x.pt ∈ c.sP.L) :
    c.μP.a x.pt ∈ w.YP ∧ c.μP.a x.pt ∉ w.Z := by
  obtain ⟨y, hy, -⟩ := hL c.μP.B x ⊤ (by simp)
  have hyL := (RestrictedPieceLimit.reps_L c.μP c.sP w.pm c.repsP y).mp (hy ▸ hx)
  obtain ⟨hN, -, hZ⟩ := hyL
  have hall : ∀ j, w.ΔP.deg j (y.map c.μP.a c.μP.ov) = d j.1 := fun j => by_contra fun h' => hN ⟨j, h'⟩
  rw [← hy, ← PointMapFunctoriality.red_map_pt y c.μP.a c.μP.ov]
  exact ⟨(w.lim.mem _).mpr hall, hZ⟩

theorem sub0 {A : IntegralModel₂ O K} (hpb : A.HasProperBaseChange Λ) (s : TruncationPiece A.M) (hs : IsSmoothLocusPiece A s) (h0 : ∀ x : A.SpecialFibrePoints₂, x.pt ∉ s.L) :
    Subsingleton (HS Λ A s b) := by
  obtain ⟨Rl, r1, -, -, r4, -⟩ := h.rl O K hl hL
  obtain ⟨δ, -, -, hδop⟩ := (h.og O K hl hL).1 A
  have hadm : δ.Adm s s := ((hδop s s).1).mpr (DegreeLocusLimit.le_self s)
  have hR := r1 A A δ s s (fun _ => 0) hpb hs hs hadm
    (fun x _ => Set.Finite.subset Set.finite_empty fun x' hx' => h0 x' hx'.1)
    (fun y hy => absurd hy (h0 _))
  have hz := r4 _ _ _ _ _ _ hR (fun x hx => absurd hx (h0 x)) b
  rw [(hδop s s).2 (DegreeLocusLimit.le_self s) b, DegreeLocusLimit.dgo_id h hl hL] at hz
  constructor
  intro x y
  have hx := congrArg (fun f => f x) hz
  have hy := congrArg (fun f => f y) hz
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at hx hy
  rw [hx, hy]

theorem cover_pullback_bijective_of_mem_cells (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) : Function.Bijective (c.γ.op Λ c.sP c.sr b) := by
  have pP := PieceMapBijectivity.pbP h h1 hl hL c
  have pX := PieceMapBijectivity.pbX h h1 hl hL c
  have lP := (RestrictedPieceLimit.iwahoriCover_isLimitPiece_parahoric h h1 hl hL c).1
  have lR := (RestrictedPieceLimit.iwahoriCover_isLimitPiece_cornerTube h h1 hl hL hd c).1
  by_cases hne : Nonempty c.μ.B.SpecialFibrePoints₂
  · obtain ⟨Rl, -, -, -, -, r5⟩ := h.rl O K hl hL
    let β : c.μP.B.SpecialFibrePoints₂ → c.μ.B.SpecialFibrePoints₂ := fun x =>
      Classical.epsilon fun x' : c.μ.B.SpecialFibrePoints₂ => x'.pt ∈ c.sr.L ∧ x'.map c.p'.π c.p'.ov = x
    have hb1 : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → (β x).pt ∈ c.sr.L ∧ (β x).map c.p'.π c.p'.ov = x :=
      fun x hx => Classical.epsilon_spec (PointSquareBijection.bwd h h1 hl hL hd c x hx)
    have hb2 : ∀ x' : c.μ.B.SpecialFibrePoints₂, x'.pt ∈ c.sr.L →
        (x'.map c.p'.π c.p'.ov).pt ∈ c.sP.L ∧ β (x'.map c.p'.π c.p'.ov) = x' := by
      intro x' hx'
      have f := PointSquareBijection.fwd h h1 hl hL hd c x' hx'
      refine ⟨f.1, ?_⟩
      have b1 := hb1 _ f.1
      have nz := mem_parahoricOpen_and_notMem_divisor h h1 hl hL c _ f.1
      refine SpecialPointUniqueness.uniq h h1 hl hL hd c _ _ (PointSquareBijection.fwd h h1 hl hL hd c _ b1.1).2 f.2 b1.2 ?_ ?_
      · rw [b1.2]; exact nz.1
      · rw [b1.2]; exact nz.2
    obtain ⟨eF, eY, -, -, hLe⟩ := RestrictedPiecePreimage.sr_pre w c.μP c.μ c.p' c.sq c.hsp ((h1 O K hl hL S.X).2.2.1 c.μ)
      ((h1 O K hl hL w.XP).2.2.1 c.μP) ((h1 O K hl hL w.XP).2.2.2.1 c.μP).2 c.sP c.repsP c.sr c.repsR
    have eYo : c.sr.Y = c.p'.π ⁻¹ᵁ c.sP.Y := SetLike.coe_injective eY
    obtain ⟨T, hT, -⟩ := r5 c.μ.B c.μP.B c.p' c.γ c.sP c.sr β pP pX lP lR c.rel c.hk hLe
      (PieceMapBijectivity.adm_γ h h1 hl hL c) eF eYo.le (Or.inl eYo) hb2 hb1
    refine Function.bijective_iff_has_inverse.mpr ⟨T b, fun z => ?_, fun z => ?_⟩
    · exact congrArg (fun f => f z) (hT b).1
    · exact congrArg (fun f => f z) (hT b).2
  · have s1 : Subsingleton (HS Λ c.μ.B c.sr b) := sub0 h h1 hl hL pX c.sr lR fun x _ => hne ⟨x⟩
    have s2 : Subsingleton (HS Λ c.μP.B c.sP b) := sub0 h h1 hl hL pP c.sP lP fun x hx =>
      hne ⟨(PointSquareBijection.bwd h h1 hl hL hd c x hx).choose⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0, Subsingleton.elim _ _⟩⟩

end CoverPullbackBijective

theorem pullbackBijectiveOnPieces_of_operatorFacts (Λ : Type) [CommRing Λ] (l : ℕ) (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) : IsPullbackBijectiveOnPieces Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w b c
  exact CoverPullbackBijective.cover_pullback_bijective_of_mem_cells h h1 hl hL hd c

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace InverseKernelExistence
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

def R5 (Λ : Type) [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop) :
    Prop :=
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (γ : WeightedCorrespondence A B) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) →
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) → s'.TruncationPieceLeOver p.π s → γ.Adm s s' → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∃ T : ∀ b, HS Λ B s' b →ₗ[Λ] HS Λ A s b, (∀ b, T b ∘ₗ γ.op Λ s s' b = LinearMap.id ∧ γ.op Λ s s' b ∘ₗ T b = LinearMap.id) ∧
      Rl B A s' s T fun x => Finsupp.single (β x) 1

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

def beta (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (x : c.μP.B.SpecialFibrePoints₂) : c.μ.B.SpecialFibrePoints₂ :=
  Classical.epsilon fun x' : c.μ.B.SpecialFibrePoints₂ => x'.pt ∈ c.sr.L ∧ x'.map c.p'.π c.p'.ov = x

include h h1 hl hL

theorem beta_mem_and_map_eq (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (x : c.μP.B.SpecialFibrePoints₂) (hx : x.pt ∈ c.sP.L) :
    (beta c x).pt ∈ c.sr.L ∧ (beta c x).map c.p'.π c.p'.ov = x :=
  Classical.epsilon_spec (PointSquareBijection.bwd h h1 hl hL hd c x hx)

theorem map_mem_and_beta_map_eq (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (x' : c.μ.B.SpecialFibrePoints₂) (hx' : x'.pt ∈ c.sr.L) :
    (x'.map c.p'.π c.p'.ov).pt ∈ c.sP.L ∧ beta c (x'.map c.p'.π c.p'.ov) = x' := by
  have f := PointSquareBijection.fwd h h1 hl hL hd c x' hx'
  refine ⟨f.1, ?_⟩
  have b1 := beta_mem_and_map_eq h h1 hl hL hd c _ f.1
  have nz := CoverPullbackBijective.mem_parahoricOpen_and_notMem_divisor h h1 hl hL c _ f.1
  refine SpecialPointUniqueness.uniq h h1 hl hL hd c _ _ (PointSquareBijection.fwd h h1 hl hL hd c _ b1.1).2 f.2 b1.2 ?_ ?_
  · rw [b1.2]; exact nz.1
  · rw [b1.2]; exact nz.2

theorem inv_ex (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂]
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r5 : R5 Λ Rl) :
    ∃ T : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μP.B c.sP b,
      (∀ b, T b ∘ₗ c.γ.op Λ c.sP c.sr b = LinearMap.id ∧ c.γ.op Λ c.sP c.sr b ∘ₗ T b = LinearMap.id) ∧
      Rl c.μ.B c.μP.B c.sr c.sP T fun x => Finsupp.single (beta c x) 1 := by
  obtain ⟨eF, eY, -, -, hLe⟩ := RestrictedPiecePreimage.sr_pre w c.μP c.μ c.p' c.sq c.hsp ((h1 O K hl hL S.X).2.2.1 c.μ)
    ((h1 O K hl hL w.XP).2.2.1 c.μP) ((h1 O K hl hL w.XP).2.2.2.1 c.μP).2 c.sP c.repsP c.sr c.repsR
  have eYo : c.sr.Y = c.p'.π ⁻¹ᵁ c.sP.Y := SetLike.coe_injective eY
  exact r5 c.μ.B c.μP.B c.p' c.γ c.sP c.sr (beta c) (PieceMapBijectivity.pbP h h1 hl hL c) (PieceMapBijectivity.pbX h h1 hl hL c)
    (RestrictedPieceLimit.iwahoriCover_isLimitPiece_parahoric h h1 hl hL c).1 (RestrictedPieceLimit.iwahoriCover_isLimitPiece_cornerTube h h1 hl hL hd c).1 c.rel c.hk hLe
    (PieceMapBijectivity.adm_γ h h1 hl hL c) eF eYo.le (Or.inl eYo) (map_mem_and_beta_map_eq h h1 hl hL hd c) (beta_mem_and_map_eq h h1 hl hL hd c)

theorem r5_of : ∃ Rl, R5 Λ Rl ∧ ((h.rl O K hl hL).choose = Rl) := by
  exact ⟨_, (h.rl O K hl hL).choose_spec.2.2.2.2, rfl⟩

end InverseKernelExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace PieceMapKernelRelation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

def R1 (Λ : Type) [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop) :
    Prop :=
  ∀ A' A (γ : WeightedCorrespondence A' A) s' s ρ, A'.HasProperBaseChange Λ → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → γ.Adm s' s → γ.HasFiniteTargets s'.L s.Y →
    (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
    Rl A' A s' s (γ.op Λ s' s) ρ

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem sc_pts (c : IwahoriCoverData.SwapTransportData Λ w b) (y : c.μ.B.Pt) (hy : y.red.pt ∈ c.sc.L) :
    ∀ j, S.Δ.deg j (y.map c.μ.a c.μ.ov) = d j := by
  have h2 := (RestrictedPieceLimit.reps_L c.μ c.sc _ c.repsC y).mp hy
  obtain ⟨hN, -, hi⟩ := h2
  have hj := (CornerBoundaryAdmissibility.not_N _).mp hN
  intro j
  by_cases e : j = i
  · subst e; exact le_antisymm (not_lt.mp hi) (CornerStability.deg_ge w _ hj)
  · exact hj j e

theorem iwahoriCover_isLimitPiece_corner (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) : IsSmoothLocusPiece c.μ.B c.sc ∧ c.sc.L ⊆ c.μ.a ⁻¹ᵁ S.Y d := by
  have hI := c.isoX
  have hdens := ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.2.2.2
  have hsub : c.sc.L ⊆ c.μ.a ⁻¹ᵁ S.Y d := by
    refine CuttableUnionRepresentatives.sub_of_pts hdens ?_ ?_ ((S.Y d).2.preimage c.μ.a.continuous) fun y hy => ?_
    · exact c.sc.Y.2.isLocallyClosed.inter
        (c.sc.t.cT.isLocallyClosed.inter c.sc.t.cT'.isOpen_compl.isLocallyClosed)
    · exact fun x hx => c.repsC.2.2.1.2.1 hx.2.1
    · show c.μ.a y.red.pt ∈ S.Y d
      rw [← PointMapFunctoriality.red_map_pt y c.μ.a c.μ.ov]
      exact ((S.lim d hd).mem _).mpr (sc_pts h h1 hl hL c y hy)
  exact ⟨⟨c.repsC.1.2.1, fun x hx => by_contra fun h' => hx (c.repsC.2.1.2.1 h'), c.repsC.2.2.1.2.1,
    c.μ.a ⁻¹ᵁ S.Y d, SmoothLimitRepresentative.smooth_pre c.μ (S.lim d hd), hsub⟩, hsub⟩

theorem isRealised_pieceMap_corner_cornerTube (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b)
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r1 : R1 Λ Rl) : Rl c.μ.B c.μ.B c.sc c.sr (dgo Λ c.μ.B c.sc c.sr) (fun x => Finsupp.single x 1) := by
  obtain ⟨δ, hδR, hδk, hδop⟩ := (h.og O K hl hL).1 c.μ.B
  have lrc := PieceMapBijectivity.le_rc h h1 hl hL c
  have e : (fun b => δ.op Λ c.sc c.sr b) = dgo Λ c.μ.B c.sc c.sr := funext fun b => (hδop c.sc c.sr).2 lrc b
  rw [← e]
  refine r1 _ _ δ c.sc c.sr _ (PieceMapBijectivity.pbX h h1 hl hL c) (iwahoriCover_isLimitPiece_corner h h1 hl hL hd c).1 (RestrictedPieceLimit.iwahoriCover_isLimitPiece_cornerTube h h1 hl hL hd c).1
    ((hδop c.sc c.sr).1.mpr lrc) ?_ ?_
  · intro x _
    refine (Set.finite_singleton x).subset ?_
    rintro x' ⟨-, y', y, hr, rfl, rfl⟩
    rw [(hδR y' y).mp hr]; rfl
  · intro y _ x' _
    rw [hδk, LinearMap.id_apply, Finsupp.mapDomain_single]

theorem isRealised_cover_pullback (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b)
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r1 : R1 Λ Rl) :
    Rl c.μP.B c.μ.B c.sP c.sr (c.γ.op Λ c.sP c.sr) (fun x => Finsupp.single (x.map c.p'.π c.p'.ov) 1) := by
  refine r1 _ _ c.γ c.sP c.sr _ (PieceMapBijectivity.pbP h h1 hl hL c) (RestrictedPieceLimit.iwahoriCover_isLimitPiece_parahoric h h1 hl hL c).1
    (RestrictedPieceLimit.iwahoriCover_isLimitPiece_cornerTube h h1 hl hL hd c).1 (PieceMapBijectivity.adm_γ h h1 hl hL c) ?_ ?_
  · intro x _
    refine (Set.finite_singleton (x.map c.p'.π c.p'.ov)).subset ?_
    rintro x' ⟨-, y', y, hr, rfl, rfl⟩
    rw [← (c.rel y' y).mp hr, PointMapFunctoriality.red_map]; rfl
  · intro y _ x' _
    rw [c.hk, Finsupp.mapDomain_single, PointMapFunctoriality.red_map]

end PieceMapKernelRelation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace IdentityCoverInverse
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

def idCov (A : IntegralModel₂ O K) : Cov A A where
  π := 𝟙 _
  ov := Category.id_comp _
  d := 𝟙 _
  w := by simp

theorem closedPoint_map_id {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) : x.map (𝟙 _) (Category.id_comp _) = x := Subtype.ext (Category.comp_id _)

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem mem_cornerTube_iff_mem_corner (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) : x.pt ∈ c.sr.L ↔ x.pt ∈ c.sc.L := by
  obtain ⟨y, hy, -⟩ := hL c.μ.B x ⊤ (by simp)
  rw [← hy, RestrictedPieceLimit.reps_L c.μ c.sr _ c.repsR y, RestrictedPieceLimit.reps_L c.μ c.sc _ c.repsC y, CornerBoundaryAdmissibility.sr_L w]

theorem dgo_inv (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b)
    (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
    (r5 : InverseKernelExistence.R5 Λ Rl) :
    ∃ T : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μ.B c.sc b,
      (∀ b, T b ∘ₗ dgo Λ c.μ.B c.sc c.sr b = LinearMap.id ∧ dgo Λ c.μ.B c.sc c.sr b ∘ₗ T b = LinearMap.id) ∧
      Rl c.μ.B c.μ.B c.sr c.sc T fun x => Finsupp.single x 1 := by
  obtain ⟨δ, hδR, hδk, hδop⟩ := (h.og O K hl hL).1 c.μ.B
  have lrc := PieceMapBijectivity.le_rc h h1 hl hL c
  have h3 := (h1 O K hl hL S.X).2.2.1 c.μ
  have eF : c.sr.F = c.sc.F := RestrictedPiecePreimage.req h3 c.repsR.1 c.repsC.1
  have eY : c.sr.Y = c.sc.Y := SetLike.coe_injective (compl_injective (RestrictedPiecePreimage.req h3 c.repsR.2.1 c.repsC.2.1))
  have eYo : c.sr.Y = (idCov c.μ.B).π ⁻¹ᵁ c.sc.Y := by
    rw [eY]; ext x; simp [idCov]
  obtain ⟨T, hT, hR⟩ := r5 c.μ.B c.μ.B (idCov c.μ.B) δ c.sc c.sr id (PieceMapBijectivity.pbX h h1 hl hL c) (PieceMapBijectivity.pbX h h1 hl hL c)
    (PieceMapKernelRelation.iwahoriCover_isLimitPiece_corner h h1 hl hL hd c).1 (RestrictedPieceLimit.iwahoriCover_isLimitPiece_cornerTube h h1 hl hL hd c).1
    (fun y y' => by rw [hδR]; exact ⟨fun e => (PointMapFunctoriality.pt_map_id y').trans e.symm, fun e => ((PointMapFunctoriality.pt_map_id y').symm.trans e).symm⟩)
    (fun y' => by rw [hδk, LinearMap.id_apply]; exact congrArg (fun v => Finsupp.single v (1 : ℤ)) (PointMapFunctoriality.pt_map_id y').symm)
    lrc ((hδop c.sc c.sr).1.mpr lrc) (by rw [eF]; ext x; simp [idCov]) eYo.le (Or.inl eYo)
    (fun x' hx' => by
      show (x'.map (𝟙 _) (Category.id_comp _)).pt ∈ c.sc.L ∧ x'.map (𝟙 _) (Category.id_comp _) = x'
      rw [closedPoint_map_id]; exact ⟨(mem_cornerTube_iff_mem_corner h h1 hl hL c x').mp hx', rfl⟩)
    (fun x hx => by
      show x.pt ∈ c.sr.L ∧ x.map (𝟙 _) (Category.id_comp _) = x
      rw [closedPoint_map_id]; exact ⟨(mem_cornerTube_iff_mem_corner h h1 hl hL c x).mpr hx, rfl⟩)
  refine ⟨T, fun b => ?_, hR⟩
  rw [← (hδop c.sc c.sr).2 lrc b]
  exact hT b

end IdentityCoverInverse
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
namespace SwapIsomorphismLifts
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

theorem phi_eq (c : IwahoriCoverData.SwapTransportData Λ w b) (hγ : Function.Bijective (c.γ.op Λ c.sP c.sr b))
    (hd : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b)) (T₂ : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μ.B c.sc b)
    (h₂ : ∀ b, T₂ b ∘ₗ dgo Λ c.μ.B c.sc c.sr b = LinearMap.id ∧ dgo Λ c.μ.B c.sc c.sr b ∘ₗ T₂ b = LinearMap.id)
    (z : HS Λ c.μP.B c.sP b) : SwapIsomorphism.Phi c hγ hd z = T₂ b (c.γ.op Λ c.sP c.sr b z) := by
  apply hd.1
  have e := congrArg (fun f => f (c.γ.op Λ c.sP c.sr b z)) (h₂ b).2
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e
  rw [e]
  show dgo Λ c.μ.B c.sc c.sr b ((LinearEquiv.ofBijective _ hd).symm (c.γ.op Λ c.sP c.sr b z)) = _
  exact (LinearEquiv.ofBijective _ hd).apply_symm_apply _

theorem phi_symm_eq (c : IwahoriCoverData.SwapTransportData Λ w b) (hγ : Function.Bijective (c.γ.op Λ c.sP c.sr b))
    (hd : Function.Bijective (dgo Λ c.μ.B c.sc c.sr b)) (T₁ : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μP.B c.sP b)
    (h₁ : ∀ b, T₁ b ∘ₗ c.γ.op Λ c.sP c.sr b = LinearMap.id ∧ c.γ.op Λ c.sP c.sr b ∘ₗ T₁ b = LinearMap.id)
    (v : HS Λ c.μ.B c.sc b) : (SwapIsomorphism.Phi c hγ hd).symm v = T₁ b (dgo Λ c.μ.B c.sc c.sr b v) := by
  apply (SwapIsomorphism.Phi c hγ hd).injective
  rw [LinearEquiv.apply_symm_apply]
  apply hd.1
  have e := congrArg (fun f => f (dgo Λ c.μ.B c.sc c.sr b v)) (h₁ b).2
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e
  show _ = dgo Λ c.μ.B c.sc c.sr b ((LinearEquiv.ofBijective _ hd).symm
    (c.γ.op Λ c.sP c.sr b (T₁ b (dgo Λ c.μ.B c.sc c.sr b v))))
  rw [e]
  exact ((LinearEquiv.ofBijective _ hd).apply_symm_apply _).symm

theorem lift_st {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (c : IwahoriCoverData.SwapTransportData Λ w b) :
    ∃ G : WeightedCorrespondence c.μ.B c.μ.B, IsLift (S.U (S.st i)) c.μ c.μ G ∧ c.ρ (X (S.st i)) = G.op Λ c.sc c.sc b := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 S.X S.X (S.U (S.st i)) c.μ c.μ
  exact ⟨G, ⟨hG1, hG2, hG3⟩, c.act _ G ⟨hG1, hG2, hG3⟩⟩

theorem lift_P {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (c : IwahoriCoverData.SwapTransportData Λ w b)
    (g : Option {g // g ≠ S.st i}) :
    ∃ G : WeightedCorrespondence c.μP.B c.μP.B, IsLift (w.UP g) c.μP c.μP G ∧ c.ρ' (X g) = G.op Λ c.sP c.sP b := by
  obtain ⟨G, hG1, hG2, hG3, -⟩ := (h.gc O K hl hL).1 w.XP w.XP (w.UP g) c.μP c.μP
  exact ⟨G, ⟨hG1, hG2, hG3⟩, c.actP _ G ⟨hG1, hG2, hG3⟩⟩

end SwapIsomorphismLifts
end NearbyCycles
end
end
