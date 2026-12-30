import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def OpDefP : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), UniversalPushforwardBaseChange Λ γ.c₂ → γ.IsWeightedTrace Λ (γ.trG Λ) ∧
  (∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ), χ.IsPush ∧
    (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 ∧
    (A.φΨ Λ).comp (γ.tr Λ) A.g 0 = (γ.trG Λ).comp χ A.g 0) ∧
  (∀ x : Sp K ⟶ A.G, x ≫ A.fG = 𝟙 _ → IsWt (derivedPushArrow γ.d₂ (done Λ γ.C.G)) (γ.trG Λ) x fun z =>
    ((∑ᶠ x' : {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z}, γ.w (x'.1 (closedPoint K)) : ℤ) : Λ)) ∧
  ∀ s' s, γ.Adm s' s → ∀ b y z, γ.IsOp Λ s' s b y z ↔ z = γ.op Λ s' s b y
def ZigzagOperatorOfProperBaseChange : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (ζ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ)), UniversalPushforwardBaseChange Λ γ.c₂ →
  ζ.Pres γ → ∀ s' s, γ.Adm s' s → ζ.Adm s' s → ∀ b y z, ζ.IsOp s' s b y z ↔ z = γ.op Λ s' s b y
variable {Λ l}
theorem WeightedCorrespondence.properBaseChange_leg₂ {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
    (h : A'.HasProperBaseChange Λ) : UniversalPushforwardBaseChange Λ γ.c₂ := h A.f γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) γ.cl γ.pr₂
theorem operator_defined_of_properBaseChange (h : OpDefP Λ l) : OpDef Λ l := fun O K _ _ _ _ _ a b A' A γ hp =>
  ⟨γ.properBaseChange_leg₂ hp, h O K a b A' A γ (γ.properBaseChange_leg₂ hp)⟩
theorem operatorZigzag_of_properBaseChange (h : ZigzagOperatorOfProperBaseChange Λ l) : OperatorZigzag Λ l := fun O K _ _ _ _ _ a b A' A γ ζ hp => h O K a b A' A γ ζ (γ.properBaseChange_leg₂ hp)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace PiecePreimageIdentityAction
variable {X Y : SmallScheme₂}
theorem pre_id (s : TruncationPiece X) : s.pre (𝟙 X) = s := by
  obtain ⟨F, cF, Y, dj, t⟩ := s
  obtain ⟨T, T', cT, cT'⟩ := t
  simp [TruncationPiece.pre, ClosedPair.pre]
theorem le_pre {s₁ s : TruncationPiece X} (h : s₁.TruncationPieceLeOver (𝟙 X) s) (g : Y ⟶ X) : (s₁.pre g).TruncationPieceLeOver (𝟙 Y) (s.pre g) := by
  intro y; have := h (g y); simpa [TruncationPiece.pre, ClosedPair.pre] using this
theorem pre_le (s : TruncationPiece X) (g : Y ⟶ X) : (s.pre g).TruncationPieceLeOver g s := by
  intro y; refine ⟨fun h => h, fun h _ => ⟨h, fun x => x, fun x => x⟩⟩
theorem le_refl (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := by
  have := pre_le s (𝟙 X); rwa [pre_id] at this
theorem trp_middle_unique {s₁ s₂ s₂' s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (h' : TruncationPiece.IsPieceTriple s₁ s₂' s₃) : s₂ = s₂' := by
  obtain ⟨F, cF, Y, dj, T, T', cT, cT'⟩ := s₂
  obtain ⟨F', cF', Y', dj', U, U', cU, cU'⟩ := s₂'
  obtain ⟨F1, -, Y1, -, a, b, -, -, -⟩ := h
  obtain ⟨F1', -, Y1', -, a', b', -, -, -⟩ := h'
  simp only at F1 Y1 a b F1' Y1' a' b'
  subst F1 Y1 a b F1' Y1' a' b'
  rfl
theorem truncationPiece_triple_pre {s₁ s₂ s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (g : Y ⟶ X) :
    TruncationPiece.IsPieceTriple (s₁.pre g) (s₂.pre g) (s₃.pre g) where
  F₁ := by simp only [TruncationPiece.pre, h.F₁]
  F₃ := by simp only [TruncationPiece.pre, h.F₃]
  Y₁ := by simp only [TruncationPiece.pre, h.Y₁]
  Y₃ := by simp only [TruncationPiece.pre, h.Y₃]
  a := by simp only [TruncationPiece.pre, ClosedPair.pre, h.a]
  b := by simp only [TruncationPiece.pre, ClosedPair.pre, h.b]
  c := by simp only [TruncationPiece.pre, ClosedPair.pre, h.c]
  le₁ := fun y hy h' => h.le₁ (g y) hy h'
  le₂ := fun y hy h' => h.le₂ (g y) hy h'
variable {Λ : Type} [CommRing Λ]
theorem id_act {K : D Λ X} {n : ℤ} (c : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act c n = c := by
  rw [DerivedArrowOver.act_id_map _ _ (by omega)]; exact DerivedArrowOver.id_comp c
theorem zero_act {f : X ⟶ Y} {m n : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (k : ℤ) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  rwa [zero_smul, zero_smul] at this
end PiecePreimageIdentityAction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace OperatorTriangleExactness
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X}
theorem ex_ab (T : Tri K₁ K₂ K₃) (n : ℤ) :
    Function.Exact (fun c : EtaleHypercohomology K₁ n => T.a.act c n) (fun c : EtaleHypercohomology K₂ n => T.b.act c n) := by
  intro y
  constructor
  · intro h
    dsimp only at h
    rw [DerivedArrowOver.act_id_map (k := n) _ _ (by omega)] at h
    obtain ⟨x, hx⟩ := T.ex₂ n _ y h
    refine ⟨x, ?_⟩
    dsimp only
    rw [DerivedArrowOver.act_id_map (k := n) _ _ (by omega)]; exact hx
  · rintro ⟨x, rfl⟩
    show T.b.act (T.a.act x n) n = 0
    rw [DerivedArrowOver.act_act _ _ x (Category.comp_id _) (by omega) (by omega) (by omega : (0 : ℤ) + 0 = 0), T.b_a]
    exact PiecePreimageIdentityAction.zero_act x n (by omega)
theorem triangle_cohomology_exact_at_third (T : Tri K₁ K₂ K₃) (n k : ℤ) (hk : 1 + n = k) :
    Function.Exact (fun c : EtaleHypercohomology K₂ n => T.b.act c n) (fun c : EtaleHypercohomology K₃ n => T.c.act c k) := by
  intro y
  constructor
  · intro h
    dsimp only at h
    rw [DerivedArrowOver.act_id_map _ _ hk] at h
    obtain ⟨x, hx⟩ := T.ex₃ n k hk _ y h
    refine ⟨x, ?_⟩
    dsimp only
    rw [DerivedArrowOver.act_id_map (k := n) _ _ (by omega)]; exact hx
  · rintro ⟨x, rfl⟩
    show T.c.act (T.b.act x n) k = 0
    rw [DerivedArrowOver.act_act _ _ x (Category.comp_id _) (by omega) (by omega) (by omega : (1 : ℤ) + 0 = 1), T.c_b]
    exact PiecePreimageIdentityAction.zero_act x k (by omega)
theorem triangle_cohomology_exact_at_first (T : Tri K₁ K₂ K₃) (n k : ℤ) (hk : 1 + n = k) :
    Function.Exact (fun c : EtaleHypercohomology K₃ n => T.c.act c k) (fun c : EtaleHypercohomology K₁ k => T.a.act c k) := by
  intro y
  constructor
  · intro h
    dsimp only at h
    rw [DerivedArrowOver.act_id_map (k := k) _ _ (by omega)] at h
    obtain ⟨x, hx⟩ := T.ex₁ n k hk _ y h
    refine ⟨x, ?_⟩
    dsimp only
    rw [DerivedArrowOver.act_id_map _ _ hk]; exact hx
  · rintro ⟨x, rfl⟩
    show T.a.act (T.c.act x k) k = 0
    rw [DerivedArrowOver.act_act _ _ x (Category.comp_id _) hk (by omega) (by omega : (0 : ℤ) + 1 = 1), T.a_c]
    exact PiecePreimageIdentityAction.zero_act x k (by omega)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def cn (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) : DerivedArrowOver (𝟙 A.M) 1 (s₁.ob (A.Ψ Λ)) (s₃.ob (A.Ψ Λ)) :=
  Classical.epsilon fun c => ∃ s₂, TruncationPiece.IsPieceTriple s₁ s₂ s₃ ∧
    IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id (A.Ψ Λ))) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id (A.Ψ Λ))) c
variable (Λ) in
def del (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ) : HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1) :=
  (cn Λ A s₃ s₁).actLinearMap b (b + 1)
theorem isDist_lo_lo_cn (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) {s₁ s₂ s₃ : TruncationPiece A.M} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) :
    IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id (A.Ψ Λ))) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id (A.Ψ Λ))) (cn Λ A s₃ s₁) := by
  have ex : ∃ c, ∃ s₂', TruncationPiece.IsPieceTriple s₁ s₂' s₃ ∧
      IsDist (TruncationPiece.lo s₂' s₁ (DerivedArrowOver.id (A.Ψ Λ))) (TruncationPiece.lo s₃ s₂' (DerivedArrowOver.id (A.Ψ Λ))) c := by
    obtain ⟨c, hc⟩ := p.tri h hb
    exact ⟨c, s₂, h, hc⟩
  obtain ⟨s₂', h', hd⟩ := Classical.epsilon_spec ex
  rw [PiecePreimageIdentityAction.trp_middle_unique h h']
  exact hd
def tri (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) {s₁ s₂ s₃ : TruncationPiece A.M} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) :
    Tri (s₁.ob (A.Ψ Λ)) (s₂.ob (A.Ψ Λ)) (s₃.ob (A.Ψ Λ)) :=
  ⟨_, _, _, isDist_lo_lo_cn p A hb h⟩
theorem exact3 (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) {s₁ s₂ s₃ : TruncationPiece A.M} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (b : ℤ) :
    Function.Exact (dgo Λ A s₁ s₂ b) (dgo Λ A s₂ s₃ b) ∧ Function.Exact (dgo Λ A s₂ s₃ b) (del Λ A s₃ s₁ b) ∧
      Function.Exact (del Λ A s₃ s₁ b) (dgo Λ A s₁ s₂ (b + 1)) :=
  ⟨ex_ab (tri p A hb h) b, triangle_cohomology_exact_at_third (tri p A hb h) b (b + 1) (by omega), triangle_cohomology_exact_at_first (tri p A hb h) b (b + 1) (by omega)⟩
end OperatorTriangleExactness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace OperatorChangeOfPieces
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem piece_act_comp (p : PieceCalculus Λ) {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X)
    (hg : g ≫ g' = gg) {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K)
    (h₁ : s''.TruncationPieceLeOver g s') (h₂ : s'.TruncationPieceLeOver g' s) (b₁ : Bdd K'') (b₂ : Bdd K') (b₃ : Bdd K) {b : ℤ} (c : EtaleHypercohomology (s.ob K) b) :
    (TruncationPiece.lo s'' s' φ).act ((TruncationPiece.lo s' s ψ).act c b) b = (TruncationPiece.lo s'' s (φ.comp ψ gg 0 hg)).act c b := by
  rw [DerivedArrowOver.act_act _ _ c hg (by omega) (by omega) (by omega : (0 : ℤ) + 0 = 0), p.comp gg hg (by omega) φ ψ h₁ h₂ b₁ b₂ b₃]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem bounded_nearbyCycles (a : ModelBasicProperties Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) (A : IntegralModel₂ O K) : Bdd (A.Ψ Λ) := ⟨0, ((a O K hl hL).1 A).2.2.1⟩
theorem bdd_pushforward_nearbyCycles {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : Bdd (γ.C.Ψ Λ)) : Bdd (γ.PP Λ) := (derivedPushArrow_push γ.c₂ hC).bdd hC
omit [Trait O K] in
theorem dgo_apply (A : IntegralModel₂ O K) (s' s : TruncationPiece A.M) (b : ℤ) (y : HS Λ A s' b) :
    dgo Λ A s' s b y = (TruncationPiece.lo s s' (DerivedArrowOver.id (A.Ψ Λ))).act y b := rfl
theorem push_act_restriction_compat (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : Bdd (γ.C.Ψ Λ)) (hA' : Bdd (A'.Ψ Λ))
    (hP : Bdd (γ.PP Λ)) {s₁' s' : TruncationPiece A'.M} {s s₁ : TruncationPiece A.M} (h₁ : s'.TruncationPieceLeOver (𝟙 _) s₁') (had : γ.Adm s' s)
    (h₃ : s₁.TruncationPieceLeOver (𝟙 _) s) (b : ℤ) (y₁ : HS Λ A' s₁' b) (w : EtaleHypercohomology (s.ob (γ.PP Λ)) b)
    (hw1 : (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).act w b =
      (TruncationPiece.lo (s.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act (dgo Λ A' s₁' s' b y₁) b) :
    (TruncationPiece.lo (s₁.pre γ.c₂) s₁ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).act ((TruncationPiece.lo s₁ s (DerivedArrowOver.id (γ.PP Λ))).act w b) b =
      (TruncationPiece.lo (s₁.pre γ.c₂) s₁' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act y₁ b := by
  rw [dgo_apply] at hw1
  have hs1 : (s₁.pre γ.c₂).TruncationPieceLeOver γ.c₁ s' := by simpa using p.le_comp (PiecePreimageIdentityAction.le_pre h₃ γ.c₂) had
  calc _ = (TruncationPiece.lo (s₁.pre γ.c₂) s ((derivedPushArrow γ.c₂ (γ.C.Ψ Λ)).comp (DerivedArrowOver.id _) γ.c₂ 0 (Category.comp_id _))).act w b :=
        piece_act_comp p _ _ _ _ (PiecePreimageIdentityAction.pre_le s₁ γ.c₂) h₃ hC hP hP w
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) s ((DerivedArrowOver.id _).comp (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) γ.c₂ 0 (Category.id_comp _))).act w b := by
        rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id _)).act ((TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ _)).act w b) b :=
        (piece_act_comp p _ _ _ _ (PiecePreimageIdentityAction.le_pre h₃ γ.c₂) (PiecePreimageIdentityAction.pre_le s γ.c₂) hC hC hP w).symm
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) (s.pre γ.c₂) (DerivedArrowOver.id _)).act ((TruncationPiece.lo (s.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act
        ((TruncationPiece.lo s' s₁' (DerivedArrowOver.id _)).act y₁ b) b) b := by rw [hw1]
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) s' ((DerivedArrowOver.id _).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) γ.c₁ 0 (Category.id_comp _))).act
        ((TruncationPiece.lo s' s₁' (DerivedArrowOver.id _)).act y₁ b) b := piece_act_comp p _ _ _ _ (PiecePreimageIdentityAction.le_pre h₃ γ.c₂) had hC hC hA' _
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act ((TruncationPiece.lo s' s₁' (DerivedArrowOver.id _)).act y₁ b) b := by
        rw [DerivedArrowOver.id_comp]
    _ = (TruncationPiece.lo (s₁.pre γ.c₂) s₁' ((psi Λ γ.c₁ γ.d₁ γ.w₁).comp (DerivedArrowOver.id _) γ.c₁ 0 (Category.comp_id _))).act y₁ b :=
        piece_act_comp p _ _ _ _ hs1 h₁ hC hA' hA' y₁
    _ = _ := by rw [DerivedArrowOver.comp_id]
theorem trace_act_restriction_compat (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hA : Bdd (A.Ψ Λ)) (hP : Bdd (γ.PP Λ)) {s s₁ : TruncationPiece A.M}
    (h₃ : s₁.TruncationPieceLeOver (𝟙 _) s) (b : ℤ) (w : EtaleHypercohomology (s.ob (γ.PP Λ)) b) (z : HS Λ A s b)
    (hw2 : (TruncationPiece.lo s s (γ.tr Λ)).act w b = z) :
    (TruncationPiece.lo s₁ s₁ (γ.tr Λ)).act ((TruncationPiece.lo s₁ s (DerivedArrowOver.id (γ.PP Λ))).act w b) b = dgo Λ A s s₁ b z := by
  rw [dgo_apply]
  calc _ = (TruncationPiece.lo s₁ s ((γ.tr Λ).comp (DerivedArrowOver.id _) (𝟙 _) 0 (Category.comp_id _))).act w b :=
        piece_act_comp p _ _ _ _ (PiecePreimageIdentityAction.le_refl s₁) h₃ hA hP hP w
    _ = (TruncationPiece.lo s₁ s ((DerivedArrowOver.id _).comp (γ.tr Λ) (𝟙 _) 0 (Category.comp_id _))).act w b := by
        rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
    _ = (TruncationPiece.lo s₁ s (DerivedArrowOver.id _)).act ((TruncationPiece.lo s s (γ.tr Λ)).act w b) b :=
        (piece_act_comp p _ _ _ _ h₃ (PiecePreimageIdentityAction.le_refl s) hA hA hP w).symm
    _ = _ := by rw [hw2]
theorem cl2 (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (d : OpDefP Λ l) : ForallTraits l fun O K _ _ _ _ =>
    ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s' s s₁, s'.TruncationPieceLeOver (𝟙 _) s₁' → γ.Adm s' s → s₁.TruncationPieceLeOver (𝟙 _) s →
    γ.Adm s₁' s₁ ∧ ∀ b, γ.op Λ s₁' s₁ b = dgo Λ A s s₁ b ∘ₗ γ.op Λ s' s b ∘ₗ dgo Λ A' s₁' s' b := by
  intro O K _ _ _ _ _ hl hL A' A γ hPB s₁' s' s s₁ h₁ had h₃
  have hpc := γ.properBaseChange_leg₂ hPB
  have hC := bounded_nearbyCycles a hl hL γ.C
  have hP := bdd_pushforward_nearbyCycles γ hC
  have had₁ : γ.Adm s₁' s₁ := by
    have := p.le_comp (p.le_comp (PiecePreimageIdentityAction.le_pre h₃ γ.c₂) had) h₁
    show (s₁.pre γ.c₂).TruncationPieceLeOver γ.c₁ s₁'
    simpa using this
  refine ⟨had₁, fun b => LinearMap.ext fun y₁ => ?_⟩
  have hop := (d O K hl hL A' A γ hpc).2.2.2
  obtain ⟨w, hw1, hw2⟩ := (hop s' s had b (dgo Λ A' s₁' s' b y₁) (γ.op Λ s' s b (dgo Λ A' s₁' s' b y₁))).2 rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact ((hop s₁' s₁ had₁ b y₁ _).1 ⟨_, push_act_restriction_compat p γ hC (bounded_nearbyCycles a hl hL A') hP h₁ had h₃ b y₁ w hw1,
    trace_act_restriction_compat p γ (bounded_nearbyCycles a hl hL A) hP h₃ b w _ hw2⟩).symm
end OperatorChangeOfPieces
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing OperatorTriangleExactness OperatorChangeOfPieces
namespace OperatorConnectingMap
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem aa1 {X Y : SmallScheme₂} {e : X ⟶ Y} {J : D Λ X} {K L : D Λ Y} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver (𝟙 Y) 1 K L) {b : ℤ}
    (c : EtaleHypercohomology L b) : α.act (φ.act c (b + 1)) (b + 1) = (α.comp φ e 1 (Category.comp_id e)).act c (b + 1) :=
  DerivedArrowOver.act_act _ _ c _ (by omega) (by omega) (by omega)
theorem aa2 {X Y : SmallScheme₂} {e : X ⟶ Y} {J K : D Λ X} {L : D Λ Y} (α : DerivedArrowOver (𝟙 X) 1 J K) (φ : DerivedArrowOver e 0 K L) {b : ℤ}
    (c : EtaleHypercohomology L b) : α.act (φ.act c b) (b + 1) = (α.comp φ e 1 (Category.id_comp e)).act c (b + 1) :=
  DerivedArrowOver.act_act _ _ c _ (by omega) (by omega) (by omega)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem push_act_connecting_compat (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hC : Bdd (γ.C.Ψ Λ)) (hA' : Bdd (A'.Ψ Λ))
    (hP : Bdd (γ.PP Λ)) {s₁' s₂' s₃' : TruncationPiece A'.M} {s₁ s₂ s₃ : TruncationPiece A.M} (h' : TruncationPiece.IsPieceTriple s₁' s₂' s₃') (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃)
    (ad₁ : γ.Adm s₁' s₁) (ad₂ : γ.Adm s₂' s₂) (ad₃ : γ.Adm s₃' s₃)
    (cP : DerivedArrowOver (𝟙 A.M) 1 (s₁.ob (γ.PP Λ)) (s₃.ob (γ.PP Λ)))
    (hcP : IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id (γ.PP Λ))) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id (γ.PP Λ))) cP)
    (cC : DerivedArrowOver (𝟙 γ.C.M) 1 ((s₁.pre γ.c₂).ob (γ.C.Ψ Λ)) ((s₃.pre γ.c₂).ob (γ.C.Ψ Λ)))
    (hcC : IsDist (TruncationPiece.lo (s₂.pre γ.c₂) (s₁.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ)))
      (TruncationPiece.lo (s₃.pre γ.c₂) (s₂.pre γ.c₂) (DerivedArrowOver.id (γ.C.Ψ Λ))) cC)
    (b : ℤ) (y : HS Λ A' s₃' b) (w : EtaleHypercohomology (s₃.ob (γ.PP Λ)) b)
    (hw1 : (TruncationPiece.lo (s₃.pre γ.c₂) s₃ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).act w b =
      (TruncationPiece.lo (s₃.pre γ.c₂) s₃' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act y b) :
    (TruncationPiece.lo (s₁.pre γ.c₂) s₁ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).act (cP.act w (b + 1)) (b + 1) =
      (TruncationPiece.lo (s₁.pre γ.c₂) s₁' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act ((cn Λ A' s₃' s₁').act y (b + 1)) (b + 1) := by
  have hp := PiecePreimageIdentityAction.truncationPiece_triple_pre h γ.c₂
  have n2 := p.nat (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) cP cC h hp (PiecePreimageIdentityAction.pre_le s₁ γ.c₂) (PiecePreimageIdentityAction.pre_le s₂ γ.c₂)
    (PiecePreimageIdentityAction.pre_le s₃ γ.c₂) hC hP hcP hcC
  have n3 := p.nat (psi Λ γ.c₁ γ.d₁ γ.w₁) (cn Λ A' s₃' s₁') cC h' hp ad₁ ad₂ ad₃ hC hA' (isDist_lo_lo_cn p A' hA' h') hcC
  rw [aa1, ← n2, ← aa2, hw1, aa2, n3, aa1]
theorem trace_act_connecting_compat (p : PieceCalculus Λ) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (hA : Bdd (A.Ψ Λ)) (hP : Bdd (γ.PP Λ))
    {s₁ s₂ s₃ : TruncationPiece A.M} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (cP : DerivedArrowOver (𝟙 A.M) 1 (s₁.ob (γ.PP Λ)) (s₃.ob (γ.PP Λ)))
    (hcP : IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id (γ.PP Λ))) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id (γ.PP Λ))) cP)
    (b : ℤ) (w : EtaleHypercohomology (s₃.ob (γ.PP Λ)) b) (z : HS Λ A s₃ b) (hw2 : (TruncationPiece.lo s₃ s₃ (γ.tr Λ)).act w b = z) :
    (TruncationPiece.lo s₁ s₁ (γ.tr Λ)).act (cP.act w (b + 1)) (b + 1) = (cn Λ A s₃ s₁).act z (b + 1) := by
  have n1 := p.nat (γ.tr Λ) cP (cn Λ A s₃ s₁) h h (PiecePreimageIdentityAction.le_refl s₁) (PiecePreimageIdentityAction.le_refl s₂) (PiecePreimageIdentityAction.le_refl s₃) hA hP
    hcP (isDist_lo_lo_cn p A hA h)
  rw [aa1, ← n1, ← aa2, hw2]
end OperatorConnectingMap
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DiagonalCorrespondence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem model_isSeparated (A : IntegralModel₂ O K) : IsSeparated A.f := by
  have : IsSeparated (A.f ≫ terminal.from (Sp O)) := by rw [terminal.comp_from]; infer_instance
  exact IsSeparated.of_comp A.f (terminal.from _)
def dg (A : IntegralModel₂ O K) : WeightedCorrespondence A A where
  C := A
  c₁ := 𝟙 _
  c₂ := 𝟙 _
  o₁ := Category.id_comp _
  o₂ := Category.id_comp _
  cl := by have := model_isSeparated A; exact (inferInstance : IsClosedImmersion (pullback.diagonal A.f))
  d₁ := 𝟙 _
  d₂ := 𝟙 _
  w₁ := by simp
  w₂ := by simp
  E := A.G
  e := 𝟙 _
  w := LocallyConstant.const _ 1
omit [Trait O K] in
theorem map_id {A : IntegralModel₂ O K} (y : A.Pt) (h : 𝟙 A.M ≫ A.f = A.f) : y.map (𝟙 _) h = y := Subtype.ext (Category.comp_id _)
theorem dg_rel_iff_eq (A : IntegralModel₂ O K) (y' y : A.Pt) : (dg A).Rel y' y ↔ y' = y := by
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [← h1, ← h2]; rfl
  · rintro rfl; exact ⟨y', map_id _ _, map_id _ _⟩
theorem dg_wt_eq_one (A : IntegralModel₂ O K) (z : (dg A).C.Pt) : (dg A).wt z = 1 := by
  unfold WeightedCorrespondence.wt
  rw [finsum_eq_single _ (⟨z.gen, Category.comp_id _⟩ : {x : Sp K ⟶ (dg A).E // x ≫ (dg A).e = z.gen})]
  · rfl
  · intro x hx
    exact absurd (Subtype.ext ((Category.comp_id _).symm.trans x.2)) hx
theorem dg_hk_eq_id (A : IntegralModel₂ O K) : (dg A).hk = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro y n
  simp only [WeightedCorrespondence.hk, Finsupp.linearCombination_single, LinearMap.id_apply]
  rw [finsum_eq_single _ (⟨y, map_id y _⟩ : {z : (dg A).C.Pt // z.map (dg A).c₂ (dg A).o₂ = y})]
  · rw [Finsupp.smul_single]
    congr 1
    exact (congrArg (n • ·) (dg_wt_eq_one A y)).trans (mul_one n)
  · intro z hz
    exact absurd (Subtype.ext ((map_id _ _).symm.trans z.2)) hz
theorem diagonal_admissible_iff_le (A : IntegralModel₂ O K) (s' s : TruncationPiece A.M) : (dg A).Adm s' s ↔ s.TruncationPieceLeOver (𝟙 _) s' := by
  show (s.pre (𝟙 _)).TruncationPieceLeOver (𝟙 _) s' ↔ _
  rw [PiecePreimageIdentityAction.pre_id]
end DiagonalCorrespondence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing DiagonalCorrespondence
namespace DiagonalZigzagPresentation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def zd (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) : CorrespondenceZigzag (A.Ψ Λ) (A.Ψ Λ) where
  C := A.M
  a₁ := 𝟙 _
  a₂ := 𝟙 _
  pbc := universalPushforwardBaseChange_integral _
  Q := A.Ψ Λ
  bdd := hb
  α := DerivedArrowOver.id _
  P := A.Ψ Λ
  φ := DerivedArrowOver.id _
  hφ := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.id_isCartesianOfDegree _)
  τ := DerivedArrowOver.id _
omit [Trait O K] in
theorem cid {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ X} {L : D Λ Y} {M : D Λ Z} (α : DerivedArrowOver f 0 J L) (ψ : DerivedArrowOver g 0 L M)
    {fg efg : X ⟶ Z} (h : f ≫ g = fg) (h' : fg ≫ 𝟙 Z = efg) (h'' : f ≫ g = efg) :
    (α.comp ψ fg 0 h).comp (DerivedArrowOver.id M) efg 0 h' = α.comp ψ efg 0 h'' := by
  rw [DerivedArrowOver.comp_assoc α ψ (DerivedArrowOver.id M) (a := 0) (b := 0) (c := 0) h (Category.comp_id g) h' rfl rfl rfl, DerivedArrowOver.comp_id]
omit [Trait O K] in
theorem comp_comp_id_eq_comp {E Y Z : SmallScheme₂} {f : E ⟶ Y} {g : Y ⟶ Z} {L : D Λ Y} {M : D Λ Z} (w : EtaleHypercohomology (done Λ E) 0) (hw : w = DerivedArrowOver.id _)
    (α : DerivedArrowOver f 0 (done Λ E) L) (ψ : DerivedArrowOver g 0 L M) {fg efg : E ⟶ Z} (h : f ≫ g = fg) (h0 : 𝟙 E ≫ fg = fg)
    (h' : fg ≫ 𝟙 Z = efg) (h'' : f ≫ g = efg) :
    (w.comp (α.comp ψ fg 0 h) fg 0 h0).comp (DerivedArrowOver.id M) efg 0 h' = α.comp ψ efg 0 h'' := by
  subst hw; rw [DerivedArrowOver.id_comp]; exact cid α ψ h h' h''
theorem dg_wcl_eq_id (A : IntegralModel₂ O K) : (dg A).weightClass Λ = DerivedArrowOver.id (done Λ (dg A).E) := by
  unfold WeightedCorrespondence.weightClass
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [lcEquiv_id]
  show ((1 : ℤ) : Λ) = 1
  exact Int.cast_one
theorem zd_pres (t : TraceProperties Λ) (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) : (zd A hb).Pres (dg A) := by
  have : IsIso ((dg A).e ≫ (dg A).d₂) := by show IsIso (𝟙 A.G ≫ 𝟙 A.G); infer_instance
  have hpush : (DerivedArrowOver.u (Λ := Λ) ((dg A).e ≫ (dg A).d₂)).IsPush :=
    (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)
  refine ⟨rfl, ((dg A).e ≫ (dg A).d₁) ≫ A.g, Category.comp_id _, Category.comp_id _,
    (DerivedArrowOver.u ((dg A).e ≫ (dg A).d₁)).comp (A.φΨ Λ) _ 0 rfl, done Λ A.G, DerivedArrowOver.u ((dg A).e ≫ (dg A).d₂), DerivedArrowOver.id _, A.φΨ Λ,
    ?_, hpush, (t.2.2.2 ((dg A).e ≫ (dg A).d₂) (DerivedArrowOver.u _) (DerivedArrowOver.id _) hpush).2 (DerivedArrowOver.comp_id _), ?_, ?_⟩
  · exact cid _ _ _ _ _
  · exact (comp_comp_id_eq_comp _ (dg_wcl_eq_id A) _ _ _ _ _ _).symm
  · exact (DerivedArrowOver.comp_id (A.φΨ Λ)).trans (DerivedArrowOver.id_comp (A.φΨ Λ)).symm
end DiagonalZigzagPresentation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing DiagonalCorrespondence DiagonalZigzagPresentation
namespace DiagonalZigzagOperator
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem zd_isOp (p : PieceCalculus Λ) (A : IntegralModel₂ O K) (hb : Bdd (A.Ψ Λ)) (s' s : TruncationPiece A.M) (b : ℤ) (y : HS Λ A s' b)
    (z : HS Λ A s b) : (zd A hb).IsOp s' s b y z ↔ z = dgo Λ A s' s b y := by
  show (∃ w : EtaleHypercohomology (s.ob (A.Ψ Λ)) b, (TruncationPiece.lo (s.pre (𝟙 A.M)) s (DerivedArrowOver.id (A.Ψ Λ))).act w b =
    (TruncationPiece.lo (s.pre (𝟙 A.M)) s' (DerivedArrowOver.id (A.Ψ Λ))).act y b ∧ (TruncationPiece.lo s s (DerivedArrowOver.id (A.Ψ Λ))).act w b = z) ↔ _
  rw [PiecePreimageIdentityAction.pre_id, p.id s hb]
  simp only [PiecePreimageIdentityAction.id_act]
  constructor
  · rintro ⟨w, h1, h2⟩; rw [← h2, h1]; rfl
  · intro h; exact ⟨z, by rw [h]; rfl, rfl⟩
theorem diagonal_correspondence_operator (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (t : TraceProperties Λ) (o : ZigzagOperatorOfProperBaseChange Λ l) : ForallTraits l fun O K _ _ _ _ =>
    ∀ A : IntegralModel₂ O K, ∃ δ : WeightedCorrespondence A A, (∀ y' y, δ.Rel y' y ↔ y' = y) ∧ δ.hk = LinearMap.id ∧
    ∀ s' s, (δ.Adm s' s ↔ s.TruncationPieceLeOver (𝟙 _) s') ∧ (s.TruncationPieceLeOver (𝟙 _) s' → ∀ b, δ.op Λ s' s b = dgo Λ A s' s b) := by
  intro O K _ _ _ _ _ hl hL A
  have hb : Bdd (A.Ψ Λ) := ⟨0, ((a O K hl hL).1 A).2.2.1⟩
  refine ⟨dg A, dg_rel_iff_eq A, dg_hk_eq_id A, fun s' s => ⟨diagonal_admissible_iff_le A s' s, fun hs b => ?_⟩⟩
  have had : (dg A).Adm s' s := (diagonal_admissible_iff_le A s' s).2 hs
  refine LinearMap.ext fun y => ?_
  exact ((o O K hl hL A A (dg A) (zd A hb) (universalPushforwardBaseChange_integral (𝟙 A.M)) (zd_pres t A hb) s' s had had b y _).1
    ((zd_isOp p A hb s' s b y _).2 rfl)).symm
end DiagonalZigzagOperator
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing OperatorTriangleExactness OperatorChangeOfPieces OperatorConnectingMap
variable {Λ : Type} [CommRing Λ] {l : ℕ}
namespace ConnectingMapEvaluation
theorem del_apply {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M)
    (b : ℤ) (y : HS Λ A s₃ b) : del Λ A s₃ s₁ b y = (cn Λ A s₃ s₁).act y (b + 1) := rfl
end ConnectingMapEvaluation
open ConnectingMapEvaluation
theorem operatorDiagonal_of_zigzagOperator (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (t : TraceProperties Λ) (d : OpDefP Λ l) (o : ZigzagOperatorOfProperBaseChange Λ l) : OperatorDiagonal Λ l := by
  intro O K _ _ _ _ _ hl hL
  refine ⟨DiagonalZigzagOperator.diagonal_correspondence_operator p a t o O K hl hL, cl2 p a d O K hl hL, fun A => del Λ A,
    fun A s₁ s₂ s₃ h b => exact3 p A (bounded_nearbyCycles a hl hL A) h b, ?_⟩
  intro A' A γ hPB s₁' s₂' s₃' s₁ s₂ s₃ h' h ad₁ ad₂ ad₃ b
  have hpc := γ.properBaseChange_leg₂ hPB
  have hC := bounded_nearbyCycles a hl hL γ.C
  have hA := bounded_nearbyCycles a hl hL A
  have hA' := bounded_nearbyCycles a hl hL A'
  have hP := bdd_pushforward_nearbyCycles γ hC
  have hop := (d O K hl hL A' A γ hpc).2.2.2
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, hw1, hw2⟩ := (hop s₃' s₃ ad₃ b y (γ.op Λ s₃' s₃ b y)).2 rfl
  obtain ⟨cP, hcP⟩ := p.tri h hP
  obtain ⟨cC, hcC⟩ := p.tri (PiecePreimageIdentityAction.truncationPiece_triple_pre h γ.c₂) hC
  rw [LinearMap.comp_apply, LinearMap.comp_apply, del_apply, del_apply]
  exact (hop s₁' s₁ ad₁ (b + 1) ((cn Λ A' s₃' s₁').act y (b + 1)) ((cn Λ A s₃ s₁).act (γ.op Λ s₃' s₃ b y) (b + 1))).1
    ⟨cP.act w (b + 1), push_act_connecting_compat p γ hC hA' hP h' h ad₁ ad₂ ad₃ cP hcP cC hcC b y w hw1, trace_act_connecting_compat p γ hA hP h cP hcP b w _ hw2⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def SuppOp : Prop := ∀ (X : SmallScheme₂) (P : D Λ X), P.IsGE 0 → P.IsLE 0 → ∀ τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P, ∃ S : X.Opens,
  (∀ y : GPt X, y.pt ∈ S ↔ (DerivedArrowOver.u y.x).comp τ y.x 0 ≠ 0) ∧
  ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ X), Disjoint (Set.range v) (S : Set X) → (DerivedArrowOver.u v).comp τ v 0 = 0
def ClosureIsModel : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (S : A.M.Opens), (S : Set A.M) ⊆ Set.range A.g →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ closure (S : Set A.M) → ∃ y : A.Pt, y.red = x ∧ (specMapOfRingHom₂ (algebraMap O K) ≫ y.1) (closedPoint K) ∈ S
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace FieldPointLifting
theorem lift_fld {k : Type} [Field k] {X Z : SmallScheme₂} (i : Z ⟶ X) [IsClosedImmersion i] (x : Sp k ⟶ X)
    (h : x (closedPoint k) ∈ Set.range i) : ∃ z : Sp k ⟶ Z, z ≫ i = x := by
  have hs : Surjective (pullback.snd i x) := ⟨fun p => by
    obtain rfl : p = closedPoint k := Subsingleton.elim _ _
    have : closedPoint k ∈ Set.range (pullback.snd i x) := by
      rw [Scheme.Pullback.range_snd]; exact h
    exact this⟩
  have : IsIso (pullback.snd i x) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd i x) ≫ pullback.fst i x, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def sub (A : IntegralModel₂ O K) {Z : SmallScheme₂} (i : Z ⟶ A.M) [IsClosedImmersion i] (h : Dense (i ⁻¹' Set.range A.g)) : IntegralModel₂ O K where
  M := Z
  f := i ≫ A.f
  qs := ⟨QuasiCompact.compactSpace_of_compactSpace i, ⟨by
    rw [← terminal.comp_from i]
    have := (IsQuasiCompactSeparated.sep (X := A.M)).isSeparated_terminal_from
    infer_instance⟩⟩
  G := pullback i A.g
  g := pullback.fst i A.g
  fG := pullback.snd i A.g ≫ A.fG
  sq := by
    have := (IsPullback.of_hasPullback i A.g).paste_vert A.sq
    exact this
  dense := by rw [Scheme.Pullback.range_fst]; exact h
end FieldPointLifting
theorem closMdl {Λ : Type} [CommRing Λ] {l : ℕ} (a : ModelBasicProperties Λ l) : ClosureIsModel l := by
  intro O K _ _ _ _ _ hl hL A S hS x hx
  have hN := ((a O K hl hL).1 A).1
  have hq : QuasiCompact S.ι := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact (S : Set A.M))
    have := (IsQuasiCompactSeparated.sep (X := A.M)).isSeparated_terminal_from
    have : QuasiCompact (S.ι ≫ terminal.from A.M) := by rw [terminal.comp_from]; infer_instance
    exact .of_comp S.ι (terminal.from A.M)
  have hd : Dense (Set.range S.ι.toImage) := S.ι.toImage.denseRange
  have hsub : Set.range S.ι.toImage ⊆ S.ι.imageι ⁻¹' (S : Set A.M) := by
    rintro _ ⟨p, rfl⟩
    have : S.ι.imageι (S.ι.toImage p) = S.ι p := by rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    rw [Set.mem_preimage, this]; exact p.2
  have hcl : closure (S : Set A.M) ⊆ Set.range S.ι.imageι := by
    refine closure_minimal (fun p hp => ⟨S.ι.toImage ⟨p, hp⟩, ?_⟩) S.ι.imageι.isClosedEmbedding.isClosed_range
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f : (S : SmallScheme₂) ⟶ A.M => f ⟨p, hp⟩) S.ι.toImage_imageι)
  let B := FieldPointLifting.sub A S.ι.imageι (hd.mono (hsub.trans (Set.preimage_mono hS)))
  obtain ⟨z, hz⟩ := FieldPointLifting.lift_fld S.ι.imageι x.1 (hcl hx)
  obtain ⟨y, hy, hy'⟩ := hL B ⟨z, by show z ≫ S.ι.imageι ≫ A.f = _; rw [← Category.assoc, hz, x.2]⟩
    (S.ι.imageι ⁻¹ᵁ S) (hd.mono hsub)
  refine ⟨y.map S.ι.imageι rfl, Subtype.ext ?_, ?_⟩
  · have := congrArg Subtype.val hy
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.ι.imageι) this).trans hz)
  · exact hy'
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Opposite
noncomputable section
namespace NearbyCycles
namespace SheafArrowSupport
variable {Λ : Type} [CommRing Λ] {X V : SmallScheme₂}
theorem gen_sh (v : V ⟶ X) (G : Sh Λ X) (F : Sh Λ V) (ψ : DerivedArrowOver v 0 ((singleTerm₂ Λ V).obj F) ((singleTerm₂ Λ X).obj G))
    (H : ∀ (U : X.Etale) (U' : V.Etale) (b : U'.left ⟶ U.left) (h : b ≫ eh U = eh U' ≫ v)
      (φ : DerivedArrowOver b 0 ((derivedEtalePullback Λ (eh U')).obj ((singleTerm₂ Λ V).obj F)) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj G))),
      φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) (eh U' ≫ v) 0 = (DerivedArrowOver.cartesianArrow (eh U') _).comp ψ (eh U' ≫ v) 0 → ∀ c : EtaleHypercohomology _ 0, φ.act c 0 = 0) : ψ = 0 := by
  obtain ⟨a, rfl⟩ := (DerivedArrowOver.ofSh_bij (f := v) (F := F) (G := G)).2 ψ
  have h0 : (etalePullbackPushAdj Λ v).homEquiv _ _ a = 0 := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    obtain ⟨U⟩ := U
    ext s
    obtain ⟨c, rfl⟩ := (etSec G U).surjective s
    have sq := etaleBaseChange_isPullback v U
    obtain ⟨φ, hφ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U) ((singleTerm₂ Λ X).obj G)).bij (etaleBaseChangeFst v U) (eh ((bcE v).obj U) ≫ v) sq.w 0 0 rfl _).2
      ((DerivedArrowOver.cartesianArrow (eh ((bcE v).obj U)) ((singleTerm₂ Λ V).obj F)).comp (DerivedArrowOver.ofSh a) (eh ((bcE v).obj U) ≫ v) 0)
    have e := etSec_arrow a ((bcE v).obj U) U (etaleBaseChangeFst v U) sq.w φ hφ c
    rw [H U _ _ sq.w φ hφ c, map_zero] at e
    have hid : etaleHomMk (V := (bcE v).obj U) (sq.lift (etaleBaseChangeFst v U) (eh ((bcE v).obj U)) sq.w) (sq.lift_snd _ _ _) = 𝟙 _ :=
      e_ext (sq.hom_ext ((sq.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((sq.lift_snd _ _ _).trans (Category.id_comp _).symm))
    rw [hid, op_id, CategoryTheory.Functor.map_id] at e
    exact e.symm
  have : a = 0 := ((etalePullbackPushAdj Λ v).homEquiv _ _).injective (by
    rw [h0, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero])
  subst this
  have := DerivedArrowOver.ofSh_smul (f := v) (0 : Λ) (0 : (pb Λ v).obj G ⟶ F)
  rwa [zero_smul, zero_smul] at this
theorem ex_th {U : SmallScheme₂} (h : U ⟶ X) {P : D Λ X} (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) :
    ∃ θ : DerivedArrowOver (𝟙 U) 0 (done Λ U) ((derivedEtalePullback Λ h).obj P), θ.comp (DerivedArrowOver.cartesianArrow h P) h 0 = (DerivedArrowOver.u h).comp τ h 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree h P).bij (𝟙 U) h (Category.id_comp _) 0 0 rfl _).2 _
def lcv {U : SmallScheme₂} (h : U ⟶ X) {P : D Λ X} (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (c : PullbackHypercohomologyAlong P h 0) : LocallyConstant U Λ :=
  lcEquiv U (ModuleCat.of Λ Λ) ((ex_th h τ).choose.act c 0)
theorem key {U T : SmallScheme₂} (h : U ⟶ X) {P : D Λ X} (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (c : PullbackHypercohomologyAlong P h 0) (b : T ⟶ U) (w : T ⟶ X)
    (hw : b ≫ h = w) (φ : DerivedArrowOver b 0 (done Λ T) ((derivedEtalePullback Λ h).obj P))
    (hφ : φ.comp (DerivedArrowOver.cartesianArrow h P) w 0 = (DerivedArrowOver.u w).comp τ w 0) (t : T) :
    lcEquiv T (ModuleCat.of Λ Λ) (φ.act c 0) t = lcv h τ c (b t) := by
  have e : φ = (DerivedArrowOver.u b).comp (ex_th h τ).choose b 0 := by
    refine ((DerivedArrowOver.cart_isCartesianOfDegree h P).bij b w hw 0 0 rfl _).1 ?_
    simp only
    rw [hφ, DerivedArrowOver.comp_assoc (DerivedArrowOver.u b) _ _ (Category.comp_id _) (Category.id_comp _) hw (add_zero 0) (add_zero 0) (add_zero 0),
      (ex_th h τ).choose_spec,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u b) (DerivedArrowOver.u h) τ hw (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.cst_comp _ hw]
  rw [e, ← DerivedArrowOver.act_act (DerivedArrowOver.u b) _ c (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), lcEquiv_act]
  rfl
theorem supp_sh (F : Sh Λ X) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) ((singleTerm₂ Λ X).obj F)) : ∃ S : X.Opens,
    (∀ y : GPt X, y.pt ∈ S → (DerivedArrowOver.u y.x).comp τ y.x 0 ≠ 0) ∧
    ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ X), Disjoint (Set.range v) (S : Set X) → (DerivedArrowOver.u v).comp τ v 0 = 0 := by
  refine ⟨⟨⋃ (U : X.Etale) (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) 0), eh U '' {u | lcv (eh U) τ c u ≠ 0}, ?_⟩, ?_, ?_⟩
  · refine isOpen_iUnion fun U => isOpen_iUnion fun c => (eh U).isOpenMap _ ?_
    exact (lcv (eh U) τ c).isLocallyConstant {a | a ≠ 0}
  · intro y hy h0
    obtain ⟨U, c, u, hu, e⟩ : ∃ (U : X.Etale) (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) 0) (u : U.left),
        lcv (eh U) τ c u ≠ 0 ∧ eh U u = y.pt := by simpa using hy
    obtain ⟨p, hp⟩ : u ∈ Set.range (pullback.fst (eh U) y.x) := by
      rw [Scheme.Pullback.range_fst]; exact ⟨_, e.symm⟩
    have hz : (DerivedArrowOver.u (pullback.fst (eh U) y.x ≫ eh U)).comp τ (pullback.fst (eh U) y.x ≫ eh U) 0 = 0 := by
      have e1 : (DerivedArrowOver.u (pullback.snd (eh U) y.x)).comp (DerivedArrowOver.u y.x) (pullback.fst (eh U) y.x ≫ eh U) 0
          (pullback.condition (f := eh U) (g := y.x)).symm = (DerivedArrowOver.u (pullback.fst (eh U) y.x ≫ eh U) : DerivedArrowOver _ 0 (done Λ _) _) :=
        DerivedArrowOver.cst_comp _ _
      rw [← e1,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.u _) (DerivedArrowOver.u y.x) τ (pullback.condition (f := eh U) (g := y.x)).symm (Category.comp_id _)
          (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), h0, DerivedArrowOver.comp_zero]
    have := key (eh U) τ c (pullback.fst (eh U) y.x) _ rfl 0 (by rw [hz, DerivedArrowOver.zero_comp]) p
    rw [hp] at this
    apply hu
    rw [← this]
    have z : (0 : DerivedArrowOver (pullback.fst (eh U) y.x) 0 (done Λ _) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj F))).act c 0 = 0 := by
      have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver (pullback.fst (eh U) y.x) 0 (done Λ _) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj F))) c
        (add_zero 0)
      rwa [zero_smul, zero_smul] at this
    rw [z, map_zero]; rfl
  · intro V v hv
    refine gen_sh v F _ _ fun U U' b h φ hφ c => ?_
    obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh U') (done Λ V)).bij (𝟙 _) (eh U') (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.u (eh U'))
    simp only at hε
    have hc : ε.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hε]; exact DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    refine (((DerivedArrowOver.isPush_iff_isCartesianOfDegree ε).2 hc).acyc 0 0 rfl).1 ?_
    simp only
    rw [DerivedArrowOver.act_act ε φ c (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]
    have z : ε.act (0 : EtaleHypercohomology _ 0) 0 = 0 := (ε.actLinearMap 0 0 rfl).map_zero
    rw [z]
    refine (lcEquiv _ (ModuleCat.of Λ Λ)).injective (LocallyConstant.ext fun t => ?_)
    rw [key (eh U) τ c b (eh U' ≫ v) h _ ?_ t, map_zero]
    · by_contra hne
      refine Set.disjoint_left.1 hv ⟨eh U' t, rfl⟩ (Set.mem_iUnion.2 ⟨U, Set.mem_iUnion.2 ⟨c, b t, hne, ?_⟩⟩)
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    · rw [DerivedArrowOver.comp_assoc ε φ _ (Category.id_comp _) h h (add_zero 0) (add_zero 0) (add_zero 0), hφ,
        ← DerivedArrowOver.comp_assoc ε (DerivedArrowOver.cartesianArrow _ _) _ (Category.id_comp _) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0), hε,
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (eh U')) (DerivedArrowOver.u v) τ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
          (add_zero 0), DerivedArrowOver.cst_comp _ rfl]
end SheafArrowSupport
theorem suppOp {Λ : Type} [CommRing Λ] : SuppOp Λ := by
  intro X P h₁ h₂ τ
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P 0
  obtain ⟨S, hS, hS'⟩ := SheafArrowSupport.supp_sh F (τ.comp a (𝟙 X) 0)
  have e : ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ X), (DerivedArrowOver.u v).comp (τ.comp a (𝟙 X) 0) v 0 = 0 ↔ (DerivedArrowOver.u v).comp τ v 0 = 0 := fun V v => by
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.u v) τ a (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0)]
    exact ⟨fun h => (ha.bij v v (Category.comp_id _) 0 0 rfl _).1 (h.trans (DerivedArrowOver.zero_comp _ _ _).symm),
      fun h => by rw [h, DerivedArrowOver.zero_comp]⟩
  refine ⟨S, fun y => ⟨fun h h0 => hS y h ((e _).2 h0), fun h => ?_⟩, fun V v hv => (e v).1 (hS' v hv)⟩
  by_contra hy
  refine h ((e _).1 (hS' _ (Set.disjoint_left.2 ?_)))
  rintro _ ⟨p, rfl⟩
  obtain rfl : p = closedPoint y.Ω := Subsingleton.elim _ _
  exact hy
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceFibreProduct
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
abbrev ModelFibreProduct : SmallScheme₂ := pullback γ'.c₂ γ.c₁
abbrev PresentationFibreProduct : SmallScheme₂ := pullback (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)
def presentationToModelFibreProduct : PresentationFibreProduct γ' γ ⟶ ModelFibreProduct γ' γ :=
  pullback.lift (pullback.fst _ _ ≫ γ'.e ≫ γ'.C.g) (pullback.snd _ _ ≫ γ.e ≫ γ.C.g) (by
    simp only [Category.assoc, ← γ'.w₂, ← γ.w₁]
    simpa only [Category.assoc] using pullback.condition_assoc (f := γ'.e ≫ γ'.d₂) (g := γ.e ≫ γ.d₁) A'.g)
abbrev aOne : ModelFibreProduct γ' γ ⟶ A''.M := pullback.fst _ _ ≫ γ'.c₁
abbrev aTwo : ModelFibreProduct γ' γ ⟶ A.M := pullback.snd _ _ ≫ γ.c₂
abbrev eOne : PresentationFibreProduct γ' γ ⟶ A''.G := pullback.fst _ _ ≫ γ'.e ≫ γ'.d₁
abbrev eTwo : PresentationFibreProduct γ' γ ⟶ A.G := pullback.snd _ _ ≫ γ.e ≫ γ.d₂
def wProd : LocallyConstant (PresentationFibreProduct γ' γ) ℤ :=
  γ'.w.comap (pullback.fst (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)).base.hom *
    γ.w.comap (pullback.snd (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)).base.hom
theorem o_eq : aOne γ' γ ≫ A''.f = aTwo γ' γ ≫ A.f := by
  simp only [Category.assoc, γ'.o₁, γ.o₂, ← γ'.o₂, ← γ.o₁]
  exact pullback.condition_assoc _
theorem w₁_eq : eOne γ' γ ≫ A''.g = presentationToModelFibreProduct γ' γ ≫ aOne γ' γ := by
  simp only [presentationToModelFibreProduct, Category.assoc, γ'.w₁, pullback.lift_fst_assoc]
theorem w₂_eq : eTwo γ' γ ≫ A.g = presentationToModelFibreProduct γ' γ ≫ aTwo γ' γ := by
  simp only [presentationToModelFibreProduct, Category.assoc, γ.w₂, pullback.lift_snd_assoc]
example : IsProper (aOne γ' γ) := inferInstance
example : IsProper (aTwo γ' γ) := inferInstance
example : IsFinite (eOne γ' γ) := inferInstance
example : Etale (eOne γ' γ) := inferInstance
example : IsFinite (eTwo γ' γ) := inferInstance
example : Etale (eTwo γ' γ) := inferInstance
end CorrespondenceFibreProduct
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
namespace ZigzagComposition₂
theorem pre_comp {X Y Z : SmallScheme₂} (q : Z ⟶ Y) (a : Y ⟶ X) (s : TruncationPiece X) : s.pre (q ≫ a) = (s.pre a).pre q := rfl
theorem le_pre {X Y : SmallScheme₂} (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s := fun _ =>
  ⟨id, fun hy _ => ⟨hy, id, id⟩⟩
theorem le_refl {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ =>
  ⟨id, fun hy _ => ⟨hy, id, id⟩⟩
theorem lo_act (p : PieceCalculus Λ) {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (gg : Z ⟶ X) (hg : g ≫ g' = gg) {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K)
    (h₁ : s''.TruncationPieceLeOver g s') (h₂ : s'.TruncationPieceLeOver g' s) (b₁ : Bdd K'') (b₂ : Bdd K') (b₃ : Bdd K) (b : ℤ) (c : EtaleHypercohomology (s.ob K) b) :
    (TruncationPiece.lo s'' s (φ.comp ψ gg 0)).act c b = (TruncationPiece.lo s'' s' φ).act ((TruncationPiece.lo s' s ψ).act c b) b := by
  rw [DerivedArrowOver.act_act _ _ _ hg (zero_add b) (zero_add b) (zero_add 0), p.comp gg hg (add_zero 0) φ ψ h₁ h₂ b₁ b₂ b₃]
theorem zigComp_aux (p : PieceCalculus Λ) {X'' X' X : SmallScheme₂} [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (K'' : D Λ X'') (K' : D Λ X') (K : D Λ X)
    (hK'' : Bdd K'') (hK' : Bdd K') (hK : Bdd K) (ζ' : CorrespondenceZigzag K'' K') (ζ : CorrespondenceZigzag K' K) (ξ : CorrespondenceZigzag K'' K) (q' : ξ.C ⟶ ζ'.C)
    (q : ξ.C ⟶ ζ.C) (h₁ : q' ≫ ζ'.a₁ = ξ.a₁) (h₂ : q ≫ ζ.a₂ = ξ.a₂) (ψ : DerivedArrowOver q' 0 ξ.Q ζ'.Q) (N : D Λ ζ.C)
    (χ : DerivedArrowOver ζ.a₁ 0 N ζ'.P) (φ : DerivedArrowOver q 0 ξ.Q N) (t : DerivedArrowOver (𝟙 ζ.C) 0 ζ.Q N) (φ₂ : DerivedArrowOver ζ.a₂ 0 N ξ.P)
    (t₂ : DerivedArrowOver (𝟙 X) 0 ζ.P ξ.P) (hBC : IsBC φ ζ'.φ ψ χ) (hφ : φ.IsPush) (hψ : ψ.comp ζ'.α ξ.a₁ 0 = ξ.α)
    (ht : t.comp χ ζ.a₁ 0 = ζ.α.comp ζ'.τ ζ.a₁ 0) (hφ₂ : φ.comp φ₂ ξ.a₂ 0 = ξ.φ)
    (ht₂ : ζ.φ.comp t₂ ζ.a₂ 0 = t.comp φ₂ ζ.a₂ 0) (hτ : ζ.τ.comp t₂ (𝟙 X) 0 = ξ.τ)
    (s'' : TruncationPiece X'') (s' : TruncationPiece X') (s : TruncationPiece X) (hA' : ζ'.Adm s'' s') (hA : ζ.Adm s' s) :
    ξ.Adm s'' s ∧ ∀ b x y z, ζ'.IsOp s'' s' b x y → ζ.IsOp s' s b y z → ξ.IsOp s'' s b x z := by
  have sqw : q ≫ ζ.a₁ = q' ≫ ζ'.a₂ := hBC.sq.w.symm
  have e : s.pre ξ.a₂ = (s.pre ζ.a₂).pre q := by rw [← h₂]; rfl
  have hL0 : ((s.pre ζ.a₂).pre q).TruncationPieceLeOver q' (s'.pre ζ'.a₂) := by
    intro y
    have e : ζ'.a₂ (q' y) = ζ.a₁ (q y) := by
      rw [← Scheme.Hom.comp_apply, ← sqw, Scheme.Hom.comp_apply]
    obtain ⟨hF, hY⟩ := hA (q y)
    refine ⟨fun h => ?_, fun hy hn => ?_⟩
    · show ζ'.a₂ (q' y) ∈ s'.F
      rw [e]; exact hF h
    · have hn' : ζ.a₁ (q y) ∉ s'.F := by rw [← e]; exact hn
      obtain ⟨hy1, hy2, hy3⟩ := hY hy hn'
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · show ζ'.a₂ (q' y) ∈ s'.Y
        rw [e]; exact hy1
      · show ζ'.a₂ (q' y) ∈ s'.t.T
        rw [e]; exact hy2 h
      · show ζ'.a₂ (q' y) ∈ s'.t.T'
        rw [e]; exact hy3 h
  have hL1 : (s.pre ξ.a₂).TruncationPieceLeOver q' (s'.pre ζ'.a₂) := by rw [e]; exact hL0
  have hLq : (s.pre ξ.a₂).TruncationPieceLeOver q (s.pre ζ.a₂) := by rw [e]; exact le_pre q _
  have hAd : ξ.Adm s'' s := by
    have := p.le_comp hL1 hA'
    rw [h₁] at this
    exact this
  refine ⟨hAd, fun b x y z ⟨w', hw'1, hw'2⟩ ⟨w, hw1, hw2⟩ => ?_⟩
  have hPζ := ζ.hφ.bdd ζ.bdd
  have hPζ' := ζ'.hφ.bdd ζ'.bdd
  have hN := hφ.bdd ξ.bdd
  have hP := ξ.hφ.bdd ξ.bdd
  have pξ : (TruncationPiece.lo (s.pre ξ.a₂) s ξ.φ).IsPush := p.push s _ ξ.pbc ξ.bdd ξ.hφ
  have pφ : (TruncationPiece.lo (s.pre ξ.a₂) (s.pre ζ.a₂) φ).IsPush := by
    rw [e]; exact p.push (s.pre ζ.a₂) φ (ζ'.pbc.bc hBC.sq) ξ.bdd hφ
  have pζ : (TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).IsPush := p.push s ζ.φ ζ.pbc ζ.bdd ζ.hφ
  obtain ⟨W, hW⟩ := (pξ.acyc b b (zero_add b)).2 ((TruncationPiece.lo (s.pre ξ.a₂) s'' ξ.α).act x b)
  beta_reduce at hW
  have key2 : (TruncationPiece.lo (s.pre ζ.a₂) s φ₂).act W b = (TruncationPiece.lo (s.pre ζ.a₂) s' χ).act w' b := by
    apply (pφ.acyc b b (zero_add b)).1
    show (TruncationPiece.lo (s.pre ξ.a₂) (s.pre ζ.a₂) φ).act ((TruncationPiece.lo (s.pre ζ.a₂) s φ₂).act W b) b =
      (TruncationPiece.lo (s.pre ξ.a₂) (s.pre ζ.a₂) φ).act ((TruncationPiece.lo (s.pre ζ.a₂) s' χ).act w' b) b
    rw [← lo_act p ξ.a₂ h₂ φ φ₂ hLq (le_pre _ _) ξ.bdd hN hP, hφ₂, hW, ← hψ,
      lo_act p ξ.a₁ h₁ ψ ζ'.α hL1 hA' ξ.bdd ζ'.bdd hK'', ← hw'1,
      ← lo_act p _ rfl ψ ζ'.φ hL1 (le_pre _ _) ξ.bdd ζ'.bdd hPζ', ← hBC.w,
      lo_act p _ sqw φ χ hLq hA ξ.bdd hN hPζ']
  have key : (TruncationPiece.lo s s t₂).act W b = w := by
    apply (pζ.acyc b b (zero_add b)).1
    show (TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).act ((TruncationPiece.lo s s t₂).act W b) b = (TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).act w b
    rw [← lo_act p _ (Category.comp_id _) ζ.φ t₂ (le_pre _ _) (le_refl s) ζ.bdd hPζ hP, ht₂,
      lo_act p _ (Category.id_comp _) t φ₂ (le_refl _) (le_pre _ _) ζ.bdd hN hP, key2, hw1, ← hw'2,
      ← lo_act p _ (Category.comp_id _) ζ.α ζ'.τ hA (le_refl s') ζ.bdd hK' hPζ', ← ht,
      lo_act p _ (Category.id_comp _) t χ (le_refl _) hA ζ.bdd hN hPζ']
  refine ⟨W, hW, ?_⟩
  rw [← hτ, lo_act p _ (Category.comp_id _) ζ.τ t₂ (le_refl s) (le_refl s) hK hPζ hP, key, hw2]
end ZigzagComposition₂
theorem zigComp (p : PieceCalculus Λ) : ZigzagComposition Λ := by
  intro X'' X' X _ _ K'' K' K hK'' hK' hK ζ' ζ ξ q' q h₁ h₂ ψ N χ φ t φ₂ t₂ hBC hφ hψ ht hφ₂ ht₂ hτ s'' s' s
  exact ZigzagComposition₂.zigComp_aux p K'' K' K hK'' hK' hK ζ' ζ ξ q' q h₁ h₂ ψ N χ φ t φ₂ t₂ hBC hφ hψ ht hφ₂ ht₂ hτ s'' s' s
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreProductPoints
open IntegralModel₂ MiddleDegreeVanishing CorrespondenceFibreProduct
variable {l : ℕ}
variable {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A)
def pairPoint₂ {x' : Sp K ⟶ γ'.E} {x : Sp K ⟶ γ.E} (h : x' ≫ γ'.e ≫ γ'.d₂ = x ≫ γ.e ≫ γ.d₁) : Sp K ⟶ PresentationFibreProduct γ' γ :=
  pullback.lift x' x h
theorem rel_iff (g : GcPt l) (hl : IsUnit (l : O)) (hL : LiftP O K) (δ : WeightedCorrespondence A'' A) (ε : δ.E ≅ PresentationFibreProduct γ' γ)
    (hd1 : δ.e ≫ δ.d₁ = ε.hom ≫ eOne γ' γ) (hd2 : δ.e ≫ δ.d₂ = ε.hom ≫ eTwo γ' γ) (y'' : A''.Pt) (y : A.Pt) :
    δ.Rel y'' y ↔ ∃ y', γ'.Rel y'' y' ∧ γ.Rel y' y := by
  have gδ := g O K hl hL A'' A δ
  have gγ' := g O K hl hL A'' A' γ'
  have gγ := g O K hl hL A' A γ
  rw [gδ.2.2.2.2.1]
  constructor
  · rintro ⟨x, h1, h2⟩
    rw [hd1] at h1; rw [hd2] at h2
    have h2' : (x ≫ ε.hom ≫ pullback.snd _ _) ≫ γ.e ≫ γ.d₂ = y.gen := by
      simpa only [Category.assoc] using h2
    obtain ⟨y', hy', -⟩ := (gγ.2.2.2.2.2.1 y).2 _ h2'
    refine ⟨y', (gγ'.2.2.2.2.1 _ _).2 ⟨x ≫ ε.hom ≫ pullback.fst _ _, ?_, ?_⟩, (gγ.2.2.2.2.1 _ _).2 ⟨_, hy', h2'⟩⟩
    · simpa only [Category.assoc] using h1
    · rw [← hy']
      have hc := pullback.condition (f := γ'.e ≫ γ'.d₂) (g := γ.e ≫ γ.d₁)
      simp only [Category.assoc] at hc ⊢
      rw [hc]
  · rintro ⟨y', h1, h2⟩
    obtain ⟨x', a1, a2⟩ := (gγ'.2.2.2.2.1 _ _).1 h1
    obtain ⟨x, b1, b2⟩ := (gγ.2.2.2.2.1 _ _).1 h2
    refine ⟨pairPoint₂ γ' γ (a2.trans b1.symm) ≫ ε.inv, ?_, ?_⟩
    · rw [hd1, Category.assoc, Iso.inv_hom_id_assoc, pairPoint₂, pullback.lift_fst_assoc, a1]
    · rw [hd2, Category.assoc, Iso.inv_hom_id_assoc, pairPoint₂, pullback.lift_snd_assoc, b2]
theorem hecke_single_sum_eq_finsum {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (y : A.Pt)
    (fin : {x : Sp K ⟶ γ.E | x ≫ γ.e ≫ γ.d₂ = y.gen}.Finite)
    (uq : ∀ x : Sp K ⟶ γ.E, x ≫ γ.e ≫ γ.d₂ = y.gen → ∃! y' : A'.Pt, x ≫ γ.e ≫ γ.d₁ = y'.gen)
    (hf : ∀ y', γ.hk (Finsupp.single y 1) y' =
      ∑ᶠ x : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen}, γ.w (x.1 (closedPoint K)))
    (c : A'.Pt → ℤ) :
    (γ.hk (Finsupp.single y 1)).sum (fun y' a => a * c y') =
      ∑ᶠ x : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y.gen}, γ.w (x.1 (closedPoint K)) * c (uq x.1 x.2).choose := by
  classical
  set P := {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y.gen}
  haveI : Finite P := fin.to_subtype
  letI : Fintype P := Fintype.ofFinite P
  let yp : P → A'.Pt := fun x => (uq x.1 x.2).choose
  have yp_spec : ∀ x : P, x.1 ≫ γ.e ≫ γ.d₁ = (yp x).gen := fun x => (uq x.1 x.2).choose_spec.1
  have yp_uq : ∀ (x : P) y', x.1 ≫ γ.e ≫ γ.d₁ = y'.gen → y' = yp x := fun x y' h =>
    (uq x.1 x.2).unique h (yp_spec x)
  have hF : ∀ y', γ.hk (Finsupp.single y 1) y' = ∑ x ∈ Finset.univ.filter (fun x : P => yp x = y'), γ.w (x.1 (closedPoint K)) := by
    intro y'
    rw [hf y']
    let e : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen} ≃ {x : P // yp x = y'} :=
      { toFun := fun x => ⟨⟨x.1, x.2.2⟩, (yp_uq ⟨x.1, x.2.2⟩ y' x.2.1).symm⟩
        invFun := fun x => ⟨x.1.1, by rw [yp_spec x.1, x.2], x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← finsum_comp_equiv e.symm]
    rw [finsum_eq_sum_of_fintype, Finset.sum_subtype (Finset.univ.filter fun x : P => yp x = y')
      (p := fun x => yp x = y') (by simp)]
    rfl
  rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image yp) (g := yp) (fun x _ => Finset.mem_image_of_mem yp (Finset.mem_univ x))]
  rw [Finsupp.sum, Finset.sum_subset (s₁ := (γ.hk (Finsupp.single y 1)).support) (s₂ := Finset.univ.image yp)]
  · refine Finset.sum_congr rfl fun y' _ => ?_
    rw [hF y', Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := (Finset.mem_filter.1 hx).2
    simp only [yp] at h
    rw [h]
  · intro y' hy'
    rw [Finsupp.mem_support_iff, hF y'] at hy'
    obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  · intro y' _ hy'
    rw [Finsupp.notMem_support_iff.1 hy', zero_mul]
theorem val_eq (δ : WeightedCorrespondence A'' A) (ε : δ.E ≅ PresentationFibreProduct γ' γ) (hw : ∀ x, δ.w x = wProd γ' γ (ε.hom x)) (x₀ : Sp K ⟶ γ.E)
    (x' : Sp K ⟶ γ'.E) (h : x' ≫ γ'.e ≫ γ'.d₂ = x₀ ≫ γ.e ≫ γ.d₁) (q : Sp K) :
    δ.w ((pairPoint₂ γ' γ h ≫ ε.inv) q) = γ'.w (x' q) * γ.w (x₀ q) := by
  rw [hw, ← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [wProd, pairPoint₂, LocallyConstant.coe_mul, LocallyConstant.coe_comap, Pi.mul_apply, Function.comp_apply]
  have e1 : (pullback.fst (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)).base ((pullback.lift x' x₀ h).base q) = x'.base q := by
    show (pullback.lift x' x₀ h ≫ pullback.fst _ _).base q = x'.base q
    rw [pullback.lift_fst]
  have e2 : (pullback.snd (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)).base ((pullback.lift x' x₀ h).base q) = x₀.base q := by
    show (pullback.lift x' x₀ h ≫ pullback.snd _ _).base q = x₀.base q
    rw [pullback.lift_snd]
  simp only [] at e1 e2 ⊢
  rw [e1, e2]
theorem hk_eq (g : GcPt l) (hl : IsUnit (l : O)) (hL : LiftP O K) (δ : WeightedCorrespondence A'' A) (ε : δ.E ≅ PresentationFibreProduct γ' γ)
    (hd1 : δ.e ≫ δ.d₁ = ε.hom ≫ eOne γ' γ) (hd2 : δ.e ≫ δ.d₂ = ε.hom ≫ eTwo γ' γ) (hw : ∀ x, δ.w x = wProd γ' γ (ε.hom x)) :
    δ.hk = γ'.hk ∘ₗ γ.hk := by
  classical
  have gδ := g O K hl hL A'' A δ
  have gγ' := g O K hl hL A'' A' γ'
  have gγ := g O K hl hL A' A γ
  apply Finsupp.lhom_ext'
  intro y
  apply LinearMap.ext_ring
  ext y''
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have hsum : ∀ F : A'.Pt →₀ ℤ, γ'.hk F y'' = F.sum (fun y' a => a * γ'.hk (Finsupp.single y' 1) y'') := by
    intro F
    conv_lhs => rw [← Finsupp.sum_single F]
    rw [map_finsuppSum, Finsupp.sum_apply]
    refine Finsupp.sum_congr fun y' _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hsum, hecke_single_sum_eq_finsum γ y (gγ.2.2.2.2.2.1 y).1 (gγ.2.2.2.2.2.1 y).2 (fun y' => gγ.2.2.2.2.2.2 y' y) _,
    gδ.2.2.2.2.2.2]
  simp only [gγ'.2.2.2.2.2.2]
  set P := {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₂ = y.gen}
  have uq := (gγ.2.2.2.2.2.1 y).2
  let yp : P → A'.Pt := fun x => (uq x.1 x.2).choose
  have yp_spec : ∀ x : P, x.1 ≫ γ.e ≫ γ.d₁ = (yp x).gen := fun x => (uq x.1 x.2).choose_spec.1
  have : Finite P := (gγ.2.2.2.2.2.1 y).1.to_subtype
  let S' : P → Type := fun x₀ =>
    {x' : Sp K ⟶ γ'.E // x' ≫ γ'.e ≫ γ'.d₁ = y''.gen ∧ x' ≫ γ'.e ≫ γ'.d₂ = (yp x₀).gen}
  have hS : ∀ x₀, Finite (S' x₀) := fun x₀ => by
    have := ((gγ'.2.2.2.2.2.1 (yp x₀)).1.subset (t := {x' : Sp K ⟶ γ'.E |
      x' ≫ γ'.e ≫ γ'.d₁ = y''.gen ∧ x' ≫ γ'.e ≫ γ'.d₂ = (yp x₀).gen}) fun x' h => h.2).to_subtype
    exact this
  let ψ : (Σ x₀ : P, S' x₀) → {x : Sp K ⟶ δ.E // x ≫ δ.e ≫ δ.d₁ = y''.gen ∧ x ≫ δ.e ≫ δ.d₂ = y.gen} :=
    fun s => ⟨pairPoint₂ γ' γ (s.2.2.2.trans (yp_spec s.1).symm) ≫ ε.inv, by
      rw [Category.assoc, hd1, Iso.inv_hom_id_assoc, pairPoint₂, pullback.lift_fst_assoc, s.2.2.1], by
      rw [Category.assoc, hd2, Iso.inv_hom_id_assoc, pairPoint₂, pullback.lift_snd_assoc, s.1.2]⟩
  have ψ_bij : Function.Bijective ψ := by
    constructor
    · rintro ⟨a, a'⟩ ⟨b, b'⟩ hab
      have h := congrArg (fun x => x.1 ≫ ε.hom) hab
      simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id, pairPoint₂] at h
      have h1 := congrArg (· ≫ pullback.snd _ _) h
      have h2 := congrArg (· ≫ pullback.fst _ _) h
      simp only [pullback.lift_fst, pullback.lift_snd] at h1 h2
      have ha : a = b := Subtype.ext h1
      subst ha
      have hb : a' = b' := Subtype.ext h2
      subst hb; rfl
    · rintro ⟨x, h1, h2⟩
      rw [hd1] at h1; rw [hd2] at h2
      have h2' : (x ≫ ε.hom ≫ pullback.snd _ _) ≫ γ.e ≫ γ.d₂ = y.gen := by
        simpa only [Category.assoc] using h2
      let x₀ : P := ⟨_, h2'⟩
      have hc := pullback.condition (f := γ'.e ≫ γ'.d₂) (g := γ.e ≫ γ.d₁)
      refine ⟨⟨x₀, ⟨x ≫ ε.hom ≫ pullback.fst _ _, by simpa only [Category.assoc] using h1, ?_⟩⟩, ?_⟩
      · rw [← yp_spec x₀]
        simp only [Category.assoc] at hc ⊢
        rw [hc]
        rfl
      · apply Subtype.ext
        simp only [ψ, pairPoint₂]
        have e : pullback.lift (x ≫ ε.hom ≫ pullback.fst (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁))
            (x ≫ ε.hom ≫ pullback.snd (γ'.e ≫ γ'.d₂) (γ.e ≫ γ.d₁)) (by simp only [Category.assoc]; rw [hc]) =
            x ≫ ε.hom := pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc]) (by rw [pullback.lift_snd, Category.assoc])
        rw [e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let Φ := Equiv.ofBijective ψ ψ_bij
  rw [← finsum_comp_equiv Φ]
  letI : Fintype P := Fintype.ofFinite P
  letI : ∀ x₀, Fintype (S' x₀) := fun x₀ => @Fintype.ofFinite _ (hS x₀)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [@finsum_eq_sum_of_fintype _ _ _ (@Fintype.ofFinite _ (hS x₀)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [mul_comm]
  exact val_eq γ' γ δ ε hw x₀.1 x'.1 _ _
end FibreProductPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace OperatorLinearity
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def zg {A' A : IntegralModel₂ O K} (δ : WeightedCorrespondence A' A) (hpc : UniversalPushforwardBaseChange Λ δ.c₂) (hC : Bdd (δ.C.Ψ Λ)) (τ : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (δ.PP Λ)) :
    CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ) where
  C := δ.C.M
  a₁ := δ.c₁
  a₂ := δ.c₂
  pbc := hpc
  Q := δ.C.Ψ Λ
  bdd := hC
  α := psi Λ δ.c₁ δ.d₁ δ.w₁
  P := δ.PP Λ
  φ := derivedPushArrow δ.c₂ (δ.C.Ψ Λ)
  hφ := derivedPushArrow_push δ.c₂ hC
  τ := τ
theorem lin_op (p : PieceCalculus Λ) (d : OpDefP Λ l) (o : ZigzagOperatorOfProperBaseChange Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A)
    (hpγ : UniversalPushforwardBaseChange Λ γ.c₂) (hpγ' : UniversalPushforwardBaseChange Λ γ'.c₂) (hpδ : UniversalPushforwardBaseChange Λ δ.c₂) (hC : Bdd (δ.C.Ψ Λ)) (hA : Bdd (A.Ψ Λ))
    (hP : Bdd (δ.PP Λ)) (τ₁ τ₂ : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (δ.PP Λ)) (h₁ : (zg δ hpδ hC τ₁).Pres γ)
    (h₂ : (zg δ hpδ hC τ₂).Pres γ') (a a' : ℤ) (htr : δ.tr Λ = (a : Λ) • τ₁ + (a' : Λ) • τ₂)
    (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (had : δ.Adm s' s) (hg : γ.Adm s' s) (hg' : γ'.Adm s' s) (b : ℤ) :
    δ.op Λ s' s b = a • γ.op Λ s' s b + a' • γ'.op Λ s' s b := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, hw1, hw2⟩ := ((d O K hl hL A' A δ hpδ).2.2.2 s' s had b y (δ.op Λ s' s b y)).2 rfl
  have e₁ := (o O K hl hL A' A γ (zg δ hpδ hC τ₁) hpγ h₁ s' s hg had b y ((TruncationPiece.lo s s τ₁).act w b)).1 ⟨w, hw1, rfl⟩
  have e₂ := (o O K hl hL A' A γ' (zg δ hpδ hC τ₂) hpγ' h₂ s' s hg' had b y ((TruncationPiece.lo s s τ₂).act w b)).1 ⟨w, hw1, rfl⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ← e₁, ← e₂, ← hw2, htr,
    p.lin _ _ _ _ (PiecePreimageIdentityAction.le_refl s) hA hP, DerivedArrowOver.add_act, DerivedArrowOver.smul_act, DerivedArrowOver.smul_act, Int.cast_smul_eq_zsmul,
    Int.cast_smul_eq_zsmul]
end OperatorLinearity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ZigzagTracePresentation
variable {Λ : Type} [CommRing Λ] {l : ℕ}
variable (Λ) in
def cls {E : SmallScheme₂} (w : LocallyConstant E ℤ) : EtaleHypercohomology (done Λ E) 0 :=
  (lcEquiv E (ModuleCat.of Λ Λ)).symm (w.map (Int.cast : ℤ → Λ))
theorem cls_res {C E : SmallScheme₂} (i : C ⟶ E) (w : LocallyConstant E ℤ) (w₁ : LocallyConstant C ℤ) (a : ℤ)
    (hw : ∀ x, w (i x) = a * w₁ x) :
    (DerivedArrowOver.u i).comp (cls Λ w) i 0 = ((a : Λ) • cls Λ w₁).comp (DerivedArrowOver.u i) i 0 := by
  rw [← DerivedArrowOver.act_comp_u (DerivedArrowOver.u i) (cls Λ w) (by omega : (0 : ℤ) + 0 = 0)]
  congr 1
  apply (lcEquiv C (ModuleCat.of Λ Λ)).injective
  ext x
  rw [lcEquiv_act, map_smul]
  simp only [cls, LinearEquiv.apply_symm_apply, LocallyConstant.map_apply, LocallyConstant.coe_smul, Pi.smul_apply,
    Function.comp_apply, hw, Int.cast_mul, smul_eq_mul]
theorem u_congr {X Y Z : SmallScheme₂} {f f' : X ⟶ Y} (h : f = f') {g : Y ⟶ Z} {M : D Λ Z} (ψ : DerivedArrowOver g 0 (done Λ Y) M) {fg : X ⟶ Z}
    (h₁ : f ≫ g = fg) (h₂ : f' ≫ g = fg) : (DerivedArrowOver.u f).comp ψ fg 0 h₁ = (DerivedArrowOver.u f').comp ψ fg 0 h₂ := by
  subst h; rfl
theorem alpha_eq {E G₁ M₁ M G : SmallScheme₂} (j : E ⟶ G₁) (g₁ : G₁ ⟶ M₁) (c : M₁ ⟶ M) (d : G₁ ⟶ G) (g : G ⟶ M)
    {Ψ₁ : D Λ M₁} {Ψ : D Λ M} (Φ₁ : DerivedArrowOver g₁ 0 (done Λ G₁) Ψ₁) (Φ : DerivedArrowOver g 0 (done Λ G) Ψ) (ps : DerivedArrowOver c 0 Ψ₁ Ψ)
    (hw : d ≫ g = g₁ ≫ c) (hps : Φ₁.comp ps (g₁ ≫ c) 0 = (DerivedArrowOver.u d).comp Φ (g₁ ≫ c) 0 hw) (e' : E ⟶ G)
    (hj : j ≫ d = e') (h₁ : (j ≫ g₁) ≫ c = e' ≫ g) :
    ((DerivedArrowOver.u j).comp Φ₁ (j ≫ g₁) 0 rfl).comp ps ((j ≫ g₁) ≫ c) 0 = (DerivedArrowOver.u e').comp Φ ((j ≫ g₁) ≫ c) 0 h₁.symm := by
  rw [DerivedArrowOver.comp_assoc _ _ _ (a := 0) (b := 0) (c := 0) rfl rfl rfl rfl rfl rfl, hps,
    ← DerivedArrowOver.comp_assoc _ _ _ (a := 0) (b := 0) (c := 0) rfl hw (by rw [Category.assoc, hw, Category.assoc]) rfl rfl rfl, DerivedArrowOver.cst_comp]
  exact u_congr hj _ _ _
theorem pres_ex (md : ModelBasicProperties Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ δ : WeightedCorrespondence A' A) (hpδ : UniversalPushforwardBaseChange Λ δ.c₂)
    (hC : Bdd (δ.C.Ψ Λ)) (j : γ.E ⟶ δ.C.G) (hj₁ : j ≫ δ.d₁ = γ.e ≫ γ.d₁)
    (P : D Λ A.G) (φ : DerivedArrowOver (γ.e ≫ γ.d₂) 0 (done Λ γ.E) P) (hφ : φ.IsPush) (τE : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P)
    (hτ : IsTr φ τE) (h₂ : (j ≫ δ.C.g) ≫ δ.c₂ = (γ.e ≫ γ.d₂) ≫ A.g) :
    ∃ (η : DerivedArrowOver A.g 0 P (δ.PP Λ)) (τ : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (δ.PP Λ)),
      φ.comp η ((j ≫ δ.C.g) ≫ δ.c₂) 0 h₂.symm = ((γ.weightClass Λ).comp ((DerivedArrowOver.u j).comp (δ.C.φΨ Λ) (j ≫ δ.C.g) 0 rfl)
        (j ≫ δ.C.g) 0).comp (derivedPushArrow δ.c₂ (δ.C.Ψ Λ)) ((j ≫ δ.C.g) ≫ δ.c₂) 0 ∧
      (A.φΨ Λ).comp τ A.g 0 = τE.comp η A.g 0 ∧ (OperatorLinearity.zg δ hpδ hC τ).Pres γ := by
  have h₁ : (j ≫ δ.C.g) ≫ δ.c₁ = (γ.e ≫ γ.d₁) ≫ A'.g := by
    rw [Category.assoc, ← δ.w₁, ← Category.assoc, hj₁]
  obtain ⟨η, hη⟩ := (hφ.bij A.g ((j ≫ δ.C.g) ≫ δ.c₂) h₂.symm 0 0 rfl (δ.PP Λ)).2
    (((γ.weightClass Λ).comp ((DerivedArrowOver.u j).comp (δ.C.φΨ Λ) (j ≫ δ.C.g) 0 rfl) (j ≫ δ.C.g) 0).comp (derivedPushArrow δ.c₂ (δ.C.Ψ Λ))
      ((j ≫ δ.C.g) ≫ δ.c₂) 0)
  have hA := ((md O K hl hL).1 A).2.2.2.1
  obtain ⟨τ, hτ'⟩ := (hA.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 rfl (δ.PP Λ)).2 (τE.comp η A.g 0)
  refine ⟨η, τ, hη, hτ', δ.o₁.trans δ.o₂.symm, j ≫ δ.C.g, h₁, h₂, (DerivedArrowOver.u j).comp (δ.C.φΨ Λ) (j ≫ δ.C.g) 0 rfl,
    P, φ, τE, η, ?_, hφ, hτ, hη, hτ'⟩
  exact alpha_eq j δ.C.g δ.c₁ δ.d₁ A'.g (δ.C.φΨ Λ) (A'.φΨ Λ) (psi Λ δ.c₁ δ.d₁ δ.w₁) δ.w₁
    ((md O K hl hL).2.1 δ.C A' δ.c₁ δ.d₁ δ.w₁).1 _ hj₁ h₁
theorem tr3 (t : TraceProperties Λ) {C₁ C₂ C X : SmallScheme₂} (i₁ : C₁ ⟶ C) (i₂ : C₂ ⟶ C) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (c : C ⟶ X) [IsFinite c] [Etale c] {c₁ : C₁ ⟶ X} {c₂ : C₂ ⟶ X} (e₁ : i₁ ≫ c = c₁) (e₂ : i₂ ≫ c = c₂)
    {P₁ P₂ P : D Λ X} (φ₁ : DerivedArrowOver c₁ 0 (done Λ C₁) P₁) (φ₂ : DerivedArrowOver c₂ 0 (done Λ C₂) P₂) (φ : DerivedArrowOver c 0 (done Λ C) P)
    (τ₁ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₁) (τ₂ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₂) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (r₁ : DerivedArrowOver (𝟙 X) 0 P₁ P) (r₂ : DerivedArrowOver (𝟙 X) 0 P₂ P) (hc : IsCompl (Set.range i₁) (Set.range i₂))
    (p₁ : φ₁.IsPush) (p₂ : φ₂.IsPush) (p : φ.IsPush) (t₁ : IsTr φ₁ τ₁) (t₂ : IsTr φ₂ τ₂) (t₀ : IsTr φ τ)
    (hr₁ : φ₁.comp r₁ c₁ 0 = (DerivedArrowOver.u i₁).comp φ c₁ 0 e₁) (hr₂ : φ₂.comp r₂ c₂ 0 = (DerivedArrowOver.u i₂).comp φ c₂ 0 e₂) :
    τ = τ₁.comp r₁ (𝟙 X) 0 + τ₂.comp r₂ (𝟙 X) 0 := by
  subst e₁ e₂
  exact t.2.2.1 i₁ i₂ c φ₁ φ₂ φ τ₁ τ₂ τ r₁ r₂ hc p₁ p₂ p t₁ t₂ t₀ hr₁ hr₂
end ZigzagTracePresentation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace WeightRestrictionComparison
variable {Λ : Type} [CommRing Λ]
theorem key {E₁ E G₁ M₁ G M : SmallScheme₂} (i : E₁ ⟶ E) (e : E ⟶ G₁) (d : G₁ ⟶ G) (g₁ : G₁ ⟶ M₁) (c₂ : M₁ ⟶ M) (g : G ⟶ M)
    (c₁ : E₁ ⟶ G) (hc : i ≫ e ≫ d = c₁) (w₂ : d ≫ g = g₁ ≫ c₂) (h₂ : ((i ≫ e) ≫ g₁) ≫ c₂ = c₁ ≫ g)
    {P₁ P R : D Λ G} {Ψ₁ : D Λ M₁} {Q : D Λ M} (φ₁ : DerivedArrowOver c₁ 0 (done Λ E₁) P₁) (hφ₁ : φ₁.IsPush) (r : DerivedArrowOver (𝟙 G) 0 P₁ P)
    (φ : DerivedArrowOver (e ≫ d) 0 (done Λ E) P) (η : DerivedArrowOver (𝟙 G) 0 P R) (χ : DerivedArrowOver g 0 R Q) (ρd : DerivedArrowOver d 0 (done Λ G₁) R)
    (Φ : DerivedArrowOver g₁ 0 (done Λ G₁) Ψ₁) (ρc : DerivedArrowOver c₂ 0 Ψ₁ Q) (W : EtaleHypercohomology (done Λ E) 0) (W₁ : EtaleHypercohomology (done Λ E₁) 0) (a : Λ)
    (η₁ : DerivedArrowOver g 0 P₁ Q)
    (hr : φ₁.comp r c₁ 0 = (DerivedArrowOver.u i).comp φ c₁ 0 hc)
    (hη : φ.comp η (e ≫ d) 0 = (W.comp (DerivedArrowOver.u e) e 0).comp ρd (e ≫ d) 0)
    (hχ : ρd.comp χ (g₁ ≫ c₂) 0 w₂ = Φ.comp ρc (g₁ ≫ c₂) 0)
    (hW : (DerivedArrowOver.u i).comp W i 0 = (a • W₁).comp (DerivedArrowOver.u i) i 0)
    (hη₁ : φ₁.comp η₁ (((i ≫ e) ≫ g₁) ≫ c₂) 0 h₂.symm =
      (W₁.comp ((DerivedArrowOver.u (i ≫ e)).comp Φ ((i ≫ e) ≫ g₁) 0 rfl) ((i ≫ e) ≫ g₁) 0).comp ρc (((i ≫ e) ≫ g₁) ≫ c₂) 0) :
    r.comp (η.comp χ g 0) g 0 = a • η₁ := by
  apply (hφ₁.bij g (((i ≫ e) ≫ g₁) ≫ c₂) h₂.symm 0 0 rfl Q).1
  dsimp only
  rw [DerivedArrowOver.comp_smul, hη₁,
    ← DerivedArrowOver.comp_assoc φ₁ r _ (a := 0) (b := 0) (c := 0) (Category.comp_id _) (Category.id_comp _) h₂.symm rfl rfl rfl, hr,
    DerivedArrowOver.comp_assoc _ φ _ (a := 0) (b := 0) (c := 0) hc rfl h₂.symm rfl rfl rfl,
    ← DerivedArrowOver.comp_assoc φ η χ (a := 0) (b := 0) (c := 0) (Category.comp_id _) (Category.id_comp _) rfl rfl rfl rfl, hη,
    DerivedArrowOver.comp_assoc _ ρd χ (a := 0) (b := 0) (c := 0) rfl w₂ rfl rfl rfl rfl, hχ,
    ← DerivedArrowOver.comp_assoc _ Φ ρc (a := 0) (b := 0) (c := 0) rfl rfl (by rw [Category.assoc, ← w₂, Category.assoc]) rfl rfl rfl,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) _ ρc (a := 0) (b := 0) (c := 0) (f := e ≫ g₁) (ef := (i ≫ e) ≫ g₁)
      (fg := (e ≫ d) ≫ g) (by simp) (by rw [Category.assoc, ← w₂, Category.assoc]) rfl rfl rfl rfl,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) _ Φ (a := 0) (b := 0) (c := 0) (ef := i ≫ e) rfl rfl rfl rfl rfl rfl,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u i) W (DerivedArrowOver.u e) (a := 0) (b := 0) (c := 0) (ef := i) (fg := e) (Category.comp_id _)
      (Category.id_comp _) rfl rfl rfl rfl, hW,
    DerivedArrowOver.comp_assoc (a • W₁) (DerivedArrowOver.u i) (DerivedArrowOver.u e) (a := 0) (b := 0) (c := 0) (ef := i) (fg := i ≫ e)
      (Category.id_comp _) rfl rfl rfl rfl rfl, DerivedArrowOver.cst_comp,
    DerivedArrowOver.comp_assoc (a • W₁) (DerivedArrowOver.u (i ≫ e)) Φ (a := 0) (b := 0) (c := 0) (ef := i ≫ e) (fg := (i ≫ e) ≫ g₁)
      (Category.id_comp _) rfl rfl rfl rfl rfl,
    DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp]
end WeightRestrictionComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CoproductProperEtale
variable {X Y Z : SmallScheme₂}
theorem desc_eq (f : X ⟶ Z) (g : Y ⟶ Z) : coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 Z) (𝟙 Z) := by
  ext <;> simp
theorem fold_etale (Z : SmallScheme₂) : Etale (coprod.desc (𝟙 Z) (𝟙 Z)) := by
  have : IsZariskiLocalAtSource (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0})
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale) (coprodOpenCover.{_, 0} Z Z) ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · show Etale ((coprod.inl : Z ⟶ Z ⨿ Z) ≫ coprod.desc (𝟙 Z) (𝟙 Z)); rw [coprod.inl_desc]; infer_instance
  · show Etale ((coprod.inr : Z ⟶ Z ⨿ Z) ≫ coprod.desc (𝟙 Z) (𝟙 Z)); rw [coprod.inr_desc]; infer_instance
theorem isProper_coprod_desc₂ (f : X ⟶ Z) (g : Y ⟶ Z) [IsProper f] [IsProper g] : IsProper (coprod.desc f g) := by
  rw [desc_eq]
  have : IsProper (coprod.map f g) := IsZariskiLocalAtTarget.coprodMap (P := @IsProper) f g inferInstance inferInstance
  infer_instance
theorem etale_coprod_desc (f : X ⟶ Z) (g : Y ⟶ Z) [Etale f] [Etale g] : Etale (coprod.desc f g) := by
  rw [desc_eq]
  have : IsZariskiLocalAtTarget (@Etale.{0}) := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{0})
  have : Etale (coprod.map f g) := IsZariskiLocalAtTarget.coprodMap (P := @Etale) f g inferInstance inferInstance
  have := fold_etale Z
  infer_instance
end CoproductProperEtale
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace WeightSumAdmissible
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def weightSum₄ {A' A : IntegralModel₂ O K} (γ γ' : WeightedCorrespondence A' A) (a a' : ℤ) : LocallyConstant (γ.E ⨿ γ'.E : SmallScheme₂) ℤ :=
  LocallyConstant.comap ⟨(coprodMk γ.E γ'.E).symm, (coprodMk γ.E γ'.E).symm.continuous⟩
    ⟨Sum.elim (fun x => a * γ.w x) (fun x => a' * γ'.w x),
      (IsLocallyConstant.iff_continuous _).2 (Continuous.sumElim
        ((IsLocallyConstant.iff_continuous _).1 (γ.w.map (a * ·)).isLocallyConstant)
        ((IsLocallyConstant.iff_continuous _).1 (γ'.w.map (a' * ·)).isLocallyConstant))⟩
theorem wsum_coprod_inl {A' A : IntegralModel₂ O K} (γ γ' : WeightedCorrespondence A' A) (a a' : ℤ) (x : γ.E) :
    weightSum₄ γ γ' a a' ((coprod.inl : γ.E ⟶ (γ.E ⨿ γ'.E : SmallScheme₂)) x) = a * γ.w x := by
  simp [weightSum₄, LocallyConstant.coe_comap_apply, ← coprodMk_inl]
theorem wsum_coprod_inr {A' A : IntegralModel₂ O K} (γ γ' : WeightedCorrespondence A' A) (a a' : ℤ) (x : γ'.E) :
    weightSum₄ γ γ' a a' ((coprod.inr : γ'.E ⟶ (γ.E ⨿ γ'.E : SmallScheme₂)) x) = a' * γ'.w x := by
  simp [weightSum₄, LocallyConstant.coe_comap_apply, ← coprodMk_inr]
theorem ex_delta {l : ℕ} (i : ImgEx l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ γ' : WeightedCorrespondence A' A) (a a' : ℤ) :
    ∃ (δ : WeightedCorrespondence A' A) (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂)),
      δ.e ≫ δ.d₁ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁) ∧
      δ.e ≫ δ.d₂ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂) ∧
      (∀ x, δ.w x = weightSum₄ γ γ' a a' (ε.hom x)) ∧
      ∀ z : δ.C.M, ∃ z' : (γ.C.M ⨿ γ'.C.M : SmallScheme₂), coprod.desc γ.c₁ γ'.c₁ z' = δ.c₁ z ∧
        coprod.desc γ.c₂ γ'.c₂ z' = δ.c₂ z := by
  have := CoproductProperEtale.isProper_coprod_desc₂ γ.c₁ γ'.c₁
  have := CoproductProperEtale.isProper_coprod_desc₂ γ.c₂ γ'.c₂
  have := CoproductProperEtale.etale_coprod_desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁)
  have := CoproductProperEtale.etale_coprod_desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂)
  exact i O K hl hL A' A (coprod.desc γ.c₁ γ'.c₁) (coprod.desc γ.c₂ γ'.c₂)
    (coprod.map (γ.e ≫ γ.C.g) (γ'.e ≫ γ'.C.g)) (coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁))
    (coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂)) (weightSum₄ γ γ' a a')
    (by apply coprod.hom_ext <;> simp [γ.o₁, γ.o₂, γ'.o₁, γ'.o₂])
    (by apply coprod.hom_ext <;> simp [γ.w₁, γ'.w₁])
    (by apply coprod.hom_ext <;> simp [γ.w₂, γ'.w₂])
def IsAdmissiblePair {A' A : IntegralModel₂ O K} (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (x' : A'.M) (x : A.M) : Prop :=
  (x ∈ s.F → x' ∈ s'.F) ∧ (x ∈ s.Y → x' ∉ s'.F → x' ∈ s'.Y ∧ (x ∈ s.t.T → x' ∈ s'.t.T) ∧ (x ∈ s.t.T' → x' ∈ s'.t.T'))
theorem adm_iff {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) :
    γ.Adm s' s ↔ ∀ z, IsAdmissiblePair s' s (γ.c₁ z) (γ.c₂ z) := Iff.rfl
theorem adm_sum {A' A : IntegralModel₂ O K} (δ γ γ' : WeightedCorrespondence A' A) {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (hg : γ.Adm s' s)
    (hg' : γ'.Adm s' s) (himg : ∀ z : δ.C.M, ∃ z' : (γ.C.M ⨿ γ'.C.M : SmallScheme₂), coprod.desc γ.c₁ γ'.c₁ z' = δ.c₁ z ∧
      coprod.desc γ.c₂ γ'.c₂ z' = δ.c₂ z) : δ.Adm s' s := by
  rw [adm_iff] at hg hg' ⊢
  intro z
  obtain ⟨z', h1, h2⟩ := himg z
  rw [← h1, ← h2]
  have hc := (isCompl_range_inl_inr γ.C.M γ'.C.M).sup_eq_top
  have hz : z' ∈ Set.range (coprod.inl : γ.C.M ⟶ (γ.C.M ⨿ γ'.C.M : SmallScheme₂)) ∪
      Set.range (coprod.inr : γ'.C.M ⟶ (γ.C.M ⨿ γ'.C.M : SmallScheme₂)) := by
    have : z' ∈ (⊤ : Set (γ.C.M ⨿ γ'.C.M : SmallScheme₂)) := trivial
    rw [← hc] at this; exact this
  rcases hz with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, coprod.inl_desc, coprod.inl_desc]; exact hg u
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, coprod.inr_desc, coprod.inr_desc]; exact hg' u
end WeightSumAdmissible
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CoproductComplementaryRanges
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem compl_iso {X Y Z : SmallScheme₂} (ε : Z ≅ (X ⨿ Y : SmallScheme₂)) :
    IsCompl (Set.range ((coprod.inl : X ⟶ (X ⨿ Y : SmallScheme₂)) ≫ ε.inv)) (Set.range ((coprod.inr : Y ⟶ (X ⨿ Y : SmallScheme₂)) ≫ ε.inv)) := by
  have hc := isCompl_range_inl_inr X Y
  have hb : Function.Bijective ε.inv.base := by
    refine Function.bijective_iff_has_inverse.2 ⟨ε.hom.base, fun x => ?_, fun x => ?_⟩
    · rw [← Scheme.Hom.comp_apply, ε.inv_hom_id]; rfl
    · rw [← Scheme.Hom.comp_apply, ε.hom_inv_id]; rfl
  have e : ∀ {W : SmallScheme₂} (f : W ⟶ (X ⨿ Y : SmallScheme₂)), Set.range (f ≫ ε.inv) = ε.inv.base '' Set.range f := by
    intro W f; ext x; simp
  rw [e, e]
  constructor
  · rw [Set.disjoint_iff_inter_eq_empty, ← Set.image_inter hb.1, Set.disjoint_iff_inter_eq_empty.1 hc.1, Set.image_empty]
  · rw [codisjoint_iff]
    have h2 : Set.range (coprod.inl : X ⟶ (X ⨿ Y : SmallScheme₂)) ∪ Set.range (coprod.inr : Y ⟶ (X ⨿ Y : SmallScheme₂)) = Set.univ :=
      hc.2.eq_top
    show _ ∪ _ = Set.univ
    rw [← Set.image_union, h2, Set.image_univ_of_surjective hb.2]
end CoproductComplementaryRanges
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CoproductSummand
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem summand (md : ModelBasicProperties Λ l) (d : OpDefP Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ δ : WeightedCorrespondence A' A) (hpγ : UniversalPushforwardBaseChange Λ γ.c₂)
    (hpδ : UniversalPushforwardBaseChange Λ δ.c₂) (hC : Bdd (δ.C.Ψ Λ)) (i : γ.E ⟶ δ.E) (hi₁ : i ≫ δ.e ≫ δ.d₁ = γ.e ≫ γ.d₁)
    (hi₂ : i ≫ δ.e ≫ δ.d₂ = γ.e ≫ γ.d₂) (a : ℤ) (hw : ∀ x, δ.w (i x) = a * γ.w x) {Pδ : D Λ A.G}
    (φδ : DerivedArrowOver (δ.e ≫ δ.d₂) 0 (done Λ δ.E) Pδ) (ηδ : DerivedArrowOver (𝟙 A.G) 0 Pδ (chosenDerivedPush δ.d₂ (done Λ δ.C.G)))
    (χ : DerivedArrowOver A.g 0 (chosenDerivedPush δ.d₂ (done Λ δ.C.G)) (δ.PP Λ))
    (hηδ : φδ.comp ηδ (δ.e ≫ δ.d₂) 0 =
      ((δ.weightClass Λ).comp (DerivedArrowOver.u δ.e) δ.e 0).comp (derivedPushArrow δ.d₂ (done Λ δ.C.G)) (δ.e ≫ δ.d₂) 0)
    (hχ : (derivedPushArrow δ.d₂ (done Λ δ.C.G)).comp χ (δ.C.g ≫ δ.c₂) 0 δ.w₂ =
      (δ.C.φΨ Λ).comp (derivedPushArrow δ.c₂ (δ.C.Ψ Λ)) (δ.C.g ≫ δ.c₂) 0) :
    ∃ (P₁ : D Λ A.G) (φ₁ : DerivedArrowOver (γ.e ≫ γ.d₂) 0 (done Λ γ.E) P₁) (τE₁ : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P₁)
      (r₁ : DerivedArrowOver (𝟙 A.G) 0 P₁ Pδ) (τ₁ : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (δ.PP Λ)) (η₁ : DerivedArrowOver A.g 0 P₁ (δ.PP Λ)),
      φ₁.IsPush ∧ IsTr φ₁ τE₁ ∧ φ₁.comp r₁ (γ.e ≫ γ.d₂) 0 = (DerivedArrowOver.u i).comp φδ (γ.e ≫ γ.d₂) 0 hi₂ ∧
      (OperatorLinearity.zg δ hpδ hC τ₁).Pres γ ∧ (A.φΨ Λ).comp τ₁ A.g 0 = τE₁.comp η₁ A.g 0 ∧
      r₁.comp (ηδ.comp χ A.g 0) A.g 0 = (a : Λ) • η₁ := by
  obtain ⟨P₁, φ₁, τE₁, -, hp₁, ht₁, -, -⟩ := (d O K hl hL A' A γ hpγ).1
  have h₂ : ((i ≫ δ.e) ≫ δ.C.g) ≫ δ.c₂ = (γ.e ≫ γ.d₂) ≫ A.g := by
    rw [← hi₂]; simp [δ.w₂]
  have hj₁ : (i ≫ δ.e) ≫ δ.d₁ = γ.e ≫ γ.d₁ := by rw [Category.assoc]; exact hi₁
  obtain ⟨η₁, τ₁, hη₁, hτ₁, hpres⟩ := ZigzagTracePresentation.pres_ex md hl hL γ δ hpδ hC (i ≫ δ.e) hj₁ P₁ φ₁ hp₁ τE₁ ht₁ h₂
  obtain ⟨r₁, hr₁⟩ := (hp₁.bij (𝟙 A.G) (γ.e ≫ γ.d₂) (Category.comp_id _) 0 0 rfl Pδ).2
    ((DerivedArrowOver.u i).comp φδ (γ.e ≫ γ.d₂) 0 hi₂)
  have hW := ZigzagTracePresentation.cls_res (Λ := Λ) i δ.w γ.w a hw
  refine ⟨P₁, φ₁, τE₁, r₁, τ₁, η₁, hp₁, ht₁, hr₁, hpres, hτ₁, ?_⟩
  exact WeightRestrictionComparison.key i δ.e δ.d₂ δ.C.g δ.c₂ A.g (γ.e ≫ γ.d₂) hi₂ δ.w₂ h₂ φ₁ hp₁ r₁ φδ ηδ χ (derivedPushArrow δ.d₂ _) (δ.C.φΨ Λ)
    (derivedPushArrow δ.c₂ _) (δ.weightClass Λ) (γ.weightClass Λ) (a : Λ) η₁ hr₁ hηδ hχ hW hη₁
end CoproductSummand
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TraceOfDisjointSum
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem tr_sum (md : ModelBasicProperties Λ l) (t : TraceProperties Λ) (d : OpDefP Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (a a' : ℤ)
    (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂)) (he₁ : δ.e ≫ δ.d₁ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁))
    (he₂ : δ.e ≫ δ.d₂ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂))
    (hw : ∀ x, δ.w x = WeightSumAdmissible.weightSum₄ γ γ' a a' (ε.hom x)) (hpγ : UniversalPushforwardBaseChange Λ γ.c₂) (hpγ' : UniversalPushforwardBaseChange Λ γ'.c₂)
    (hpδ : UniversalPushforwardBaseChange Λ δ.c₂) (hC : Bdd (δ.C.Ψ Λ)) :
    ∃ τ₁ τ₂, (OperatorLinearity.zg δ hpδ hC τ₁).Pres γ ∧ (OperatorLinearity.zg δ hpδ hC τ₂).Pres γ' ∧
      δ.tr Λ = (a : Λ) • τ₁ + (a' : Λ) • τ₂ := by
  obtain ⟨⟨Pδ, φδ, τE, ηδ, hpδ', htδ, hηδ, htrG⟩, ⟨χ, -, hχ, htr⟩, -, -⟩ := d O K hl hL A' A δ hpδ
  have hi₁ : (coprod.inl ≫ ε.inv) ≫ δ.e ≫ δ.d₁ = γ.e ≫ γ.d₁ := by
    rw [he₁]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; exact coprod.inl_desc _ _
  have hi₂ : (coprod.inl ≫ ε.inv) ≫ δ.e ≫ δ.d₂ = γ.e ≫ γ.d₂ := by
    rw [he₂]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; exact coprod.inl_desc _ _
  have hi₁' : (coprod.inr ≫ ε.inv) ≫ δ.e ≫ δ.d₁ = γ'.e ≫ γ'.d₁ := by
    rw [he₁]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; exact coprod.inr_desc _ _
  have hi₂' : (coprod.inr ≫ ε.inv) ≫ δ.e ≫ δ.d₂ = γ'.e ≫ γ'.d₂ := by
    rw [he₂]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; exact coprod.inr_desc _ _
  have hw₁ : ∀ x, δ.w ((coprod.inl ≫ ε.inv) x) = a * γ.w x := by
    intro x; rw [hw, ← Scheme.Hom.comp_apply, Category.assoc, ε.inv_hom_id, Category.comp_id, WeightSumAdmissible.wsum_coprod_inl]
  have hw₂ : ∀ x, δ.w ((coprod.inr ≫ ε.inv) x) = a' * γ'.w x := by
    intro x; rw [hw, ← Scheme.Hom.comp_apply, Category.assoc, ε.inv_hom_id, Category.comp_id, WeightSumAdmissible.wsum_coprod_inr]
  obtain ⟨P₁, φ₁, τE₁, r₁, τ₁, η₁, hp₁, ht₁, hr₁, hpres₁, hτ₁, hk₁⟩ :=
    CoproductSummand.summand md d hl hL γ δ hpγ hpδ hC _ hi₁ hi₂ a hw₁ φδ ηδ χ hηδ hχ
  obtain ⟨P₂, φ₂, τE₂, r₂, τ₂, η₂, hp₂, ht₂, hr₂, hpres₂, hτ₂, hk₂⟩ :=
    CoproductSummand.summand md d hl hL γ' δ hpγ' hpδ hC _ hi₁' hi₂' a' hw₂ φδ ηδ χ hηδ hχ
  have hsplit := ZigzagTracePresentation.tr3 t (coprod.inl ≫ ε.inv) (coprod.inr ≫ ε.inv) (δ.e ≫ δ.d₂) hi₂ hi₂' φ₁ φ₂ φδ τE₁ τE₂ τE
    r₁ r₂ (CoproductComplementaryRanges.compl_iso ε) hp₁ hp₂ hpδ' ht₁ ht₂ htδ hr₁ hr₂
  refine ⟨τ₁, τ₂, hpres₁, hpres₂, ?_⟩
  have hA := ((md O K hl hL).1 A).2.2.2.1
  apply (hA.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 rfl (δ.PP Λ)).1
  dsimp only
  rw [htr, htrG, DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_smul, hτ₁, hτ₂,
    DerivedArrowOver.comp_assoc τE ηδ χ (a := 0) (b := 0) (c := 0) (ef := 𝟙 A.G) (fg := A.g) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) rfl rfl rfl, hsplit, DerivedArrowOver.add_comp,
    DerivedArrowOver.comp_assoc τE₁ r₁ (ηδ.comp χ A.g 0) (a := 0) (b := 0) (c := 0) (ef := 𝟙 A.G) (fg := A.g) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) rfl rfl rfl,
    DerivedArrowOver.comp_assoc τE₂ r₂ (ηδ.comp χ A.g 0) (a := 0) (b := 0) (c := 0) (ef := 𝟙 A.G) (fg := A.g) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) rfl rfl rfl, hk₁, hk₂, DerivedArrowOver.comp_smul, DerivedArrowOver.comp_smul]
end TraceOfDisjointSum
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace DisjointSumPoints
theorem field_point_coprod_cases {K : Type} [Field K] {X Y : SmallScheme₂} (x : Sp K ⟶ (X ⨿ Y : SmallScheme₂)) :
    (∃ u, x = u ≫ coprod.inl) ∨ ∃ v, x = v ≫ coprod.inr := by
  have hc := isCompl_range_inl_inr X Y
  have hp : x (closedPoint K) ∈ Set.range (coprod.inl : X ⟶ (X ⨿ Y : SmallScheme₂)) ∪ Set.range (coprod.inr : Y ⟶ (X ⨿ Y : SmallScheme₂)) := by
    have : x (closedPoint K) ∈ (⊤ : Set (X ⨿ Y : SmallScheme₂)) := trivial
    rw [← hc.sup_eq_top] at this; exact this
  have hall : ∀ q : Sp K, q = closedPoint K := fun q => Subsingleton.elim (α := PrimeSpectrum K) _ _
  rcases hp with h | h
  · left
    refine ⟨IsOpenImmersion.lift coprod.inl x ?_, (IsOpenImmersion.lift_fac _ _ _).symm⟩
    rintro _ ⟨q, rfl⟩; rw [hall q]; exact h
  · right
    refine ⟨IsOpenImmersion.lift coprod.inr x ?_, (IsOpenImmersion.lift_fac _ _ _).symm⟩
    rintro _ ⟨q, rfl⟩; rw [hall q]; exact h
variable {l : ℕ}
theorem rel_sum (g : GcPt l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂))
    (he₁ : δ.e ≫ δ.d₁ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁))
    (he₂ : δ.e ≫ δ.d₂ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂)) (y' : A'.Pt) (y : A.Pt) :
    δ.Rel y' y ↔ γ.Rel y' y ∨ γ'.Rel y' y := by
  rw [(g O K hl hL A' A δ).2.2.2.2.1 y' y, (g O K hl hL A' A γ).2.2.2.2.1 y' y, (g O K hl hL A' A γ').2.2.2.2.1 y' y]
  constructor
  · rintro ⟨x, h1, h2⟩
    rcases field_point_coprod_cases (x ≫ ε.hom) with ⟨u, hu⟩ | ⟨v, hv⟩
    · left
      refine ⟨u, ?_, ?_⟩
      · rw [← h1, he₁, ← Category.assoc x, hu, Category.assoc, coprod.inl_desc]
      · rw [← h2, he₂, ← Category.assoc x, hu, Category.assoc, coprod.inl_desc]
    · right
      refine ⟨v, ?_, ?_⟩
      · rw [← h1, he₁, ← Category.assoc x, hv, Category.assoc, coprod.inr_desc]
      · rw [← h2, he₂, ← Category.assoc x, hv, Category.assoc, coprod.inr_desc]
  · rintro (⟨u, h1, h2⟩ | ⟨v, h1, h2⟩)
    · refine ⟨u ≫ coprod.inl ≫ ε.inv, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, he₁, Iso.inv_hom_id_assoc, coprod.inl_desc]; exact h1
      · rw [Category.assoc, Category.assoc, he₂, Iso.inv_hom_id_assoc, coprod.inl_desc]; exact h2
    · refine ⟨v ≫ coprod.inr ≫ ε.inv, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, he₁, Iso.inv_hom_id_assoc, coprod.inr_desc]; exact h1
      · rw [Category.assoc, Category.assoc, he₂, Iso.inv_hom_id_assoc, coprod.inr_desc]; exact h2
end DisjointSumPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace HeckeDisjointSum
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem pts_sum {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂))
    (he₁ : δ.e ≫ δ.d₁ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁))
    (he₂ : δ.e ≫ δ.d₂ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂)) (y' : A'.Pt) (y : A.Pt) :
    {x : Sp K ⟶ δ.E | x ≫ δ.e ≫ δ.d₁ = y'.gen ∧ x ≫ δ.e ≫ δ.d₂ = y.gen} =
      (fun u => u ≫ coprod.inl ≫ ε.inv) '' {u : Sp K ⟶ γ.E | u ≫ γ.e ≫ γ.d₁ = y'.gen ∧ u ≫ γ.e ≫ γ.d₂ = y.gen} ∪
      (fun v => v ≫ coprod.inr ≫ ε.inv) '' {v : Sp K ⟶ γ'.E | v ≫ γ'.e ≫ γ'.d₁ = y'.gen ∧ v ≫ γ'.e ≫ γ'.d₂ = y.gen} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    rcases DisjointSumPoints.field_point_coprod_cases (x ≫ ε.hom) with ⟨u, hu⟩ | ⟨v, hv⟩
    · left
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · rw [← h1, he₁, ← Category.assoc x, hu, Category.assoc, coprod.inl_desc]
      · rw [← h2, he₂, ← Category.assoc x, hu, Category.assoc, coprod.inl_desc]
      · rw [← Category.assoc, ← hu, Category.assoc, ε.hom_inv_id, Category.comp_id]
    · right
      refine ⟨v, ⟨?_, ?_⟩, ?_⟩
      · rw [← h1, he₁, ← Category.assoc x, hv, Category.assoc, coprod.inr_desc]
      · rw [← h2, he₂, ← Category.assoc x, hv, Category.assoc, coprod.inr_desc]
      · rw [← Category.assoc, ← hv, Category.assoc, ε.hom_inv_id, Category.comp_id]
  · rintro (⟨u, ⟨h1, h2⟩, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
    · constructor
      · rw [Category.assoc, Category.assoc, he₁, Iso.inv_hom_id_assoc, coprod.inl_desc]; exact h1
      · rw [Category.assoc, Category.assoc, he₂, Iso.inv_hom_id_assoc, coprod.inl_desc]; exact h2
    · constructor
      · rw [Category.assoc, Category.assoc, he₁, Iso.inv_hom_id_assoc, coprod.inr_desc]; exact h1
      · rw [Category.assoc, Category.assoc, he₂, Iso.inv_hom_id_assoc, coprod.inr_desc]; exact h2
theorem ne_of {W X Y : SmallScheme₂} (u : W ⟶ X) (v : W ⟶ Y) (p : W) : v ≫ (coprod.inr : Y ⟶ (X ⨿ Y : SmallScheme₂)) ≠ u ≫ coprod.inl := by
  intro h
  have := congrArg (fun f : W ⟶ (X ⨿ Y : SmallScheme₂) => f p) h
  dsimp only at this
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
  exact inr_ne_inl X Y _ _ this
theorem wt_l {W : SmallScheme₂} {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (a a' : ℤ) (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂))
    (hw : ∀ x, δ.w x = WeightSumAdmissible.weightSum₄ γ γ' a a' (ε.hom x)) (u : W ⟶ γ.E) (p : W) :
    δ.w ((u ≫ coprod.inl ≫ ε.inv) p) = a * γ.w (u p) := by
  rw [hw, Scheme.Hom.comp_apply u, ← Scheme.Hom.comp_apply, Category.assoc, ε.inv_hom_id, Category.comp_id,
    WeightSumAdmissible.wsum_coprod_inl]
theorem wt_r {W : SmallScheme₂} {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (a a' : ℤ) (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂))
    (hw : ∀ x, δ.w x = WeightSumAdmissible.weightSum₄ γ γ' a a' (ε.hom x)) (u : W ⟶ γ'.E) (p : W) :
    δ.w ((u ≫ coprod.inr ≫ ε.inv) p) = a' * γ'.w (u p) := by
  rw [hw, Scheme.Hom.comp_apply u, ← Scheme.Hom.comp_apply, Category.assoc, ε.inv_hom_id, Category.comp_id,
    WeightSumAdmissible.wsum_coprod_inr]
omit [Algebra O K] [Trait O K] in
theorem c1 {E : SmallScheme₂} (w : LocallyConstant E ℤ) (p : (Sp K ⟶ E) → Prop) :
    (∑ᶠ x : {x // p x}, w (x.1 (closedPoint K))) = ∑ᶠ x ∈ {x | p x}, w (x (closedPoint K)) :=
  finsum_set_coe_eq_finsum_mem (f := fun x : Sp K ⟶ E => w (x (closedPoint K))) {x | p x}
theorem hecke_eq_smul_add_smul {l : ℕ} (g : GcPt l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ γ' δ : WeightedCorrespondence A' A) (a a' : ℤ)
    (ε : δ.E ≅ (γ.E ⨿ γ'.E : SmallScheme₂)) (he₁ : δ.e ≫ δ.d₁ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₁) (γ'.e ≫ γ'.d₁))
    (he₂ : δ.e ≫ δ.d₂ = ε.hom ≫ coprod.desc (γ.e ≫ γ.d₂) (γ'.e ≫ γ'.d₂))
    (hw : ∀ x, δ.w x = WeightSumAdmissible.weightSum₄ γ γ' a a' (ε.hom x)) : δ.hk = a • γ.hk + a' • γ'.hk := by
  have gδ := g O K hl hL A' A δ
  have gγ := g O K hl hL A' A γ
  have gγ' := g O K hl hL A' A γ'
  refine Finsupp.lhom_ext fun y n => ?_
  have hs : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul]
  congr 1
  ext y'
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, gδ.2.2.2.2.2.2 y' y, gγ.2.2.2.2.2.2 y' y, gγ'.2.2.2.2.2.2 y' y, c1, c1, c1,
    pts_sum γ γ' δ ε he₁ he₂ y' y]
  have fin₁ : {u : Sp K ⟶ γ.E | u ≫ γ.e ≫ γ.d₁ = y'.gen ∧ u ≫ γ.e ≫ γ.d₂ = y.gen}.Finite :=
    (gγ.2.2.2.2.2.1 y).1.subset (fun u hu => hu.2)
  have fin₂ : {v : Sp K ⟶ γ'.E | v ≫ γ'.e ≫ γ'.d₁ = y'.gen ∧ v ≫ γ'.e ≫ γ'.d₂ = y.gen}.Finite :=
    (gγ'.2.2.2.2.2.1 y).1.subset (fun u hu => hu.2)
  have inj₁ : Set.InjOn (fun u : Sp K ⟶ γ.E => u ≫ coprod.inl ≫ ε.inv)
      {u : Sp K ⟶ γ.E | u ≫ γ.e ≫ γ.d₁ = y'.gen ∧ u ≫ γ.e ≫ γ.d₂ = y.gen} :=
    fun u _ v _ h => (cancel_mono (coprod.inl ≫ ε.inv)).1 h
  have inj₂ : Set.InjOn (fun v : Sp K ⟶ γ'.E => v ≫ coprod.inr ≫ ε.inv)
      {v : Sp K ⟶ γ'.E | v ≫ γ'.e ≫ γ'.d₁ = y'.gen ∧ v ≫ γ'.e ≫ γ'.d₂ = y.gen} :=
    fun u _ v _ h => (cancel_mono (coprod.inr ≫ ε.inv)).1 h
  have disj : Disjoint ((fun u : Sp K ⟶ γ.E => u ≫ coprod.inl ≫ ε.inv) ''
      {u : Sp K ⟶ γ.E | u ≫ γ.e ≫ γ.d₁ = y'.gen ∧ u ≫ γ.e ≫ γ.d₂ = y.gen})
      ((fun v : Sp K ⟶ γ'.E => v ≫ coprod.inr ≫ ε.inv) ''
      {v : Sp K ⟶ γ'.E | v ≫ γ'.e ≫ γ'.d₁ = y'.gen ∧ v ≫ γ'.e ≫ γ'.d₂ = y.gen}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    have h' : v ≫ coprod.inr = u ≫ coprod.inl := by
      apply (cancel_mono ε.inv).1
      simpa only [Category.assoc] using h
    exact ne_of u v (closedPoint K) h'
  rw [finsum_mem_union disj (fin₁.image _) (fin₂.image _), finsum_mem_image inj₁, finsum_mem_image inj₂,
    mul_finsum_mem, mul_finsum_mem]
  congr 1
  · refine finsum_mem_congr rfl fun u _ => ?_
    exact wt_l γ γ' δ a a' ε hw u (closedPoint K)
  · refine finsum_mem_congr rfl fun u _ => ?_
    exact wt_r γ γ' δ a a' ε hw u (closedPoint K)
end HeckeDisjointSum
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem opLin (p : PieceCalculus Λ) (md : ModelBasicProperties Λ l) (i : ImgEx l) (g : GcPt l) (t : TraceProperties Λ) (d : OpDefP Λ l)
    (o : ZigzagOperatorOfProperBaseChange Λ l) : OpLin Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ γ' a a' hPB
  obtain ⟨δ, ε, he₁, he₂, hw, himg⟩ := WeightSumAdmissible.ex_delta i hl hL γ γ' a a'
  refine ⟨δ, DisjointSumPoints.rel_sum g hl hL γ γ' δ ε he₁ he₂, HeckeDisjointSum.hecke_eq_smul_add_smul g hl hL γ γ' δ a a' ε he₁ he₂ hw,
    fun s' s hg hg' => ?_⟩
  have had := WeightSumAdmissible.adm_sum δ γ γ' hg hg' himg
  refine ⟨had, fun b => ?_⟩
  have hpδ := δ.properBaseChange_leg₂ hPB
  have hpγ := γ.properBaseChange_leg₂ hPB
  have hpγ' := γ'.properBaseChange_leg₂ hPB
  have hC := OperatorChangeOfPieces.bounded_nearbyCycles md hl hL δ.C
  obtain ⟨τ₁, τ₂, h₁, h₂, htr⟩ := TraceOfDisjointSum.tr_sum md t d hl hL γ γ' δ a a' ε he₁ he₂ hw hpγ hpγ' hpδ hC
  exact OperatorLinearity.lin_op p d o hl hL γ γ' δ hpγ hpγ' hpδ hC (OperatorChangeOfPieces.bounded_nearbyCycles md hl hL A) (OperatorChangeOfPieces.bdd_pushforward_nearbyCycles δ hC) τ₁ τ₂ h₁ h₂
    a a' htr s' s had hg hg' b
theorem operatorDiagonal_of_properBaseChange (p : PieceCalculus Λ) (md : ModelBasicProperties Λ l) (t : TraceProperties Λ) (d : OpDefP Λ l) (o : ZigzagOperatorOfProperBaseChange Λ l) : OperatorDiagonal Λ l :=
  operatorDiagonal_of_zigzagOperator p md t d o
end NearbyCycles
end
end
