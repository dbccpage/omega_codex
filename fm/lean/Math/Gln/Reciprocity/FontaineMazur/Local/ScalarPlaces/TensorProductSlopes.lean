import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Degree

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

variable {Λ : DepthSpace} {G : Ground Λ}

namespace Slope

open Bundle IndexRelabelling Ideals

variable {I : Ideals G} {Y : G.Lat} {U : I.Lat} {S' S : G.Sub} {a h t ε : ℝ}

theorem exists_split (Y : G.Lat) (U : I.Lat) (pos : 0 < ε) : ∃ (B M : G.Sub) (Y' : G.Lat) (U' : I.Lat), IsSummand B ∧ M.FinDeg ∧
    G.tensor.right B ⊔ M = ⊤ ∧ (G.rename even).lat Y ≤ Y' ∧ I.rename even U ≤ U' ∧ I.loss U' M = 0 ∧
    I.deg Y' U' ⊤ - I.deg Y' U' (G.tensor.right B) ≤ wide Y U ⊤ - wide Y U (G.tensor.right B) + ε * (1 - val B) ∧
    I.deg Y' U' ⊤ - I.deg Y' U' (G.tensor.right B) ≤ I.deg Y' U' M - I.deg Y' U' (G.tensor.right B ⊓ M) + 3 * ε * (1 - val B) := by
  obtain ⟨B, M, hB, fM, full, inside, length⟩ := I.exists_source U ε pos
  have fK := G.tensor.finDeg_right hB.1.1
  obtain ⟨Y', le, same, gap⟩ := exists_gap_le ((G.rename even).lat Y) fM fK (mul_pos pos (sub_pos.2 hB.2))
  rw [full] at same gap
  rw [inf_comm] at gap
  have onK := loss_mul_right hB.1.1 U ⊤
  rw [I.mul_top, top_loss hB.1.1] at onK
  obtain ⟨leU, zeroK⟩ := (I.add_le_iff fK).1 (le_add fM (I.add (G.tensor.right B) (I.rename even U)))
  have zeroM := loss_add_self fM (I.add (G.tensor.right B) (I.rename even U))
  refine ⟨B, M, Y', _, hB, fM, (sup_comm ..).trans full, le, leU, zeroM, ?_⟩
  rw [deg_of_loss zeroM ⟨inf_le_right, fK.inf fM, fM⟩]
  simp only [Ideals.deg, zeroK, zeroM, I.loss_top, I.val_add fM, I.val_add fK, val_rename, onK]
  constructor <;> linarith

theorem Excess.exists_source (e : Excess (I.deg Y U) S' S a h) (r : I.Ray) (desc : Descends G) (ht : 0 ≤ t) (hU : r t ≤ U)
    (le : FinLE S' S) (pos : 0 < ε) : ∃ (C A' A R' R : G.Sub) (Y' : G.Lat) (U' : I.Lat), C.DegGE 0 ∧ 0 < val C ∧
    (G.rename even).lat Y ≤ Y' ∧ I.rename even U ≤ U' ∧ I.loss U' R = 0 ∧
    Onto (G.tensor.left S' ⊓ G.tensor.right C) (G.tensor.left S ⊓ G.tensor.right C) A' A ∧ Onto R' R A' A ∧
    slopeExcess Y'.deg R' R a + (I.deg Y' U' A - I.deg Y' U' A' - (Y'.deg R - Y'.deg R')) ≤ val C * (h + 4 * ε) := by
  obtain ⟨B, M, Y', U', hB, fM, full, leY, leU, zero, near, gap⟩ := exists_split Y U pos
  obtain ⟨C, compl, hC⟩ := hB.exists_compl
  have fB := hB.1.1
  have dim : 1 - val B = val C := (val_of_isCompl compl.symm).symm
  rw [dim] at near gap
  have p : Onto (G.tensor.left S' ⊓ G.tensor.right C) (G.tensor.left S ⊓ G.tensor.right C) (G.tensor.left S' ⊔ G.tensor.right B)
      (G.tensor.left S ⊔ G.tensor.right B) := by
    refine ⟨by fin_deg, by fin_deg, ?_, ?_⟩
    · rw [G.tensor.inf_inf_sup, compl.symm.inf_eq_bot, inf_of_le_right le.1]; simp
    · rw [sup_left_comm, inf_sup_of_full _ _ compl.symm.sup_eq_top, ← sup_assoc, ← map_sup, sup_of_le_right le.1]
  have quot := (p.excess_target (f := wide Y U) (supermodular _ _) (e.summand r desc ht hU le compl hB.1 hC)).mono (k := val C * h) <| by
    rw [wide_sup Y U le.2 hB.1, wide_sup Y U le.3 hB.1, wide_inf Y U le.2 hC, wide_inf Y U le.3 hC, dim]; linarith
  have low : FinLE (G.tensor.right B) (G.tensor.left S' ⊔ G.tensor.right B) := ⟨le_sup_right, by fin_deg, p.2⟩
  generalize G.tensor.left S' ⊔ G.tensor.right B = A' at p quot low
  generalize G.tensor.left S ⊔ G.tensor.right B = A at p quot
  have onto {X' X : G.Sub} (h : FinLE X' X) (ge : G.tensor.right B ≤ X') : Onto (X' ⊓ M) (X ⊓ M) X' X :=
    ⟨h.3.inf fM, h.2, by have := h.1; order, (sup_comm ..).trans (sup_inf_of_full (full_mono full ge) h.1)⟩
  have q := onto p.target low.1
  have larger : Excess (I.deg Y' U') A' A a (val C * (h + ε)) := fun X fX lo hi => by
    linarith [quot X fX lo hi, deg_sub_le leY leU low, deg_sub_le leY leU (.top fX)]
  have none : I.loss U' (A ⊓ M) = 0 := ((I.loss_mono q.1 fM inf_le_right U').trans zero.le).antisymm (loss_nonneg q.1 U')
  refine ⟨C, A', A, _, _, Y', U', hC, dim ▸ sub_pos.2 hB.2, leY, leU, none, p, q, ?_⟩
  have h₁ := supermodular Y' U' p.target.3 fM
  have h₂ := supermodular Y' U' q.source.2 low.2
  rw [full_mono full (low.trans p.target).1] at h₁
  rw [(onto low le_rfl).sup, (onto low le_rfl).inf] at h₂
  linarith [slopeExcess_le q.source ((excess_iff_of_loss none q.source).1 (q.excess_source (supermodular _ _) larger)),
    deg_of_loss none q.source Y', deg_of_loss none (.refl q.1) Y']

theorem Excess.of_summands {Z : G.Lat} {V : I.Lat} {T' T C D : G.Sub} (hS : FinLE S' S) (hT : FinLE T' T) (hC : C.DegGE 0)
    (hD : D.DegGE 0) (pos : 0 < val C * val D)
    (e : Excess (I.deg (G.tensor.lat ((G.rename even).lat Y) ((G.rename even).lat Z)) (I.mul (I.rename even U) (I.rename even V)))
      (G.tensor.left (G.tensor.left S' ⊓ G.tensor.right C) ⊓ G.tensor.right (G.tensor.left T ⊓ G.tensor.right D) ⊔
        G.tensor.left (G.tensor.left S ⊓ G.tensor.right C) ⊓ G.tensor.right (G.tensor.left T' ⊓ G.tensor.right D))
      (G.tensor.left (G.tensor.left S ⊓ G.tensor.right C) ⊓ G.tensor.right (G.tensor.left T ⊓ G.tensor.right D)) a (val C * val D * h)) :
    Excess (I.deg (G.tensor.lat Y Z) (I.mul U V)) (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T')
      (G.tensor.left S ⊓ G.tensor.right T) a h := fun X fX lo hi => by
  have ne (m n : ℕ) : Move.both even even m ≠ Move.both odd odd n := by
    change ite _ _ _ ≠ ite _ _ _
    simp only [Function.Embedding.trans_apply, even_apply, odd_apply]
    split_ifs <;> omega
  have regroup (S T : G.Sub) : G.tensor.left (G.tensor.left S ⊓ G.tensor.right C) ⊓ G.tensor.right (G.tensor.left T ⊓ G.tensor.right D) =
      (G.tensorOn _ _ ne).left (G.tensor.left S ⊓ G.tensor.right T) ⊓ (G.tensorOn _ _ ne).right (G.tensor.left C ⊓ G.tensor.right D) := by
    simp only [map_inf, G.tensorOn_left, G.tensorOn_right, G.left_eq, G.right_eq, G.rename_rename_sub, Move.even_trans_both, Move.odd_trans_both]
    ac_rfl
  have neutral : (G.tensor.left C ⊓ G.tensor.right D).DegGE 0 := by
    rw [G.left_eq, G.right_eq]; exact ((G.rename _).degGE_sub hC).inf_zero ((G.rename _).degGE_sub hD)
  rw [regroup, regroup, regroup, ← Tensor.left_sup_inf_right, ← I.mul_natural,
    ← G.lat_natural (Move.even_trans_both even even) (Move.odd_trans_both ..)] at e
  have := e _ (by fin_deg) (inf_le_inf_right _ (Tensor.left_mono _ lo)) (inf_le_inf_right _ (Tensor.left_mono _ hi))
  rw [Tensor.val_inf, (G.tensorOn _ _ ne).val_inf, G.tensorOn_left, G.tensorOn_left, G.tensorOn_right, deg_rename_inf ne _ _ fX neutral,
    deg_rename_inf ne _ _ (G.tensor.finLE hS hT).2 neutral, Tensor.val_inf] at this
  exact le_of_mul_le_mul_left (by linarith) pos

theorem Onto.mul_le {C A' A : G.Sub} (p : Onto (G.tensor.left S' ⊓ G.tensor.right C) (G.tensor.left S ⊓ G.tensor.right C) A' A)
    {x y : ℝ} (le : x ≤ y) (nonneg : 0 ≤ y) : (val A - val A') * x ≤ val C * y := by
  refine (mul_le_mul_of_nonneg_left le (sub_nonneg.2 (val_mono p.target.1))).trans (mul_le_mul_of_nonneg_right ?_ nonneg)
  rw [p.val_sub]
  exact (sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans ((val_mono inf_le_right).trans (by simp))

end Slope

open Slope

theorem Ideals.Ray.excess_le {I : Ideals G} (r : I.Ray) (desc : Descends G) {t a b h k : ℝ} (ht : 0 ≤ t) {U V : I.Lat} (hU : r t ≤ U)
    (hV : r t ≤ V) {Y Z : G.Lat} {S' S T' T X : G.Sub} (fS' : S'.FinDeg) (fS : S.FinDeg) (leS : S' ≤ S) (fT' : T'.FinDeg)
    (fT : T.FinDeg) (leT : T' ≤ T)
    (hS : ∀ X : G.Sub, X.FinDeg → S' ≤ X → X ≤ S → I.deg Y U X - I.deg Y U S' - a * (val X - val S') ≤ h)
    (hT : ∀ X : G.Sub, X.FinDeg → T' ≤ X → X ≤ T → I.deg Z V X - I.deg Z V T' - b * (val X - val T') ≤ k) (fX : X.FinDeg)
    (lo : G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T' ≤ X)
    (hi : X ≤ G.tensor.left S ⊓ G.tensor.right T) :
    I.deg (G.tensor.lat Y Z) (I.mul U V) X -
      I.deg (G.tensor.lat Y Z) (I.mul U V) (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T') -
      (a + b) * (val X - val (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T')) ≤ h + k := by
  suffices ∀ ε > 0, _ ≤ h + k + 8 * ε from le_of_forall_pos_le_add fun ε pos => (this (ε / 8) (by positivity)).trans (by linarith)
  intro ε pos
  have h0 : 0 ≤ h := by simpa using hS S' fS' le_rfl leS
  have k0 : 0 ≤ k := by simpa using hT T' fT' le_rfl leT
  obtain ⟨C, A', A, R', R, Y', U', hC, posC, leY, leU, zeroR, p, p', boundR⟩ := Excess.exists_source hS r desc ht hU ⟨leS, fS', fS⟩ pos
  obtain ⟨D, B', B, Q', Q, Z', V', hD, posD, leZ, leV, zeroQ, q, q', boundQ⟩ := Excess.exists_source hT r desc ht hV ⟨leT, fT', fT⟩ pos
  refine Excess.of_summands ⟨leS, fS', fS⟩ ⟨leT, fT', fT⟩ hC hD (mul_pos posC posD)
    ((p.tensor G.tensor q).excess_source (supermodular _ _) fun W fW lo hi => ?_) X fX lo hi
  have onto := p'.tensor G.tensor q'
  have zero : I.loss (I.mul U' V') (G.tensor.left R ⊓ G.tensor.right Q) = 0 := by simp [I.loss_mul_inf p'.1 q'.1, zeroR, zeroQ]
  have key := onto.excess_target (supermodular (G.tensor.lat Y' Z') (I.mul U' V')) ((excess_iff_of_loss zero onto.source).2 fun W fW lo hi =>
    (le_slopeExcess _ (a + b) fW lo hi).trans (G.tensor.slopeExcess_le Y'.deg Z'.deg p'.source q'.source a b)) W fW lo hi
  rw [deg_of_loss zero onto.source, deg_of_loss zero (.refl onto.1), G.tensor.degree_sub Y'.deg Z'.deg p'.source q'.source,
    ← p'.val_sub, ← q'.val_sub] at key
  linarith [deg_sub_le (G.tensor.lat_mono leY leZ) (mul_mono leU leV) ⟨lo, onto.2, fW⟩, deg_mul_sub_le Y' Z' U' V' p.target q.target,
    q.mul_le boundR (by positivity), p.mul_le boundQ (by positivity)]

end FontaineMazurTheory.Local.NewPlaces
