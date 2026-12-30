import Gln.GaussianModel.RankTwo.Multipliers.Nagata.OneBall
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf

variable {K L : Ground} {q : ℕ}

theorem Centre.ext_value {z w : Centre K L} (h : ∀ (ι : Type) [Finite ι] (X : (Fun K.k).Sub ι), z.value X = w.value X) : z = w := by
  obtain ⟨f, a, p⟩ := z
  obtain ⟨g, b, q⟩ := w
  congr 1
  · exact Ground.Hom.ext (SitedFieldEmbedding.ext fun _ _ X => by rw [← p, ← q]; apply h)
  · obtain ⟨⟨⟨⟩⟩⟩ := a; obtain ⟨⟨⟨⟩⟩⟩ := b
    congr; funext ι _ X; exact h ι X

namespace Ground
variable (K)

def step (q) : ((K.upow (tower q)).upow (hyperfilter ℕ)).Hom (K.upow (tower (q + 1))) :=
  ⟨(FieldUltraproduct.reindex (fun _ => K.k) tendsto_split).comp (FieldUltraproduct.flatten _ _ fun _ _ => K.k), (((K.upow _).diag _).comp (K.diag _)).change.cancel (K.diag _).change <|
    SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (FieldUltraproduct.flatten_ultralimit fun _ _ => X)).trans (FieldUltraproduct.reindex_ultralimit ..)⟩

theorem step_ultralimit {ι : Type} [Finite ι] (X : ℕ → (Fin q → ℕ) → K.k.Sub ι) :
    (K.step q).emb (ulim _ fun n => ulim _ (X n)) = ulim (tower (q + 1)) fun x => X (x (.last q)) (Fin.init x) :=
  (congrArg _ (FieldUltraproduct.flatten_ultralimit X)).trans (FieldUltraproduct.reindex_ultralimit ..)

theorem centres_ultralimit {ι : Type} [Finite ι] (i : Fin q) (X : ℕ → K.k.Sub ι) : (K.centres q i).value (ulim _ X) = ulim (tower q) fun x => X (x i) :=
  FieldUltraproduct.reindex_ultralimit (fun _ => K.k) (tendsto_tower i) X

theorem centres_castSucc (i : Fin q) : K.centres (q + 1) i.castSucc = (K.centres q i).push ((K.upow _).centre.push (K.step q)).toHom := Centre.ext_value fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  exact (K.centres_ultralimit _ X).trans ((K.step_ultralimit fun _ x => X (x i)).symm.trans congr((K.step q).emb (udiag _ _ $(K.centres_ultralimit i X))).symm)

theorem centres_last : K.centres (q + 1) (.last q) = ((K.upow _).centre.push (K.step q)).restrict (K.diag _) := Centre.ext_value fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  exact (K.centres_ultralimit _ X).trans ((K.step_ultralimit fun n _ => X n).symm.trans congr((K.step q).emb $(SitedFieldEmbedding.uprod_ultralimit (fun _ => udiag (tower q) K.k) X)).symm)

theorem step_diag : ((K.upow _).centre.push (K.step q)).comp (K.diag _) = K.diag _ := Hom.ext (SitedFieldEmbedding.ext fun _ _ X => K.step_ultralimit fun _ _ => X)

variable {K} in
theorem centres_push (f : K.Hom L) (i : Fin q) : (K.centres q i).push (f.upow _) = (L.centres q i).restrict f := Centre.ext_value fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  change f.emb.upow _ ((K.centres q i).value _) = (L.centres q i).value (Fun.map f.emb _)
  simp [centres_ultralimit]

end Ground

namespace Origin
variable (O : Origin K) (B : Ball) {ξ : K.S.SystemClass₂} {w : Fin q → ℝ} {t : ℝ}

@[simp] theorem degree_map (f : K.Hom L) : (O.map f).degree B = O.degree B := by
  simp only [degree, prod_map, Balls.cls_map f (O.fixed_prod _), dot_rulings_left, IsChange.cl_fst]

theorem degree_nonneg : 0 ≤ O.degree B := by simpa [degree] using add_nonneg ((nef_cls _).fst_nonneg 1) ((nef_cls _).fst_nonneg 0)

theorem ham_map_centres (f : K.Hom L) (i : Fin q) (n) : (O.map f).ham (L.centres q i) B n = (f.upow _).subsystemClassMap (O.ham (K.centres q i) B n) := by
  rw [← hamming_restrict, ← Ground.centres_push, hamming_push]

namespace Small
variable {O B} (h : O.Small B)
include h

theorem divisor_centres (f : K.Hom L) (i : Fin q) : (O.map f).divisor (L.centres q i) B = (f.upow _).cl (O.divisor (K.centres q i) B) := by
  rw [← divisor_restrict, ← Ground.centres_push, h.proper.divisor_push]

theorem dot_centres (ξ) (i : Fin q) : dot ((K.diag _).cl ξ) (O.divisor (K.centres q i) B) = 0 := (h.isGeneric (K.centres q i)).orthogonal ξ

theorem dot_divisor_centres (i j : Fin q) : dot (O.divisor (K.centres q i) B) (O.divisor (K.centres q j) B) = if i = j then -(2 * O.weight B) else 0 := by
  split_ifs with e
  · rw [e, h.dot_divisor]
  induction q with
  | zero => exact i.elim0
  | succ q ih =>
    have (i : Fin q) : dot (O.divisor (K.centres _ i.castSucc) B) (O.divisor (K.centres _ (.last q)) B) = 0 := by
      rw [K.centres_castSucc, K.centres_last, divisor_restrict, h.proper.divisor_push]
      exact (h.generic _ _ le_rfl).orthogonal _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    exacts [(e rfl).elim, (dot_comm ..).trans (this _), this _, by
      simpa only [K.centres_castSucc, h.proper.divisor_push, IsChange.dot_cl] using ih _ _ (by simpa using e)]

theorem dot_sub_sum (ξ : K.S.SystemClass₂) (w : Fin q → ℝ) : letI M := (K.diag _).cl ξ - ∑ i, w i • O.divisor (K.centres q i) B
    dot M M = dot ξ ξ - 2 * O.weight B * ∑ i, w i ^ 2 := by
  simp [dot_comm (O.divisor ..) ((K.diag _).cl ξ), h.dot_centres, h.dot_divisor_centres, Finset.mul_sum, ← sub_eq_add_neg]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fst_sub_sum (ξ : K.S.SystemClass₂) (w : Fin q → ℝ) : ((K.diag _).cl ξ - ∑ i, w i • O.divisor (K.centres q i) B).1 = ξ.1 := by simp [Prod.fst_sum, h.divisor_fst]

theorem nef_sub_sum (n : Nef ξ) (w0 : ∀ i, 0 ≤ w i) (thin : ∀ i, 4 * O.degree B * w i ≤ t)
    (big : 2 * O.weight B * ∑ i, w i ^ 2 + t * (ξ.1 0 + ξ.1 1) ≤ dot ξ ξ) : Nef ((K.diag _).cl ξ - ∑ i, w i • O.divisor (K.centres q i) B) := by
  induction q with
  | zero => simpa using! (K.diag _).change.nef n
  | succ q ih =>
    have p := h.weight_pos
    rw [Fin.sum_univ_castSucc] at big
    have m := ih (w := fun i => w i.castSucc) (fun _ => w0 _) (fun _ => thin _) (by nlinarith)
    have sq := h.dot_sub_sum ξ fun i : Fin q => w i.castSucc
    have fst := h.fst_sub_sum ξ fun i : Fin q => w i.castSucc
    let z := (K.upow _).centre.push (K.step q)
    suffices Nef (z.cl ((K.diag _).cl ξ - ∑ i : Fin q, w i.castSucc • O.divisor (K.centres q i) B) - w (.last q) • (O.map (K.diag _)).divisor z B) by
      rw [Fin.sum_univ_castSucc, K.centres_last, divisor_restrict, ← sub_sub, ← K.step_diag]
      rw [Ground.Hom.cl_comp]
      simpa only [K.centres_castSucc, h.proper.divisor_push, map_sub, map_sum, map_smul] using! this
    generalize (K.diag _).cl ξ - ∑ i : Fin q, w i.castSucc • O.divisor (K.centres q i) B = M at *
    obtain e | e := (w0 (.last q)).eq_or_lt
    · simpa [← e] using z.change.nef m
    have bezout := m.dot_le (nef_cls ((O.map (K.diag _)).prod B.members))
    have thin := thin (.last q)
    rw [← O.degree_map B (K.diag (tower q)), degree] at thin
    have := ((h.map (K.diag _)).nef_sub z (m.smul (inv_nonneg.2 e.le)) (by
      have v := (nef_cls (S := (K.upow (tower q)).S) ((O.map (K.diag _)).prod B.members)).fst_nonneg
      generalize (K.upow (tower q)).S.cls _ = V at *
      simp only [fst, dot_rulings_left, Pi.one_apply, one_mul, dot_smul_left, dot_smul_right] at *
      have x := n.fst_nonneg
      field_simp
      nlinarith [mul_pos p (pow_pos e 2), mul_le_mul_of_nonneg_right thin (add_nonneg (x 0) (x 1)), mul_le_mul_of_nonneg_left bezout e.le,
        mul_nonneg e.le (add_nonneg (mul_nonneg (x 0) (v 0)) (mul_nonneg (x 1) (v 1)))])).smul e.le
    rwa [smul_sub, map_smul, smul_inv_smul₀ e.ne'] at this

theorem nef_add_sub_sum (n : Nef ξ) (t0 : 0 ≤ t) (w0 : ∀ i, 0 ≤ w i) (thin : ∀ i, 4 * O.degree B * w i ≤ t) (big : 2 * O.weight B * ∑ i, w i ^ 2 ≤ dot ξ ξ) :
    Nef ((K.diag _).cl (ξ + (fun _ => t, 0)) - ∑ i, w i • O.divisor (K.centres q i) B) :=
  h.nef_sub_sum (n.add (K.S.nef_rulings fun _ => t0)) w0 thin (by simp; nlinarith [n.fst_nonneg 0, n.fst_nonneg 1])

end Small
end Origin
end RankTwoForms
