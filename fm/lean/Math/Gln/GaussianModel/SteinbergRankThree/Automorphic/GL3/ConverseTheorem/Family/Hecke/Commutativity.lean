import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Cartan

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {R : Finset (G k n)} {a b κ : G k n} {F : G k n → ℂ}

namespace HeckeAction

theorem mul_mem_orderSet {i : ℕ} (ha : a ∈ orderSet n v i) (hb : b ∈ orderSet n v j) : a * b ∈ orderSet n v (i + j) :=
  ⟨(SubgroupAtPlaces k n _).mul_mem ha.1 hb.1, ha.2.mul hb.2⟩

theorem mem_orderSet_zero : a ∈ orderSet n v 0 ↔ a ∈ Cong k n {v} 0 := mem_Cong_single.symm

theorem left_mem (hκ : κ ∈ Cong k n {v} 0) (ha : a ∈ orderSet n v j) : κ * a ∈ orderSet n v j := by
  simpa using mul_mem_orderSet (mem_orderSet_zero.2 hκ) ha

theorem right_mem (hκ : κ ∈ Cong k n {v} 0) (ha : a ∈ orderSet n v j) : a * κ ∈ orderSet n v j :=
  mul_mem_orderSet ha (mem_orderSet_zero.2 hκ)

theorem transp_mem (ha : a ∈ orderSet n v j) : transp a ∈ orderSet n v j := ⟨transp_mem_At ha.1, ha.2.transp⟩

theorem conj_mem (hκ : HasOrder κ v 0) (ha : a ∈ orderSet n v j) : κ * a * κ⁻¹ ∈ orderSet n v j :=
  ⟨fun w hw => by simpa using ((Agree.rfl (g := κ)).mul (ha.1 w hw)).mul (Agree.rfl (g := κ⁻¹)),
    by simpa using (hκ.mul ha.2).mul hκ.inv⟩

theorem conj_mem_iff (hκ : HasOrder κ v 0) : κ * a * κ⁻¹ ∈ orderSet n v j ↔ a ∈ orderSet n v j :=
  ⟨fun h => by simpa [mul_assoc] using conj_mem hκ.inv h, conj_mem hκ⟩

theorem reps_eq (h : IsReps v j R) (ha : a ∈ R) (hb : b ∈ R) (e : a * b⁻¹ ∈ Cong k n {v} 0) : a = b :=
  (h.unique a (h.mem a ha)).unique ⟨ha, by rw [mul_inv_cancel]; exact (Cong k n _ _).one_mem⟩ ⟨hb, e⟩

theorem reps_exists (h : IsReps v j R) (ha : a ∈ orderSet n v j) : ∃ b ∈ R, a * b⁻¹ ∈ Cong k n {v} 0 := (h.unique a ha).exists

theorem reps_map (h : IsReps v j R) (φ : G k n ≃ G k n) (mem : ∀ a, φ a ∈ orderSet n v j ↔ a ∈ orderSet n v j)
    (rel : ∀ a b, φ a * (φ b)⁻¹ ∈ Cong k n {v} 0 ↔ a * b⁻¹ ∈ Cong k n {v} 0) : IsReps v j (R.map φ.toEmbedding) := by
  refine ⟨Finset.forall_mem_map.2 fun a ha => (mem a).2 (h.mem a ha), φ.surjective.forall.2 fun a ha => ?_⟩
  refine (φ.existsUnique_congr fun b => ?_).1 (h.unique a ((mem a).1 ha))
  exact and_congr (Finset.mem_map' φ.toEmbedding).symm (rel a b).symm

theorem apply_eq (hF : Fixed (congruence n {v} 0) F) (h : a * b⁻¹ ∈ Cong k n {v} 0) (g) : F (g * a⁻¹) = F (g * b⁻¹) := by
  rw [← hF _ h]; congr 1; group

open Classical in
theorem card_factors_le {i : ℕ} {R' : Finset (G k n)} (h : IsReps v i R) (h' : IsReps v j R') {l : ℕ} {x : G k n}
    (hx : x ∈ orderSet n v l) : {a ∈ R | x * a⁻¹ ∈ orderSet n v j}.card ≤ {b ∈ R' | x * b⁻¹ ∈ orderSet n v i}.card := by
  obtain ⟨κ, hκ, κ', hκ', e⟩ := exists_transp_eq hx
  refine Finset.card_le_card_of_forall_subsingleton (fun a b => (transp a)⁻¹ * κ * x * b⁻¹ ∈ Cong k n {v} 0)
    (fun a ha => ?_) fun b _ a ha a' ha' => ?_
  · rw [Finset.mem_filter] at ha
    have : (transp a)⁻¹ * κ * x ∈ orderSet n v j := by
      convert right_mem (inv_mem hκ') (transp_mem ha.2) using 1
      rw [transp_mul, transp_inv, e]; group
    obtain ⟨b, hb, m⟩ := reps_exists h' this
    refine ⟨b, Finset.mem_filter.2 ⟨hb, ?_⟩, m⟩
    convert left_mem (inv_mem hκ) (right_mem m (transp_mem (h.mem a ha.1))) using 1
    group
  · refine reps_eq h (Finset.mem_filter.1 ha.1).1 (Finset.mem_filter.1 ha'.1).1 ?_
    have : transp (a * a'⁻¹) ∈ Cong k n {v} 0 := by
      convert mul_mem ha'.2 (inv_mem ha.2) using 1
      rw [transp_mul, transp_inv]; group
    simpa using transp_mem_Cong this

open Classical in
theorem sum_sum_eq {i : ℕ} {R' R'' : Finset (G k n)} (h : IsReps v i R) (h' : IsReps v j R') (h'' : IsReps v (j + i) R'')
    (hF : Fixed (congruence n {v} 0) F) (g) :
    ∑ a ∈ R, ∑ b ∈ R', F (g * a⁻¹ * b⁻¹) = ∑ x ∈ R'', {a ∈ R | x * a⁻¹ ∈ orderSet n v j}.card • F (g * x⁻¹) := by
  simp_rw [← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm (s := R'')]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_filter]
  choose x hx e using fun b (hb : b ∈ R') => reps_exists h'' (mul_mem_orderSet (h'.mem b hb) (h.mem a ha))
  refine Finset.sum_bij x (fun b hb => Finset.mem_filter.2 ⟨hx b hb, ?_⟩) (fun b hb b' hb' eq => reps_eq h' hb hb' ?_)
    (fun y hy => ?_) fun b hb => ?_
  · convert left_mem (inv_mem (e b hb)) (h'.mem b hb) using 1; group
  · convert mul_mem (e b hb) (inv_mem (e b' hb')) using 1; rw [eq]; group
  · rw [Finset.mem_filter] at hy
    obtain ⟨b, hb, m⟩ := reps_exists h' hy.2
    refine ⟨b, hb, (reps_eq h'' hy.1 (hx b hb) ?_).symm⟩
    convert mul_mem m (e b hb) using 1; group
  · rw [← apply_eq hF (e b hb), mul_inv_rev, mul_assoc]

theorem heckeT_right_of_ne {w : Place k} (ne : w ≠ v) (ha : a ∈ SubgroupAtPlaces k n {some v}) (j : ℕ) (F : G k n → ℂ) :
    heckeT w j (right a F) = right a (heckeT w j F) := by
  obtain ⟨R, h, e⟩ := exists_isReps n w j
  funext g
  simp only [e, right]
  refine congrArg _ (Finset.sum_congr rfl fun b hb => ?_)
  rw [mul_assoc, mul_assoc, (commute_of_At (by simpa using ne) (h.mem b hb).1 ha).inv_left.eq]

theorem fixed_iff {H : Set (G k n)} : Fixed H F ↔ ∀ a ∈ H, right a F = F := forall₂_congr fun _ _ => funext_iff.symm

end HeckeAction
open HeckeAction

theorem heckeT_right (hF : Fixed (congruence n {v} 0) F) (hκ : HasOrder κ v 0) (j : ℕ) :
    heckeT v j (right κ F) = right κ (heckeT v j F) := by
  obtain ⟨R, h, e⟩ := exists_isReps n v j
  have h' := reps_map h (MulAut.conj κ⁻¹).toEquiv (fun a => conj_mem_iff hκ.inv) fun a b => by
    rw [← mem_orderSet_zero, ← mem_orderSet_zero, ← conj_mem_iff hκ.inv (a := a * b⁻¹)]
    simp [mul_assoc]
  funext g
  rw [e, right, h'.heckeT_eq hF, Finset.sum_map]
  simp [right, mul_assoc]

theorem heckeT_zero (hF : Fixed (congruence n {v} 0) F) : heckeT v 0 F = F := by
  have h : IsReps v 0 {(1 : G k n)} := ⟨by simp [mem_orderSet_zero], fun a ha =>
    ⟨1, ⟨by simp, by rw [inv_one, mul_one]; exact mem_orderSet_zero.1 ha⟩, fun b hb => by simpa using hb.1⟩⟩
  funext g
  simp [h.heckeT_eq hF]

theorem fixed_heckeT (hF : Fixed (congruence n {v} 0) F) (w : Place k) (j : ℕ) : Fixed (congruence n {v} 0) (heckeT w j F) := by
  refine fixed_iff.2 fun κ hκ => ?_
  obtain rfl | ne := eq_or_ne w v
  · rw [← heckeT_right hF (mem_Cong_single.1 hκ).2, fixed_iff.1 hF κ hκ]
  · rw [← heckeT_right_of_ne ne (mem_Cong_single.1 hκ).1, fixed_iff.1 hF κ hκ]

theorem heckeT_comm {w : Place k} (hv : Fixed (congruence n {v} 0) F) (hw : Fixed (congruence n {w} 0) F) (i j : ℕ) :
    heckeT v i (heckeT w j F) = heckeT w j (heckeT v i F) := by
  obtain ⟨R, h, e⟩ := exists_isReps n v i
  obtain ⟨R', h', e'⟩ := exists_isReps n w j
  funext g
  simp only [e, e', ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 2
  obtain rfl | ne := eq_or_ne w v
  · obtain ⟨R'', h'', -⟩ := exists_isReps n w (j + i)
    rw [sum_sum_eq h h' h'' hv, sum_sum_eq h' h (add_comm j i ▸ h'') hw]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(card_factors_le h h' (h''.mem x hx)).antisymm (card_factors_le h' h (h''.mem x hx))]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
    rw [mul_assoc, mul_assoc, (commute_of_At (by simpa using ne) (h'.mem b hb).1 (h.mem a ha).1).inv_inv.eq]

open scoped Pointwise in
theorem heckeT_comp_dual {ι : G k n → G k n} {w : G k n} (hw : HasOrder w v 0) (hι : ∀ g, (ι g).1 = w.1 * (g⁻¹).1ᵀ * (w⁻¹).1)
    (hF : Fixed (congruence n {v} 0) F) (j : ℕ) :
    heckeT v j (F ∘ ι) = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ • (hecke v j F ∘ ι) := by
  obtain ⟨R, h, e⟩ := exists_isReps n v j
  let σ (a : G k n) := w * transp a * w⁻¹
  have hσ (g) : ι g = σ g⁻¹ := Units.ext (hι g)
  have mem (a j) : σ a ∈ orderSet n v j ↔ a ∈ orderSet n v j :=
    (conj_mem_iff hw).trans ⟨fun h => by simpa using transp_mem h, transp_mem⟩
  have rel (a b) : σ b • congruence n {v} 0 = σ a • congruence n {v} 0 ↔ a * b⁻¹ ∈ Cong k n {v} 0 := by
    rw [← coe_Cong, leftCoset_eq_iff, ← mem_orderSet_zero, ← mem_orderSet_zero, ← mem (a * b⁻¹)]
    simp [σ, transp_mul, transp_inv, mul_assoc]
  funext g
  rw [e, Pi.smul_apply, smul_eq_mul, ← finsum_mem_coe_finset]
  refine congrArg _ (finsum_mem_eq_of_bijOn (fun a => σ a • congruence n {v} 0)
    ⟨fun a ha => ⟨σ a, (mem a j).2 (h.mem a ha), rfl⟩, fun a ha b hb eq => reps_eq h ha hb ((rel a b).1 eq.symm), ?_⟩ fun a _ => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, σ a = x := ⟨transp (w⁻¹ * x * w), by simp [σ, mul_assoc]⟩
    obtain ⟨b, hb, m⟩ := reps_exists h ((mem a j).1 hx)
    exact ⟨b, hb, (rel a b).2 m⟩
  · obtain ⟨κ, hκ, eq⟩ := Classical.epsilon_spec (p := (· ∈ σ a • congruence n {v} 0)) ⟨_, 1, (Cong k n _ _).one_mem, rfl⟩
    rw [← eq]
    simp only [Function.comp, smul_eq_mul]
    rw [← mul_assoc, hF κ hκ]
    simp [hσ, σ, transp_mul, mul_assoc]

end AutomorphicGLn.Family
