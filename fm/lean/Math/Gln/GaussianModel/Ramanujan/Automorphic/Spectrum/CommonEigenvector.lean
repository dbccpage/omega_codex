import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.FiniteEigenspace

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ ψ : Fn n E} {A T : Fn n E →L[ℂ] Fn n E}

open Polynomial in
theorem exists_esym {e : ℕ → ℂ} (h : e 0 = 1) : ∃ α : Fin n → ℂ, ∀ j ≤ n, esym α j = e j := by
  let P : ℂ[X] := ∑ j ∈ .range (n + 1), monomial j (e (n - j))
  have c (j) : P.coeff j = if j ≤ n then e (n - j) else 0 := by simp [P, coeff_monomial]
  have d : P.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j l => by simp [c, l.not_ge]) (by simp [c, h])
  have r := IsAlgClosed.card_roots_eq_natDegree (p := P)
  obtain ⟨α, a⟩ : ∃ α : Fin n → ℂ, Finset.univ.val.map α = P.roots.map Neg.neg := by
    rw [show n = (P.roots.map Neg.neg).toList.length by simp [r, d]]
    exact ⟨List.get _, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  refine ⟨α, fun j l => ?_⟩
  rw [esym, ← Finset.esymm_map_val, a, Multiset.esymm_neg]
  simpa [leadingCoeff, c, d, h, Nat.sub_sub_self l] using (coeff_eq_esymm_roots_of_card r (k := n - j) (by omega)).symm

theorem exists_satake (ne : φ ≠ 0) (u : IsUnramified v φ) (h : ∀ j, ∃ c : ℂ, hecke v j φ = c • φ) : ∃ α, HasSatake v φ α := by
  choose c h using h
  have : c 0 = 1 := smul_left_injective ℂ ne <| (h 0).symm.trans <| DFunLike.ext _ _ fun g => by
    simpa [hecke] using! congrFun (latFun_std u) g
  obtain ⟨α, e⟩ := exists_esym (n := n) (e := fun j => c j / (√(pnorm v : ℝ) : ℝ) ^ (j * (n - j))) (by simpa)
  refine ⟨α, satake_iff.2 ⟨u, fun j => ?_⟩⟩
  obtain l | l := le_or_gt j n
  · rw [h, heckeValue, e j l, mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne'))]
  · simp [hecke, Lat.down_of_lt l, heckeValue_of_lt l]

theorem hasCentralCharacter (ne : φ ≠ 0) (h : ∀ z, ∃ c : ℂ, rightBy (centre z) φ = c • φ) : HasCentralCharacter φ := by
  replace h (z) : ∃ c : Circle, ∀ g, φ (centre z * g) = c * φ g :=
    (h z).elim fun c e => ⟨⟨c, mem_sphere_zero_iff_norm.2 (norm_eigenvalue ne e)⟩, apply_centre e⟩
  choose ω h using h
  obtain ⟨g, ne⟩ : ∃ g, φ g ≠ 0 := DFunLike.ne_iff.1 ne
  exact ⟨⟨.mk' ω fun y z => Circle.ext (mul_right_cancel₀ ne (by rw [← h, centre.map_mul, mul_assoc, h, h, ← mul_assoc]; rfl)),
    continuous_induced_rng.2 (((φ.continuous.comp' (continuous_centre.mul_const g)).div_const (φ g)).congr fun z => (div_eq_iff ne).2 (h z g))⟩, h⟩

inductive IsOp (φ : Fn n E) : (Fn n E →L[ℂ] Fn n E) → Prop
  | centre (z) : IsOp φ (rightBy (centre z))
  | hecke (v : Place E) (j) : IsUnramified v φ → IsOp φ (hecke v j)

theorem Keeps.op (k : Keeps T) : IsOp φ A → Commute T A
  | .centre _ => k.commute fun _ => (commute_centre ..).symm
  | .hecke .. => commute_hecke (fun _ => k.commute (commute_archGL (by simp))) _

def Like (N : ℕ) (φ ψ : Fn n E) : Prop := IsCusp ψ ∧ HasLevel N ψ ∧ (∀ v, IsUnramified v φ → IsUnramified v ψ) ∧
  ∀ A, IsOp φ A → ∀ c : ℂ, A φ = c • φ → A ψ = c • ψ

theorem exists_like (N) (φ : Fn n E) : ∃ B : Submodule ℂ (Fn n E), IsClosed (B : Set (Fn n E)) ∧ ∀ ψ, ψ ∈ B ↔ Like N φ ψ := by
  obtain ⟨M, c, m⟩ := exists_cusps n E
  refine ⟨M ⊓ ((⨅ k ∈ principal n N E, (rightBy k - 1).ker) ⊓ ((⨅ (v) (_ : IsUnramified v φ) (k ∈ maximalCompact n v),
    (rightBy (matrixAt v k) - 1).ker) ⊓ ⨅ (A) (_ : IsOp φ A) (c : ℂ) (_ : A φ = c • φ), (A - c • 1).ker)), ?_, fun ψ => ?_⟩
  · simp only [Submodule.coe_inf, Submodule.coe_iInf]
    refine c.inter (.inter ?_ (.inter ?_ ?_)) <;> repeat with_reducible refine isClosed_iInter fun _ => ?_
    all_goals exact ContinuousLinearMap.isClosed_ker _
  · simp [Like, m, HasLevel, isUnramified_iff, sub_eq_zero]

theorem Like.keeps (h : Like N φ ψ) (k : Keeps T) : Like N φ (T ψ) :=
  ⟨k.1 h.1, fun l m => by rw [swap (k.2 (commute_archGL (mem_principal.1 m).1)), h.2.1 l m],
    fun v u => unramified_map (fun _ => k.2 (commute_archGL (by simp))) (h.2.2.1 v u), fun A a c e => by rw [swap (k.op a), h.2.2.2 A a c e, map_smul]⟩

theorem hecke_away {k : GA n E} (e : comp v k = 1) (j) : Commute (hecke v j) (rightBy k) :=
  (commute_hecke (fun _ => commute_rightBy (commute_matrixAt e _)) j).symm

theorem IsOp.commute_centre (z) : IsOp φ A → Commute (rightBy (Spectrum.centre z)) A
  | .centre _ => commute_rightBy (Spectrum.commute_centre ..)
  | .hecke .. => commute_hecke (fun _ => commute_rightBy (Spectrum.commute_centre ..)) _

theorem Like.comm (h : Like N φ ψ) : IsOp φ A → IsOp φ T → A (T ψ) = T (A ψ)
  | .centre z, t => (swap (t.commute_centre z)).symm
  | a, .centre z => swap (a.commute_centre z)
  | .hecke v i u, .hecke w j _ => by
    obtain rfl | ne := eq_or_ne w v
    · exact DFunLike.ext' (by simp only [coe_hecke, heckeOp_comm (h.2.2.1 _ u) i j])
    · exact swap (commute_hecke (fun _ => hecke_away (by simp [ne]) j) i)

theorem Like.op (h : Like N φ ψ) (t : IsOp φ T) : Like N φ (T ψ) := by
  have last (A) (a : IsOp φ A) (c : ℂ) (e : A φ = c • φ) : A (T ψ) = c • T ψ := by rw [h.comm a t, h.2.2.2 A a c e, map_smul]
  obtain z | ⟨v, j, u⟩ := t
  · have c (k : GA n E) := commute_rightBy (commute_centre z k)
    exact ⟨h.1.rightBy _, fun k m => by rw [swap (c k), h.2.1 k m], fun v u => unramified_map (fun _ => c _) (h.2.2.1 v u), last⟩
  obtain ⟨M, -, m⟩ := exists_cusps n E
  have u : IsUnramified v (hecke v j ψ) := coe_hecke (φ := ψ) j ▸ isUnramified_heckeOp (h.2.2.1 v u)
  refine ⟨?_, .of_away u fun k m e => by rw [swap (hecke_away e j), h.2.1 k m], fun w a => ?_, last⟩
  · rw [hecke, sum_apply, ← m]; exact M.sum_mem fun _ _ => (m _).2 (h.1.rightBy _)
  · obtain rfl | ne := eq_or_ne v w
    exacts [u, unramified_map (fun _ => hecke_away (by simp [ne]) j) (h.2.2.1 w a)]

theorem exists_common {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (P : (B →L[ℂ] B) → Prop) (W : Submodule ℂ B) [FiniteDimensional ℂ W]
    (ne : W ≠ ⊥) (s : ∀ A, P A → ∀ x ∈ W, A x ∈ W) (c : ∀ x ∈ W, ∀ A T, P A → P T → A (T x) = T (A x)) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ A, P A → ∃ μ : ℂ, A x = μ • x := by
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨x, -, ne, h⟩ := Automorphic.Vectors.Spectral.exists_common (B := W) (fun A : Subtype P => A.1.1.restrict (s A A.2))
    (fun A T => LinearMap.ext fun x => Subtype.ext (c x x.2 A T A.2 T.2)) ⊤ top_ne_bot (by simp)
  exact ⟨x, x.2, by simpa using ne, fun A a => (h ⟨A, a⟩).imp fun _ e => congrArg Subtype.val e⟩

theorem exists_eigen {z : Idele E} {c : ℂ} (p : 0 < pos (z : Class E)) (e : rightBy (centre z) φ = c • φ) (h : IsCuspForm φ) (ne : N ≠ 0)
    (level : HasLevel N φ) : ∃ ψ, Like N φ ψ ∧ IsCuspForm ψ ∧ HasCentralCharacter ψ ∧ ∀ v, IsUnramified v φ → ∃ α, HasSatake v ψ α := by
  obtain ⟨B, closed, mem⟩ := exists_like N φ
  rw [isCuspForm_iff] at h
  obtain ⟨M, ne, _, stable⟩ := exists_finite p (fun ψ m => ⟨((mem ψ).1 m).1, ((mem ψ).1 m).2.2.2 _ (.centre z) c e⟩)
    (fun k ψ m => (mem _).2 (((mem ψ).1 m).keeps k)) closed ((mem φ).2 ⟨h.2, level, fun _ => id, fun _ _ _ => id⟩) h.1 ne fun ψ m => ((mem ψ).1 m).2.1
  obtain ⟨ψ, ⟨-, m⟩, ne, common⟩ := exists_common (IsOp φ) _ ne
    (fun A a ψ m => ⟨stable A (fun _ k => k.op a) ψ m.1, (mem _).2 (((mem ψ).1 m.2).op a)⟩) fun ψ m _ _ => ((mem ψ).1 m.2).comm
  have m := (mem ψ).1 m
  exact ⟨ψ, m, isCuspForm_iff.2 ⟨ne, m.1⟩, hasCentralCharacter ne fun z => common _ (.centre z),
    fun v u => exists_satake ne (m.2.2.1 v u) fun j => common _ (.hecke v j u)⟩

end RamanujanBound.Cusp.Spectrum
