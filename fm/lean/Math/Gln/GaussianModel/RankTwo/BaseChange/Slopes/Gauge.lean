import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Cost

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {k : SubField Ω} {X Y Z S G : Ω.Sub ι} {A B C J K O Q : Ω.Sub Unit} {u v u' v' a c d m ν θ : ℝ}
  {R : Set Site} {t : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ}

theorem sup_pow_inf (i : Indep X A) (j : Indep X C) (e : A ⊓ C = ⊥) : (X ⊔ A.pow ι) ⊓ C.pow ι = X ⊓ C.pow ι := by
  refine (eq_of_le_of_rk_le (inf_le_inf_right _ le_sup_left) ?_).symm
  have a := rk_sup_add_inf (X ⊔ A.pow ι) (C.pow ι)
  have b := rk_sup_add_inf A C
  rw [sup_assoc, ← Lin.Sub.pow_sup, rk_sup_pow (i.sup_right j), rk_sup_pow i, rk_pow] at a
  rw [e, rk_bot] at b
  rw [rk_inf_pow j]
  linear_combination a - (Nat.card ι - rk X) * b

theorem inf_sup_pow' (i : Indep S J) (j : Indep X J) : S ⊓ (X ⊔ J.pow ι) = S ⊓ X ⊔ S ⊓ J.pow ι := by
  rw [inf_comm S (J.pow ι), ← sup_inf_assoc_of_le _ inf_le_left, inf_sup_pow i j, inf_right_comm, inf_of_le_right (le_sup_left (a := S))]

namespace Gauge
variable [Complete Ω] (g : Gauge k u v @t)
include g

theorem nonneg (X : Ω.Sub ι) : 0 ≤ t X := by simpa [g.bot] using g.le_right (X := X) .bot_right

theorem const (c : k X) : t X = 0 := le_antisymm (by simpa [g.bot] using g.const_sup c .bot_right) (g.nonneg X)

theorem submod (X Y : Ω.Sub ι) : t (X ⊓ Y) + t (X ⊔ Y) ≤ t X + t Y := by simpa using g.fibre 1 X Y

theorem pieces (c : k S) (X) : t (X ⊓ S) + t (X ⊔ S) ≤ t X := by simpa [g.const c] using g.submod X S

theorem inf_le (c : k S) (X) : t (X ⊓ S) ≤ t X := by linarith [g.pieces c X, g.nonneg (X ⊔ S)]

theorem sup_le (c : k S) (X) : t (X ⊔ S) ≤ t X := by linarith [g.pieces c X, g.nonneg (X ⊓ S)]

theorem pow_le (B : Ω.Sub Unit) : t (B.pow ι) ≤ Nat.card ι * t B := by simpa [rk_bot] using g.const_sup (ι := ι) (B := B) (Class.bot _) .bot_left

theorem le_dist (u0 : 0 ≤ u) (v0 : 0 ≤ v) (X Y : Ω.Sub ι) : t Y ≤ t X + (u + v) * dist X Y := by
  linear_combination g.le_add X Y + u * excess_le_dist₂ X Y + v * (excess_le_dist₂ Y X).trans_eq (dist_comm ..)

theorem continuous (u0 : 0 ≤ u) (v0 : 0 ≤ v) : Continuous (t (ι := ι)) :=
  (LipschitzWith.of_le_add_mul' (u + v) fun X Y => dist_comm X Y ▸ g.le_dist u0 v0 Y X).continuous

variable [Plenty k]

theorem inf_pow_le (q : k Q) (i : Indep X Q) : t (X ⊓ Q.pow ι) ≤ rk Q * t X := by
  obtain ⟨E, e, j, c, r⟩ := exists_compl k i.symm
  simpa [sup_pow_inf j.symm i c.symm.inf_eq_bot, r] using (g.inf_le (Class.pow _ q) _).trans (g.sup_const e j.symm)

theorem le_layer (s : k S) (i : Indep S J) (j : Indep X J) : exc S X * t J ≤ t (S ⊓ (X ⊔ J.pow ι)) := by
  obtain ⟨E, e, i', c, r⟩ := exists_compl k i
  have eq : S ⊓ X ⊔ E ⊔ J.pow ι = S ⊓ (X ⊔ J.pow ι) ⊔ E := by
    have := sup_inf_pow i i'
    rw [c.sup_eq_top, top_inf_eq] at this
    rw [inf_sup_pow' i j]
    conv_lhs => rw [this]
    rw [sup_sup_sup_comm, sup_inf_self]
  refine le_trans ?_ ((eq ▸ g.le_right (X := S ⊓ X ⊔ E) (B := J) (by indep)).trans (g.sup_le e _))
  exact mul_le_mul_of_nonneg_right (by linarith [rk_sup_le (S ⊓ X) E, excess_eq_rank_sub_rank_inf₂ S X]) (g.nonneg J)

theorem castelnuovo (u0 : 0 ≤ u) (cR : R.Countable) (oX : On Rᶜ X) (oO : On R O) (oJ : On R J) (kJ : k J) (kZ : k Z) (iZ : Indep Z O)
    (H : ∀ S, k S → On Rᶜ S → exc S Z ≤ c * exc S X) (a0 : 0 ≤ a) (ν0 : 0 ≤ ν) (d0 : 0 < d) (gain : a * c + d ≤ t (J ⊔ O)) (s : k S) (oS : On Rᶜ S) :
    d * (a * rawHull k ν S X - t (S ⊓ (X ⊔ O.pow ι))) ≤ a * ν * (u * exc Z (X ⊔ (J ⊔ O).pow ι)) := by
  let f (S : {S : Ω.Sub ι // k S ∧ On Rᶜ S}) := a * rawHull k ν S.1 X - t (S.1 ⊓ (X ⊔ O.pow ι))
  have ind {X : Ω.Sub ι} {O : Ω.Sub Unit} (x : On Rᶜ X) (o : On R O) := (On.indep_compl o x).symm
  have up (S) : f S ≤ a * ν * exc S.1 X := by linear_combination a * unnormalisedHull_le_mul (A := X) S.2.1 ν0 + g.nonneg (S.1 ⊓ (X ⊔ O.pow ι))
  have le := le_ciSup (f := f) ⟨a * ν * exc ⊤ X, Set.forall_mem_range.2 fun S => (up S).trans (by gcongr; exact le_top)⟩
  have : Nonempty {S : Ω.Sub ι // k S ∧ On Rᶜ S} := ⟨S, s, oS⟩
  suffices h : iSup f ≤ a * ν * (iSup f + u * exc Z (X ⊔ (J ⊔ O).pow ι)) / (a * ν + d) by
    rw [le_div_iff₀ (by positivity)] at h
    linear_combination h + d * le ⟨S, s, oS⟩
  refine ciSup_le fun ⟨S, s, oS⟩ => (le_div_iff₀ (by positivity)).2 ?_
  have next : a * rawHull k ν (S ⊓ Z) X - t (S ⊓ Z ⊓ (X ⊔ O.pow ι)) ≤ iSup f := by
    obtain ⟨U, T, -, cT, dis, oK, oT⟩ := ((ind oS oO).inf_left iZ).exists_countable
    obtain ⟨V, sub, cV, oV⟩ := On.exists_countable oX
    obtain ⟨σ, fix, o⟩ := exists_keeping (cT.union cV) cR (S ⊓ Z)
    refine le_trans (le_of_eq ?_) (le ⟨_, k.perm_mem σ (k.inf s kZ), off_of_keeping (fun _ m => fix _ (.inl m)) (On.compl oK dis.symm) (On.mono o (by grind))⟩)
    rw [← unnormalisedHull_perm σ, ← g.perm σ]
    simp only [f, Hom.map_inf, Hom.map_sup, Lax.map_pow, On.fixed (On.inl oT) fix, On.fixed (On.inr oV) fix]
  have iS := ind oS (Class.sup _ oJ oO); have iX := ind oX (Class.sup _ oJ oO)
  have p₁ := g.pieces (k.inf s kZ) (S ⊓ (X ⊔ O.pow ι))
  have p₂ := g.sup_le (k.inf s (Class.pow _ kJ)) (S ⊓ (X ⊔ O.pow ι) ⊔ S ⊓ Z)
  have p₃ := g.le_add (S ⊓ (X ⊔ (J ⊔ O).pow ι) ⊔ S ⊓ Z) (S ⊓ (X ⊔ (J ⊔ O).pow ι))
  have p₄ : exc (S ⊓ (X ⊔ (J ⊔ O).pow ι) ⊔ S ⊓ Z) (S ⊓ (X ⊔ (J ⊔ O).pow ι)) ≤ exc Z (X ⊔ (J ⊔ O).pow ι) := by
    grw [excess_sup_le₂, excess_self₃, excess_inf_inf, excess_self₃, zero_add, zero_add]
  rw [show S ⊓ (X ⊔ O.pow ι) ⊓ (S ⊓ Z) = S ⊓ Z ⊓ (X ⊔ O.pow ι) by ac_rfl] at p₁
  rw [show S ⊓ (X ⊔ O.pow ι) ⊔ S ⊓ Z ⊔ S ⊓ J.pow ι = S ⊓ (X ⊔ (J ⊔ O).pow ι) ⊔ S ⊓ Z by
    rw [inf_sup_pow' iS iX, inf_sup_pow' (ind oS oO) (ind oX oO), inf_pow_sup (ind oS oJ) (ind oS oO)]; ac_rfl] at p₂
  rw [excess_eq_zero₂.2 (le_sup_left (b := S ⊓ Z))] at p₃
  linear_combination d * up ⟨S, s, oS⟩ + a * ν * (next + p₁ + p₂ + p₃ + u * p₄ + g.le_layer s iS iX + mul_le_mul_of_nonneg_left gain (exc_nonneg S X) +
    a * (rawHull_le_add_excess (k := k) ν0 S (S ⊓ Z) X + Hulls.excess_self_inf₃ S Z + H S s oS))

theorem mul_le (u0 : 0 ≤ u') (v0 : 0 ≤ v') (H : ∀ X, m ≤ t X + u' * exc X Y + v' * exc Y X) (i : Indep Y C) (X) :
    rk C * m ≤ t X + u' * exc X Y + v' * exc (Y ⊓ C.pow ι) X := by
  obtain ⟨E, e, j, c, r⟩ := exists_compl k i.symm
  let f (X) := t X + u' * exc X Y + v' * exc Y X
  have le := ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun X => by
    have := g.nonneg X; have := exc_nonneg X Y; have := exc_nonneg Y X; positivity⟩
  rw [Nat.card_unique, Nat.cast_one] at r
  suffices h : iInf f - (t X + u' * exc X Y + v' * exc (Y ⊓ C.pow ι) X) ≤ rk E * ⨅ X, f X by
    rw [r] at h; linear_combination h + mul_le_mul_of_nonneg_left (le_ciInf (f := f) H) (rk_nonneg C)
  rw [Real.mul_iInf_of_nonneg (rk_nonneg E)]
  refine le_ciInf fun Z => ?_
  obtain ⟨σ, fix, z⟩ := exists_away j.symm Z
  rw [show f Z = f (Sited.perm σ Z) by simp only [f]; rw [← (Sited.perm σ).excess_hom_eq Z, ← (Sited.perm σ).excess_hom_eq Y Z, fix, g.perm]]
  generalize Sited.perm σ Z = Z at z
  have e₁ := excess_sup_sup X (Z ⊓ E.pow ι) Y (Y ⊓ E.pow ι)
  have e₂ := excess_sup_sup (Y ⊓ C.pow ι) (Y ⊓ E.pow ι) X (Z ⊓ E.pow ι)
  rw [sup_inf_self, excess_inf_pow₃ z j.symm] at e₁
  rw [← inf_pow_sup i j.symm, c.sup_eq_top, Lin.Sub.pow_top, inf_top_eq, excess_inf_pow₃ j.symm z] at e₂
  linear_combination le (X ⊔ Z ⊓ E.pow ι) + u' * e₁ + v' * e₂ + g.submod X (Z ⊓ E.pow ι) + g.nonneg (X ⊓ (Z ⊓ E.pow ι)) + g.inf_pow_le e z

theorem untwist (u0 : 0 ≤ u) (v0 : 0 ≤ v) (u1 : 0 ≤ u') (v1 : 0 ≤ v') (m0 : 0 ≤ m) (H : ∀ X, m ≤ t X + u' * exc X Y + v' * exc Y X)
    (iY : Indep Y A) (iK : Indep K A) (c : k C) (near : dist (C ⊔ A) (K ⊔ A) ≤ θ) (le : A.pow ι ≤ G) :
    ((1 - rk A) * rk K - θ) * m + (Nat.card ι - rk G) * t K ≤ t G + u' * exc G (Y ⊔ A.pow ι) + v' * exc (Y ⊔ A.pow ι) G + (u + v) * (Nat.card ι * θ) := by
  obtain ⟨C, K', c, i, j, z, near, eK⟩ : ∃ C K', k C ∧ Indep Y C ∧ Indep G K' ∧ A ⊓ C = ⊥ ∧ dist (C ⊔ A) (K' ⊔ A) ≤ θ ∧ t K' = t K ∧ rk (K' ⊔ A) = rk (K ⊔ A) := by
    obtain ⟨C', c', -, z, e, -⟩ := Plenty.rich.exists_compl_in (Plenty.old A) c
    rw [← e, sup_right_comm, sup_of_le_right (inf_le_left (a := A)), sup_comm A] at near
    obtain ⟨U, T, -, cT, dis, oU, oA⟩ := (show Indep (Y.prod K) A by indep).exists_countable
    obtain ⟨R, cR, oY, oG⟩ := Site.exists_large ((eventually_on Y).and (eventually_on G))
    obtain ⟨σ, fix, o⟩ := exists_keeping cT cR (C'.prod K)
    replace oU := On.compl oU dis.symm
    rw [Lax.map_prod] at o
    rw [class_prod_iff] at o oU
    have fA := On.fixed oA fix
    refine ⟨Sited.perm σ C', Sited.perm σ K, k.perm_mem σ c', On.indep (On.inter oU.1 oY) o.1 (by grind), On.indep_compl oG (off_of_keeping fix oU.2 o.2), ?_⟩
    conv in A ⊓ _ => rw [← fA]
    conv in dist _ _ => rw [← fA]
    conv in rk _ => rw [← fA]
    simp only [← Hom.map_inf, ← Hom.map_sup, z, Lax.map_bot, Emb.dist_eq, near, g.perm, Emb.rk_eq, and_self]
  have rC : (1 - rk A) * rk K - θ ≤ rk C := by
    linarith [(abs_le.1 ((abs_rk_sub_le ..).trans near)).1, rk_sup_le C A, iK.rk_sup, eK.2]
  have e₁ := (excess_mono₃ le_rfl (inf_le_left (a := Y))).trans (sup_pow_inf iY i z ▸ excess_inf_right_le G (Y ⊔ A.pow ι) (C.pow ι))
  have e₂ := sup_pow_inf iY i z ▸ excess_inf_right_le (Y ⊔ A.pow ι) G (C.pow ι)
  have e₃ := dist_sup_sup G ((C ⊔ A).pow ι) G ((K' ⊔ A).pow ι)
  have e (C : Ω.Sub Unit) : G ⊔ (C ⊔ A).pow ι = G ⊔ C.pow ι := by rw [sup_comm C, Lin.Sub.pow_sup, ← sup_assoc, sup_of_le_left le]
  rw [e, e, dist_self, dist_pow] at e₃
  linear_combination m * rC + g.mul_le u1 v1 H i (G ⊓ C.pow ι) + u' * e₁ + v' * e₂ + g.pieces (Class.pow _ c) G + g.le_right j - (Nat.card ι - rk G) * eK.1 +
    g.le_dist u0 v0 (G ⊔ C.pow ι) (G ⊔ K'.pow ι) + (u + v) * (e₃ + (Nat.card ι : ℝ) * near)

end Gauge
end RankTwoForms.Slopes
