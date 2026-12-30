import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.SemicontinuousExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.PaddedHeight

namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Slopes
variable {L : Lin} [Tensor L] {k : SubField L} {ι : Type} [Finite ι] {A Y Z G : L.Sub Unit} {a m u v y Λ ε : ℝ} {R : Set Site}

theorem exists_steep [Degrees L] (Y : L.Sub ι) (l : m < ht Y) : ∃ u > 0, ∀ X, Bdl X → m ≤ ht X + u * dist X Y := by
  obtain ⟨δ, d, h⟩ := Metric.isOpen_iff.1 (Degrees.closed m).isOpen_compl Y fun h => l.not_ge h.2
  refine ⟨(|m| + 1) / δ, by positivity, fun X x => ?_⟩
  obtain n | n := lt_or_ge (dist X Y) δ
  · exact le_add_of_le_of_nonneg (le_of_not_ge fun l => h n ⟨x, l⟩) (by positivity)
  grw [← n, div_mul_cancel₀ _ d.ne']; linarith [ht_nonneg x, le_abs_self m]

namespace Preheight
variable (P : Preheight k)

def RaisesSlopes (A : L.Sub Unit) (y Λ ε : ℝ) : Prop := ∀ ⦃Y G u v m⦄, u ∈ Set.Icc 0 Λ → v ∈ Set.Icc 0 Λ → Indep Y A →
  (∀ X, P.fin X → m ≤ P.c X + u * exc X Y + v * exc Y X) → P.fin G → A ≤ G →
    (1 - rk A) * (m - ε) + y * (1 - rk G) ≤ P.c G + u * exc G (Y ⊔ A) + v * exc Y G

def HasPads : Prop := ∀ ⦃Z y Λ ε⦄, P.fin Z → 0 < y → 0 < Λ → 0 < ε → ∃ A S, P.fin A ∧ rk A < 1 ∧ Indep Z A ∧ k S ∧ P.c A ≤ (1 - rk A) * (y + ε) ∧
  P.RaisesSlopes A y Λ ε ∧ P.c (S ⊔ A) + Λ * exc S (Z ⊔ A) ≤ (1 - rk A) * (P.c Z + y * (1 - rk Z) + ε)

structure IsPad (A : L.Sub Unit) (y Λ ε : ℝ) : Prop where
  fin : P.fin A
  rk_lt : rk A < 1
  degree : P.c A ≤ (1 - rk A) * (y + ε)
  raisesSlopes_quotient : P.RaisesSlopes A y Λ ε

variable {P}

protected theorem RaisesSlopes.perm (h : P.RaisesSlopes A y Λ ε) (g) : P.RaisesSlopes (perm g A) y Λ ε := fun Y G u v m p q i t f l => by
  have onto (X : L.Sub Unit) : ∃ Y, perm g Y = X := ⟨perm g⁻¹ X, by simp⟩
  obtain ⟨Y, rfl⟩ := onto Y; obtain ⟨G, rfl⟩ := onto G
  simpa only [← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq, P.c_perm] using h (Y := Y) (G := G) (m := m) p q (by simpa using i.perm g⁻¹)
    (fun X x => by simpa only [Emb.excess_hom_eq, P.c_perm] using t _ (P.fin_perm g x)) (by simpa using P.fin_perm g⁻¹ f) (by simpa using l)

theorem IsPad.mono {Λ' ε'} (h : P.IsPad A y Λ ε) (l : Λ' ≤ Λ) (e : ε ≤ ε') : P.IsPad A y Λ' ε' :=
  have r := (sub_pos.2 h.rk_lt).le
  ⟨h.fin, h.rk_lt, h.degree.trans (by gcongr), fun _ _ _ _ _ p q i t f g =>
    le_trans (by gcongr) (h.raisesSlopes_quotient ⟨p.1, p.2.trans l⟩ ⟨q.1, q.2.trans l⟩ i t f g)⟩

theorem HasPads.exists_off (h : P.HasPads) (z : P.fin Z) (y0 : 0 < y) (l : 0 < Λ) (e : 0 < ε) (c : R.Countable) : ∃ A S, P.IsPad A y Λ ε ∧ On Rᶜ A ∧ k S ∧
    P.c (S ⊔ A) + Λ * exc S (Z ⊔ A) ≤ (1 - rk A) * (P.c Z + y * (1 - rk Z) + ε) := by
  obtain ⟨A, S, a, r, i, s, d, u, n⟩ := h z y0 l e
  obtain ⟨T, U, t, -, j, o, p⟩ := i.exists_countable
  obtain ⟨g, f, q⟩ := exists_keeping t c A
  refine ⟨perm g A, perm g S, ⟨P.fin_perm g a, by simpa, by simpa [P.c_perm], u.perm g⟩, off_of_keeping f (On.compl p j) q, k.perm_mem g s, ?_⟩
  rw [← (on_iff t).1 o g f]; simpa only [← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq, P.c_perm] using n

namespace Computes
variable [Complete L] [Degrees L] (H : P.Computes)
include H

theorem untwist (h : P.IsPad A y Λ ε) (p : u ∈ Set.Icc 0 Λ) (q : v ∈ Set.Icc 0 Λ) (i : Indep Y A)
    (t : ∀ X, P.fin X → m ≤ P.c X + u * exc X Y + v * exc Y X) (g : Bdl G) (l : A ≤ G) :
    (1 - rk A) * (m - ε) + y * (1 - rk G) ≤ ht G + u * exc G (Y ⊔ A) + v * exc Y G := le_of_forall_pos_le_add fun δ d => by
  obtain ⟨X, f, x, s, b⟩ := (H.1 ⟨g, le_rfl⟩).exists_seq
  have up := x.sup_nhds (tendsto_const_nhds (x := A)); have down := x.inf_nhds (tendsto_const_nhds (x := A))
  rw [sup_eq_left.2 l] at up; rw [inf_eq_right.2 l] at down
  have c : Continuous fun G => u * exc G (Y ⊔ A) + v * exc Y G - y * (1 - rk G) := by fun_prop
  have := ge_of_tendsto (b := (1 - rk A) * (m - ε) - δ) (s.add ((c.tendsto _).comp up)) <| (down.eventually (P.lower h.fin d)).mono fun n e => by
    have ⟨b, le⟩ := b n
    dsimp; linarith [h.raisesSlopes_quotient p q i t (Class.sup _ b h.fin) le_sup_right, e (Class.inf _ b h.fin), t_unit b, P.cost.submodular b h.fin]
  linarith

theorem isTwist [Plenty k] (h : P.IsPad A y Λ ε) (l : 0 ≤ Λ) (e : ε ≤ a) (e' : Nat.card ι * ε ≤ a) : IsTwist ι A y Λ a where
  bdl := H.bundle_of_finite h.fin
  rk_lt := h.rk_lt
  ht_le := (H.ht_eq h.fin).trans_le (h.mono le_rfl e).degree
  untwist {Y G m} i t g le := by
    have r := (sub_pos.2 h.rk_lt).le
    cases isEmpty_or_nonempty ι
    · have z (X : L.Sub ι) : X = ⊥ := le_bot_iff.1 fun _ _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..)
      have t := t G g
      simp [z G, z Y, z (A.pow ι)] at t e' ⊢
      exact mul_nonpos_of_nonneg_of_nonpos r (by linarith)
    obtain ⟨Φ, p, c, j⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι ((Y.prod G).prod A)
    simp only [RankTwoForms.Change.indep_prod] at j
    obtain ⟨⟨jY, jG⟩, jA⟩ := j
    have jB : Indep (A.pow ι) Φ := (Apart Φ).pow jA
    have n : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
    have w : pack Φ (A.pow ι) = A := by simpa using p.packs.pack_pow jA.symm
    have ⟨b, s⟩ := H.ht_pack_le g p c jG
    have key := H.untwist h ⟨l, le_rfl⟩ ⟨l, le_rfl⟩ ((Apart A).pack jA.symm i)
      (H.le_pack (m := m) (fun X x => by linear_combination t X x + Λ * dist_eq_excess_add_excess X Y) l l p c jY) b (w.ge.trans (pack_mono le))
    have d := p.dist_pack jG (jY.sup_left jB)
    rw [p.packs.pack_sup jY.base jB.base, w, dist_eq_excess_add_excess] at d
    have : (1 - rk A) * (m / Nat.card ι - ε) + y * (1 - rk G / Nat.card ι) ≤ ht G / Nat.card ι + Λ * (dist G (Y ⊔ A.pow ι) / Nat.card ι) := by
      linear_combination key + s + Λ * d + y * p.rk_pack jG + Λ * excess_mono₃ (le_sup_left (a := pack Φ Y) (b := A)) (le_refl (pack Φ G))
    field_simp at this
    linear_combination this + (1 - rk A) * e'

theorem generates (h : P.HasPads) (z : Bdl Z) (t : ∀ m < ht Z, ∃ u ≥ 0, ∀ X, P.fin X → m ≤ P.c X + u * exc X Z + v * exc Z X)
    (v0 : 0 < v) (l : v < y) (p : 0 < Λ) (e : 0 < ε) (c : R.Countable) (o : On R Z) :
    ∃ A S, P.IsPad A y Λ ε ∧ On Rᶜ A ∧ k S ∧ dist (S ⊔ A) (Z ⊔ A) ≤ ε * (1 - rk A) := by
  have d := sub_pos.2 l; have y0 := v0.trans l
  obtain ⟨η, n, n₁, n₂⟩ := exists_small ((small (ε := ε) id e).and (small (ε := (y - v) * ε) (4 * ·) (by simpa using mul_pos d e)))
  obtain ⟨u, u0, t⟩ := t _ (sub_lt_self _ n)
  obtain ⟨Y, b, near⟩ : ∃ Y, P.fin Y ∧ P.c Y + (y * (rk Z - rk Y) + (u + 2 * y + Λ) * exc Y Z) < ht Z + η := by
    by_contra! w
    simpa [n.not_ge] using H.le_add (by fun_prop) w z
  obtain ⟨T, t', w⟩ := exists_on Y
  obtain ⟨A, S, a, q, s, count⟩ := h.exists_off (Λ := u + 2 * y + Λ) b y0 (by positivity) n (c.union t')
  have r := (sub_pos.2 a.rk_lt).le
  have i := On.indep_compl (On.inl o) q
  refine ⟨A, S, a.mono (by linarith) n₁, On.compl q (disjoint_compl_right.mono_left Set.subset_union_left), s, le_of_mul_le_mul_left ?_ d⟩
  have key := a.raisesSlopes_quotient ⟨u0, by linarith⟩ ⟨v0.le, by linarith⟩ i t (Class.sup _ (P.fin_const s) a.fin) le_sup_right
  have tri := excess_triangle₄ S (Y ⊔ A) (Z ⊔ A)
  have swap := excess_swap₂ (S ⊔ A) (Z ⊔ A)
  rw [show exc (Y ⊔ A) (Z ⊔ A) = exc Y Z * (1 - rk A) by simpa using excess_sup_pow₂ (On.indep_compl (On.inr w) q) i] at tri
  simp only [dist_eq_excess_add_excess, rankModulo_sup_sup_right, i.rk_sup] at key swap ⊢
  linear_combination key + count + (u + 2 * y + Λ) * tri + (1 - rk A) * (near.le + n₂) + y * swap + (v + Λ) * exc_nonneg S (Z ⊔ A)

end Computes
end Preheight
end SteinbergRankThree.Descent.Heights
