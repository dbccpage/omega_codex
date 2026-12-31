import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopesAndCrossings
import Gln.GaussianModel.RankTwo.Points.Rows.Formula
import Gln.GaussianModel.RankTwo.Points.Rows.Mean
import Gln.GaussianModel.RankTwo.Points.Values.Products

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Points.Rows Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {σ : ℝ}

theorem Rows.exists_good {I : Type} {l : Filter I} {p : I → ℕ} {X : I → G → Qbar → L.Sub Unit} (h : IsFormula W l p X) (r : ∀ i B z, rk (X i B z) = 1 - σ) :
    ∃ d ≥ 0, ∀ R ≥ 0, ∃ e > 0, ∀ᶠ i in l, ∀ B {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → (∀ z, On Φ.sitesᶜ (X i B z)) →
      ∀ ε > 0, ε * Q.scale ≤ e → ∀ m : ℕ, m * (ε * Q.scale) ≤ R → GoodLine Φ (X i B) ε (d * (p i / Q.scale)) 0 (p i * m) := by
  obtain ⟨s, ⟨n, rat⟩, hs⟩ := (h.rational.and (eventually_gt_atTop 0)).exists
  refine ⟨(|n| + 1 + 1) * s, by positivity, fun R hR => ?_⟩
  obtain ⟨Λ, main, hΛ⟩ := ((Points.Line.eventually_bezout W (R / s) one_pos).and (eventually_ge_atTop 0)).exists
  obtain ⟨e, he, main⟩ := main n
  refine ⟨e * s⁻¹, by positivity, rat.mono fun i rat B Q _ Φ q off ε hε thin m mass => ⟨∅, le_rfl, fun κ _ S U c sub _ => ?_⟩⟩
  have o := (rat B).pos.trans_le (rat B).le
  have ms : #S * ε ≤ R / s * (s * p i / Q.scale) := by grw [c, ← mass]; push_cast; field_simp; rfl
  refine (main (d := |n| + 1) Φ κ (rat B) q (Class.top _) off (fun _ => le_top) ⟨Set.injOn_id _, by positivity, fun _ _ => hε.le, fun _ _ => (le_div_iff₀ q).2 thin⟩
    (by simpa using ms) (by positivity) (by grw [sub, ms]) (Eventually.frequently ?_)).trans_eq ?_
  · obtain ⟨η, hη, small⟩ := exists_pos_mul_lt o (1 + Λ * (s * p i))
    filter_upwards [(rat B).degree hη] with ζ ⟨Z, b, d, t⟩
    grw [tiltHt_le (by positivity) b, d, t, ← le_abs_self n]
    linear_combination Real.log ζ * small.le
  · rw [tendsto_nhds_unique (rat B).tendsto (tendsto_const_nhds.congr fun _ => (r ..).symm)]; simp [r]; ring

variable [Sheaves L] [Places L] {F : Far W} {S : Set Site} {A : F.Pt → F.K.Sub Unit}

structure IsPlain (S : Set Site) (A : F.Pt → F.K.Sub Unit) (σ : ℝ) : Prop extends IsKernel A where
  formula : ∃ X, ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ (∀ i B z, On T (X i B z)) ∧ (∀ i B z, rk (X i B z) = 1 - σ) ∧
    IsFormula W F.𝒰 (F.p ·) X ∧ A = F.valueOf X

theorem IsPlain.mono (h : IsPlain S A σ) {S'} (l : S' ⊆ S) : IsPlain S' A σ := ⟨h.1, h.2.imp fun _ => .imp fun _ => .imp_right (.imp_left (.mono_left l))⟩

theorem IsPlain.exists_on (h : IsPlain S A σ) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∀ z, On T (A z) := by
  obtain ⟨X, T, c, d, o, -, f, rfl⟩ := h.formula
  have := f.hasLim
  exact ⟨T, c, d, fun _ => F.limit.on_lim (.of_forall fun _ => o ..)⟩

theorem IsPlain.off (h : IsPlain S A σ) (z) : On Sᶜ (A z) := let ⟨_, _, d, o⟩ := h.exists_on; On.compl (o z) d

theorem IsPlain.rk_eq (h : IsPlain S A σ) (z) : rk (A z) = 1 - σ := by
  obtain ⟨X, T, -, -, -, r, f, rfl⟩ := h.formula
  have := f.hasLim
  exact F.limit.rk_lim_eq (tendsto_const_nhds.congr fun _ => (r ..).symm)

theorem IsPlain.mem (h : IsPlain S A σ) : σ ∈ Set.Icc 0 1 := by
  simpa [h.rk_eq] using And.intro (rk_mono (le_top (a := A 1))) (rk_nonneg (A 1))

theorem isPlain_plain [F.Principal] {α : Type} [Fintype α] {Y : Rules W} {p : α → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites))
    (o : ∀ a, Disjoint S (p a '' Y.sites)) (m) : IsPlain S (plain F Y p m) (1 / 2 ^ Fintype.card α) := by
  have f := (IsFormula.sigma F.tendsto fun a => (IsFormula.member F.tendsto Y (m a)).perm (p a)).relImage
    fun _ => Lin.Sub.relOfMat (Stable.sumMat α)
  simp only [Lin.Sub.relImage_relOfMat, ← Stable.sup_eq_map_sum] at f
  have r (P) := (sub_sub_cancel ..).symm.trans (congrArg (1 - ·) (Points.Line.corank_product Y (m := m) d P))
  refine ⟨.plain .., _, _, Set.countable_iUnion fun a => Y.countable.image (p a), Set.disjoint_iUnion_right.2 o, fun _ _ _ => Class.finsetSup _ fun a _ =>
    On.mono (On.image (Y.on _) _) (Set.subset_iUnion (p · '' Y.sites) a), fun _ _ _ => r _, f, funext fun z => ?_⟩
  rw [F.valueOf_eq]
  have : HasLim fun i => Points.Line.product Y p m ⟨(z i).1 * dil (F.p i).leg⁻¹, (F.p i).leg, 1, (z i).2⟩ := f.hasLim ..
  refine eq_of_le_of_rk_le (b := F.limit.lim fun i => Points.Line.product Y p m ⟨(z i).1 * dil (F.p i).leg⁻¹, (F.p i).leg, 1, (z i).2⟩) (Finset.sup_le fun a k => ?_)
    ((F.limit.rk_lim_le (.of_forall fun _ => (r _).le)).trans ?_)
  · rw [Far.value, Far.member, ← F.limit.lim_perm]
    exact F.limit.lim_le_lim fun _ => le_sup_of_le k (by rw [far_eq])
  have (s : Finset α) : rk (s.sup fun a => perm (p a) (F.value Y z (m a))) = 1 - 1 / 2 ^ #s := by
    induction s using cons_induction with
    | empty => simp
    | cons a s n h =>
      have o (a) : On _ (perm (p a) (F.value Y z (m a))) := On.image (F.on_member ..) _
      have := rk_sup_pow (Q := s.sup _) (On.indep (o a) (Class.finsetSup _ fun b k => On.compl (o b) (d (ne_of_mem_of_not_mem k n).symm)) disjoint_compl_right)
      rw [Lin.Sub.pow_unit] at this
      rw [sup_cons, this, h]; simp [Far.value]; ring
  exact (this _).ge

end RankTwoForms.Integers.Dense
