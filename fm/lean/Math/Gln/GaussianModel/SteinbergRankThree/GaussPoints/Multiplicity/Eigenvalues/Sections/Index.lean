import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.FunctionAction

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F E : Lin} [Tensor F] [Complete F] [Tensor E] [ValuedField E] {k : SubField F} {e : Maass.PPoint k E} {R : Set Site} {u δ D η θ : ℝ}
  {X : LatticeSystem F E} {N A : F.Sub Unit} {I K : E.Sub Unit} {ι : Type} [Finite ι]

theorem cutLat_le {N : E.Sub Unit} (p : 0 < θ) (l : K ≤ N) : cutLat θ N K ≤ lat N :=
  sup_le (by gcongr) (by simpa using twist_le_twist p.le (le_refl (lat N)))

theorem len_cutLat {N : E.Sub Unit} (p : 0 < θ) (i : I ≤ K) (l : K ≤ N) (Y) :
    len (cutLat θ N K) (cutLat θ N I ⊔ sub Y) ≤ θ * (excMod θ K Y - excMod θ I Y + exc Y N) := by
  have a := len_eq_of_le_left (show lat I ≤ lat K by gcongr) (sub Y ⊔ ball θ)
  have top : lat K ⊔ ball θ ≤ ball 0 := sup_le inf_le_right (by gcongr)
  have b := len_sup_sub_le (Z := lat I ⊔ ball θ) (Y ⊓ N) Y top.within p.le (le_sup_of_le_right (by simpa using (twist θ).mono top)) (by gcongr)
  rw [len_sup_of_le (by order), len_sup_of_le (by order), show lat I ⊔ ball θ ⊔ sub Y = lat I ⊔ (sub Y ⊔ ball θ) by order] at b
  grw [inf_le_right (b := Y), Hulls.excess_self_inf₃] at b
  have c : len (cutLat θ N K) (cutLat θ N I ⊔ sub Y) ≤ len (lat K) (lat I ⊔ ball θ ⊔ sub (Y ⊓ N)) := by
    have w : lat K ≤ lat N := by gcongr
    rw [← len_inf_of_le (Y := lat K) (W := sub N) (w.trans inf_le_left), sup_right_comm (lat I),
      sup_inf_assoc_of_le _ (show lat I ⊔ sub (Y ⊓ N) ≤ sub N from sup_le (inf_le_left.trans (sub.mono (i.trans l))) (sub.mono inf_le_right)),
      cutLat, cutLat, len_sup_of_le (by order),
      show ball θ ⊓ sub N = twist θ (lat N) by simp [lat, inf_comm]]
    exact len_mono_right _ (by have := sub.mono (inf_le_left (a := Y) (b := N)); unfold lat; order) (w.within.trans (by within))
  simp only [excMod, mul_add, mul_sub, mul_div_cancel₀ _ p.ne']; linarith

theorem Space.index (s : Space e R u X) (d : δ ∈ Set.Ioc 0 (1 / 6)) (lv : IsLevel k u δ X.toSys) (lv' : IsLevel k u δ (X.toSys * sys N A))
    (n : k N) (a : A ≤ N) (i : I ≤ K) (l : K ≤ e N) (oN : On Rᶜ N) (oA : On Rᶜ A) (oI : On Rᶜ I) (oK : On Rᶜ K) (p : 0 < θ) (D0 : 0 ≤ D)
    (hN : |rk (s.matrixValuedPoint₂ N) - rk N| ≤ η) (hA : |rk (s.matrixValuedPoint₂ A) - rk A| ≤ η) (h : excMod θ K (s.matrixValuedPoint₂ A) - excMod θ I (s.matrixValuedPoint₂ A) ≤ D * exc N A) :
    ∃ J, k J ∧ J ≤ s.N ⊓ N ∧ exc J (s.A ⊔ A) ≤ 2 * δ * (exc s.N s.A * exc N A) ∧
      len (s.M * cutLat θ (e N) K) (s.M * cutLat θ (e N) I ⊔ sub (e J)) ≤
        θ * ((1 + 3 * δ) * (D * exc N A + 2 * η) + 6 * δ * exc N A) * (u * exc s.N s.A) := by
  obtain ⟨sN, sA, sM⟩ := s.sites_R
  have oE := e.on n oN; have nn := k.inf s.mem n
  have mul := sys_mul sN sA oN oA
  rw [← s.eq, LatticeSystem.toSys_latticeSystemMk, mul] at lv'
  obtain ⟨cor, sh⟩ := lv'.tight nn s.pos d
  rw [show exc (s.N ⊓ N) (s.A ⊔ A) = exc s.N s.A * exc N A by simpa using congr(Sys.rank $mul).symm] at cor sh
  have min := isMinimiser nn s.base.nonneg (s.A ⊔ A)
  have le := e.mono min.mem (s.min A).mem (minimiser_mono nn (k.pow s.mem) min.nonneg le_rfl (by simp) (by simp))
  refine ⟨_, min.mem, min.le, sh, ?_⟩
  generalize minimiser k (2 * u) (s.N ⊓ N) (s.A ⊔ A) = J at *
  have inf := e.map_inf_of_indep s.mem n (On.indep_compl sN oN)
  have lI : Lies Rᶜ (cutLat θ (e N) I) := by unfold cutLat; sites
  have lK : Lies Rᶜ (cutLat θ (e N) K) := by unfold cutLat; sites
  have tw : twist θ (cutLat θ (e N) K) ≤ cutLat θ (e N) I := le_sup_of_le_right ((twist θ).mono (cutLat_le p l))
  have top : s.M * cutLat θ (e N) K ≤ lat (e (s.N ⊓ N)) := by
    have := e.on s.mem sN
    rw [inf, ← lat_mul_lat]; gcongr; exacts [s.le, cutLat_le p l]
  have z := s.size_pos; have η0 := (abs_nonneg _).trans hN
  have one : exc (s.matrixValuedPoint₂ A) (e N) ≤ η := by
    grw [show s.matrixValuedPoint₂ A ≤ s.matrixValuedPoint₂ N by simpa using s.matrixValuedPoint₂.le_comap (f := 1) oA oN (by simpa), excess_of_ge₂ (s.matrixValuedPoint₂.const oN n), e.rk_eq n]
    exact le_of_abs_le hN
  have two : exc (e (s.N ⊓ N) ⊓ e (s.rel A)) (e J) ≤ exc (s.N ⊓ N) J - s.size * (exc N A - η) := by
    have v := s.c.excess_down_right_eq_div (On.mono oE (Set.compl_subset_compl.2 s.subset)) (s.off_rel oA)
    rw [sup_eq_left.2 (s.le_rel A), s.size_eq, pow_unit, inf_comm, ← inf, eq_div_iff z.ne', ← s.matr_eq_down_rel] at v
    have w := Hulls.excess_inf_eq_add₂ (e (s.N ⊓ N)) (e (s.rel A)) (e J)
    rw [inf_eq_right.2 le, excess_of_ge₂ (e.mono min.mem nn min.le), e.rk_eq nn, e.rk_eq min.mem, ← excess_of_ge₂ min.le] at w
    have : exc N A - η ≤ exc (e N) (s.matrixValuedPoint₂ A) := by
      rw [excess_of_ge₂ a, ← e.rk_eq n, exc]; linarith [le_of_abs_le hA, rk_mono (le_sup_left (a := e N) (b := s.matrixValuedPoint₂ A))]
    nlinarith
  grw [len_sup_sub_le _ (e (s.rel A)) (top.trans inf_le_right).within p.le (by rw [← mul_twist]; gcongr) (by gcongr; unfold cutLat; gcongr),
    s.len_eq oA lK lI ⟨θ, tw⟩, len_cutLat p i l, h, one, show span (s.M * cutLat θ (e N) K) ≤ e (s.N ⊓ N) by simpa using span.mono top, two]
  obtain ⟨lo, hi⟩ := abs_le.1 (s.abs_size d lv)
  have r := exc_nonneg N A
  linear_combination θ * (D * exc N A + 2 * η) * hi + θ * exc N A * lo + θ * le_of_abs_le cor

variable (e) in
def level : Filter (LatticeSystem F E × ℝ) := (atTop ×ˢ 𝓝[>] 0).bind fun q : Finset {Y : Sys F // Y.Over k ⊤} × ℝ =>
  𝓟 {p | p.1.Good e ∧ 0 < p.2 ∧ ∀ Y ∈ q.1, IsLevel k p.2 q.2 (p.1.toSys * Y)}

omit [Complete F] in
theorem level_good : ∀ᶠ p in level e, p.1.Good e ∧ 0 < p.2 := eventually_bind.2 (.of_forall fun _ _ h => ⟨h.1, h.2.1⟩)

omit [Complete F] in
theorem level_mul {Y : Sys F} (y : Y.Over k ⊤) (d : 0 < δ) : ∀ᶠ p in level e, IsLevel k p.2 δ (p.1.toSys * Y) := by
  refine eventually_bind.2 (((eventually_ge_atTop {⟨Y, y⟩}).prod_mk (Ioo_mem_nhdsGT d)).mono fun q ⟨m, z, l⟩ p ⟨_, u, h⟩ => ?_)
  have h := h ⟨Y, y⟩ (by simpa using m)
  exact ⟨le_trans (by gcongr) h.le, le_trans (by gcongr) (h.ge.trans (by gcongr))⟩

omit [Complete F] in
theorem level_exists {P : LatticeSystem F E → ℝ → Prop} (h : ∀ᶠ p in level e, P p.1 p.2) : ∃ 𝒴 : Finset (Sys F), ∃ δ > 0, (∀ Y ∈ 𝒴, Y.Over k ⊤) ∧
    ∀ X : LatticeSystem F E, X.Good e → ∀ u > 0, (∀ Y ∈ 𝒴, IsLevel k u δ (X.toSys * Y)) → P X u :=
  let ⟨q, h, p⟩ := ((eventually_bind.1 h).and (eventually_mem_nhdsWithin.prod_inr _)).exists
  ⟨q.1.map (.subtype _), _, p, Finset.forall_mem_map.2 fun Y _ => Y.2, fun X x u p l => h (a := (X, u)) ⟨x, p, Finset.forall_mem_map.1 l⟩⟩

theorem level_rk (pk : k.HasPackings) (c : R.Countable) (x : X.toSys.Over k ⊤) {Y : F.Sub ι} (o : On Rᶜ Y) (z : 0 < η) :
    ∀ᶠ p in level e, ∀ s : Space e R p.2 (p.1 * X), |rk (s.matrixValuedPoint₂ Y) - rk Y| ≤ η := by
  obtain ⟨Z, y, h⟩ := exists_test pk c o
  have t : 0 ≤ Nat.card ι - rk Y := sub_nonneg.2 (rk_le_card Y)
  obtain ⟨δ, d, small⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)) (nhdsWithin_le_nhds
    (ContinuousAt.eventually_lt (f := fun δ : ℝ => 12 * δ * (Nat.card ι - rk Y)) (g := fun _ => η) (by fun_prop) (by fun_prop) (by simpa)))).exists
  filter_upwards [level_mul x d.1, level_mul (x.mul y) d.1] with p a b s
  have h := h s.mem s.sites_R.1 s.sites_R.2.1 s.pos d (by rwa [← LatticeSystem.toSys_latticeSystemMk (M := s.M), s.eq, map_mul, mul_assoc])
  rw [← Space.rel, ← s.size_mul_corank_matr_eq_excess o, abs_le] at h
  obtain ⟨lo, hi⟩ := abs_le.1 (s.abs_size d (by rwa [map_mul]))
  have := mul_nonneg s.pos.le (exc_nonneg s.N s.A); have := d.1
  have v : p.2 * exc s.N s.A ≤ 2 * s.size := by nlinarith [d.2]
  refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_of_lt small) <;> refine le_of_mul_le_mul_left ?_ s.size_pos
  · linear_combination h.2 + (Nat.card ι - rk Y) * lo + 6 * δ * (Nat.card ι - rk Y) * v
  · linear_combination h.1 + (Nat.card ι - rk Y) * hi + 6 * δ * (Nat.card ι - rk Y) * v

end SteinbergRankThree.Gauss.Sections
