import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.CentredCondition

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Real
open scoped ENNReal

theorem exists_close {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (σ : Stability D) {O X H K W : D} (t : IsExt O X H) (u : IsExt K X W) (lo : σ.below 2 O) (hi : σ.above (1 / 2) H) : ∃ K' E E', IsExt K K' E ∧ IsExt E' O K' ∧
      σ.mass E + σ.mass E' ≤ 10 ^ 8 * (σ.mass (σ.hi (1 / 10) K) + σ.mass (σ.lo (-1) (W⟦(1 : ℤ)⟧))) := by
  have := pi_gt_three
  obtain ⟨⟨i, _, t⟩, _, w, u⟩ := And.intro t u
  obtain ⟨K', k, v⟩ := IsTri.cocone (w ≫ σ.hiπ (π - 1) W)
  obtain ⟨_, _, x, -⟩ := u.octahedral_cocone (σ.isTri ..) v
  obtain ⟨j, e⟩ := v.lift i (lo.perp (σ.above_hi ..) (by linarith) _)
  refine ⟨_, _, _, x.isExt, (ext_cone j).inv, ?_⟩
  have a := (ext_comp e).above₁ (hi.of_iso t.coneIso.symm) ((σ.above_hi ..).of_iso v.coneIso.symm)
  linarith [σ.isNorm.shift (cone j) (-1), σ.isNorm.shift (σ.lo (π - 1) W) 1, σ.mass_iso a.hiIso, hi_ext σ (ext_cone j).rot (1 / 4) (1 / 2), σ.mass_hi_eq_zero.2 (lo.shift 1 (θ := 1 / 4)),
    hi_ext σ x.isExt (1 / 10) (1 / 4), σ.mass_hi_le (1 / 10) (σ.lo (π - 1) W), σ.mass_iso ((σ.cuts (π - 1) W).shift 1 (θ := -1)).loIso,
    σ.mass_nonneg (σ.hi (1 / 10) K), σ.mass_nonneg (σ.lo (π - 1) W)]

theorem exists_clean (r p : ℕ) [NeZero r] : ∃ q, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ {X : i.𝔸.Mod i.c.R},
    (∀ n ∈ Icc 1 q, ∀ j < 0, X.obj.hl (n • h) j = 0) → Clean i.A (p • h) 0 X.obj := by
  obtain ⟨q, -, _, -, range⟩ := exists_range r (p + 1)
  exact ⟨q, fun i h ample X z => (range i ample).elim fun _ k =>
    (k.clean (k.above fun n m => z n (Icc_subset_Icc_left (by omega) m)).mono).mono (nef_sub ample.nef)⟩

theorem exists_mumford (r : ℕ) [NeZero r] : ∃ q, ∀ K : ℕ, ∃ C ≥ 1, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ {X : i.𝔸.Mod i.c.R} {η c},
    (∀ n ∈ Icc 1 q, side (.Ioi 0) X (n • h) ≤ η) → c - q • h ∈ i.A.nef → K • h - c ∈ i.A.nef → side (.Ioi 0) X c ≤ C * η := by
  obtain ⟨q, -, C, one, range⟩ := exists_range r 1
  refine ⟨q, fun K => ⟨cost r K * (C * C), one_le_mul_of_one_le_of_one_le (cost_one_le_constant ..) (by nlinarith), fun i h ample X η c l u v => ?_⟩⟩
  obtain ⟨τ, k⟩ := range i ample
  have := cost_twist_constant_pos r K
  grw [side_ext (τ.isExt (1 / 10) X), side_eq_zero (J := .Ioi 0) fun _ => k.no_pos (τ.below_lo ..).mono u, side_le_row,
    row_le ample.nef (K := K) ((Dom.of_nef (by simpa using add_mem u (nsmul_mem ample.nef q)) v).congr (e' := rfl)), k.le_mass, k.hi_le l]
  linarith only

def spaceU {r : ℕ} [NeZero r] {R : Type} [Ring R] [BigLength R] (Y : (space r).Mod R) : (FinPart.map ((space r).U R)).obj Y ≅ (FinPart.map (Axes.up r R)).obj Y :=
  ObjectProperty.isoMk _ ((Axes.up r _).mapIso ((Hom.pushId (space r).toSpace _ (by simp) fun x => RingHom.congr_fun
    (MvPolynomial.ringHom_ext' (g := .id _) (Subsingleton.elim ..) (by simp)) x).app Y.obj))

set_option maxHeartbeats 800000 in
theorem exists_low (r p : ℕ) [NeZero r] : ∃ q, ∃ C ≥ 0, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸], IsAmple i.A 𝔸.h → ∀ {X : i.𝔸.Mod i.c.R}, Clean i.A (q • 𝔸.h) 0 X.obj →
    ∃ (O W : _) (j : O ⟶ X) (w : X ⟶ W), IsTri j w ∧ (∀ n ≤ p, ∀ k < 1, W.obj.hl (n • 𝔸.h) k = 0) ∧
      ∀ η, (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 (coh 0 X) (n • 𝔸.h) ≤ η) → ∀ n ∈ Icc 1 p, side (.Ioi 0) O (n • 𝔸.h) ≤ C * η := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  obtain ⟨s, ε, b₀, hv⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ s.b₀ = p ∧ s.v = v := ⟨⟨1 / 10, by simp, le_rfl, p, v⟩, rfl, rfl, rfl⟩
  have f₀ := s.le_far; have f₁ := s.far_le; have := s.cost_one_le_constant; have := s.one_le_C
  obtain ⟨b, b₁⟩ := Int.eq_ofNat_of_zero_le (a := s.b₁) (by omega)
  obtain ⟨C, up⟩ := exists_cohomologyLength_up_le r
  obtain ⟨D, hD⟩ := ((eventually_all_finset (range p)).2 fun n _ => eventually_ge_atTop (Hall.Angles.Regular.rowBound r n)).exists
  refine ⟨b + r + 1, (C * (r + 1) + D * s.C * 10 ^ 8 * 2 * s.cost * s.K ^ 2 * #(Icc s.b₀ s.b₁)) * (2 ^ (r + 1) + 1) ^ b, by positivity, fun i 𝔸 _ ample X clean => ?_⟩
  obtain ⟨σ, st⟩ := std s hv.ge 𝔸 ample.richOfAmple.regular i.c.R
  let F := switch (𝔸 := i.𝔸) (R := i.c.R) 𝔸 ⋙ tw 𝔸 i.c.R 𝔸.h
  have rows (Y : i.𝔸.Mod i.c.R) (n : ℕ) j : Y.obj.hl (n • 𝔸.h) j ≤ ((FinPart.map (𝔸.U i.c.R)).obj (F.obj Y)).obj.hl (fun _ => n - 1) j :=
    le_trans (by simp [F, sub_smul]) (cohomologyLength_le_up ((𝔸.toSpace.push _).obj (F.obj Y).obj) (n - 1) j)
  obtain ⟨O, W, j, w, t, lo, hi⟩ := (σ.comap F).exists_isCut 1 X
  replace lo := st.turns_U.below (E := F.obj O) lo; replace hi := st.turns_U.above (E := F.obj W) hi
  refine ⟨O, W, j, w, t, fun n l k m => le_zero_iff.1 ((rows ..).trans (lines_left hi.mono (by omega) m).le), fun η reg n m => ?_⟩
  have pos := koszulHomologyLength_nonneg₂.trans (reg 1 (by simp))
  obtain ⟨L, e, sat, same, flaws⟩ := exists_ray ((switch 𝔸).obj X) 𝔸.h
  obtain ⟨K, V, x, small⟩ := exists_beilinson (b := b) (c := .ofReal η) sat (fun _ => same .. ▸ cohomologyLength_ne_top₂ ((switch 𝔸).obj X).2 _ _)
    (fun k l j p => by simpa [same, succ_nsmul'] using clean (nef_sub (m := k + 1) ample.nef) j p) fun k l =>
      ((tsum_congr (congrFun (flaws k))).trans tsum_kos).trans_le (ENNReal.ofReal_le_ofReal (by
        simpa [koszulHomologyLength_eq_of_iso (coh_switch 𝔸 0 X).some, succ_nsmul'] using reg (k + 1) (mem_Icc.2 (by omega))))
  rw [mul_assoc _ _ η]
  rw [show (2 ^ (r + 1) + 1) ^ b * ENNReal.ofReal η = .ofReal ((2 ^ (r + 1) + 1) ^ b * η) by rw [ENNReal.ofReal_mul' pos]; norm_cast] at small
  replace pos : 0 ≤ (2 ^ (r + 1) + 1) ^ b * η := by positivity
  generalize (2 ^ (r + 1) + 1) ^ b * η = η at pos small
  replace x := x.iso₂ ((isFin _).ι.mapIso (Thick.pushIso 𝔸.h ((switch 𝔸).obj X)) ≪≫ e).symm
  obtain ⟨V, rfl⟩ : ∃ V' : (space r).Mod i.c.R, V'.obj = V := ⟨⟨V, x.fin₃ K.2 ((FinPart.map (𝔸.toSpace.push _)).obj (F.obj X)).2⟩, rfl⟩
  have U := spaceU (r := r) (R := i.c.R)
  obtain ⟨K', E, E', first, second, mass⟩ := exists_close (s.lines i.c.R) (t.isExt.map (F ⋙ FinPart.map (𝔸.U _)))
    (IsExt.of_iso (B := (FinPart.map (𝔸.U _)).obj (F.obj X)) (FinPart.isExt_iff.2 (x.map (Axes.up r _))) (U K).symm (.refl _) (U V).symm) lo.mono hi.mono
  have sum {Y : (space r).Mod i.c.R} {J : Set ℤ} (l : ∀ n ≤ b, ∑' j : J, Y.obj.hl (n : ℕ) j ≤ .ofReal η) : (Y.obj.hsum s J).toReal ≤ #(Icc s.b₀ s.b₁) * η :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) <| (sum_le_card_nsmul _ _ (.ofReal η) fun n m => by
      rw [mem_Icc] at m; lift n to ℕ using (by omega); simpa using l n (by omega)).trans (by rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul])
  have h₁ := ((s.lines i.c.R).antitone_mass_hi _ (show s.ε / 2 ≤ 1 / 10 by linarith only [ε])).trans (mass_hi_U s K)
  have h₂ := (((s.lines i.c.R).mass_iso (((s.lines i.c.R).loFunctor (-1)).mapIso (((FinPart.map ((space r).U i.c.R)).commShiftIso (1 : ℤ)).app V))).ge.trans
    ((s.lines i.c.R).monotone_mass_lo _ (show -1 ≤ -s.ε / 2 by linarith only [ε]))).trans (mass_lo_U s (V⟦(1 : ℤ)⟧))
  grw [sum fun n l => (small n l).1] at h₁; grw [sum fun n l => by simpa only [Frame.homologyLength_shift] using (small n l).2] at h₂
  replace mass := mass.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 m).1
  rw [mem_Icc] at m
  have row (E : (lines r).Mod i.c.R) : side (.Ioi 0) E (fun _ => n) ≤ D * (s.C * (s.lines _).mass E) := by
    have := FinPart.norm_nonneg E
    grw [← s.norm_le_mass_lines, ← hD n (mem_range.2 m.2)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans ?_)
    convert Hall.Angles.Regular.tsum_le E n using 4; ext; simp
  have h₃ : side (.Ioi 0) O ((n + 1) • 𝔸.h) ≤ side (.Ioi 0) ((F ⋙ FinPart.map (𝔸.U _)).obj O) fun _ => n :=
    ENNReal.toReal_le_of_le_ofReal side_nonneg (ofReal_side.ge.trans' (ENNReal.tsum_le_tsum fun j => by simpa using rows O (n + 1) j))
  have h₄ : side (.Ioi 0) ((FinPart.map ((space r).U i.c.R)).obj K) (fun _ => n) ≤ C * ((r + 1) * η) := ENNReal.toReal_le_of_le_ofReal (by positivity) <| by
    refine (ENNReal.tsum_le_tsum fun j : Set.Ioi (0 : ℤ) => (cohomologyLength_congr₂ ((isFin _).ι.mapIso (U K)) ..).trans_le (up _ K.obj n j _ (by simp [Lines.mem_box]))).trans ?_
    grw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (by simp), sum_le_card_nsmul _ _ (.ofReal η) fun k l => (small (n + k) (by rw [mem_range] at l; omega)).1]
    rw [← mul_assoc, ENNReal.ofReal_mul' pos, card_range, nsmul_eq_mul, ← mul_assoc]; norm_cast
  grw [h₃, side_ext second, side_ext first, h₄, row E, row E']
  linarith only [mul_le_mul_of_nonneg_left mass (show 0 ≤ D * s.C by positivity)]

end FormsAsCovers.Summit.Robustness.Ranks
