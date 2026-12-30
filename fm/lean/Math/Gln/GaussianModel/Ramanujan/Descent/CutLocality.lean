import Gln.GaussianModel.Ramanujan.Descent.GhostMap
import Gln.GaussianModel.Ramanujan.Descent.LargeModules
import Gln.GaussianModel.Ramanujan.Descent.SupportedModules

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing Axes Axes.Large Lines
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [NeZero r] {s : Scale r} {X Y : 𝔸.Large R} {A : 𝔸.Mod R} {x : Subring.center B}
  {n : ℕ} {σ : Stability (𝔸.Mod R)}

theorem Tame.tame_of_cohomology_length (neg : ∀ a, ∀ j < 0, X.hl a j = 0) (fin : ∀ a, X.hl a 0 ≠ ∞) : Tame s X :=
  ⟨Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => neg _ _ j.2, ENNReal.sum_ne_top.2 fun _ _ => by rw [tsum_singleton]; exact fin _⟩

theorem hrank_cone_eq_zero (l : A.obj ⟶ X) (low : (s.lines R).below 1 ((FinPart.map (𝔸.U R)).obj A))
    (up : (s.lines R).Upper (1 / 4) ((𝔸.U R).obj (cone l))) (hx : x.1 ∈ 𝒜 (n • 𝔸.h)) (small : r * n ≤ s.v) (b₀ : 0 ≤ s.b₀)
    (range : ∀ a (j : ℤ), j < 0 ∨ r < j → X.hl a j = 0) (fin : ∀ a, X.hl a 0 ≠ ∞)
    (ghost : ∀ b : ℕ, ∀ j > 0, hrank (times x (n • 𝔸.h) X) (b • 𝔸.h) j = 0) :
    (𝔸.U R).map (times (x ^ r) (r • n • 𝔸.h) (cone l)) = 0 := by
  have := s.pos; have := s.le
  have step (i : ℕ) (h : i ≤ r) : VanishesIntoDegreesAbove s.b₀ (r - i) ((𝔸.U R).map (times (x ^ i) (i • n • 𝔸.h) X)) := by
    induction i with
    | zero =>
      exact .of_source (fun a m j h => cohomologyLength_underlying_eq_zero s (J := Ioi (r : ℤ))
        (Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => range _ _ (.inr j.2)) (.inl rfl) m (by simpa using h)) _
    | succ i ih =>
      rw [pow_succ, times_mul (x := x ^ i) (SetLike.pow_mem_graded i hx) x (succ_nsmul' _ i).symm, Functor.map_comp, Nat.cast_succ, ← sub_sub]
      refine (ih (by omega)).comp fun a m => nonpos_iff_eq_zero.1 ((hrank_U_le s _ (.inl rfl) m _).trans_eq
        (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b m => ?_)))
      lift b to ℕ using b₀.trans (Finset.mem_Icc.1 m).1
      rw [hrank_comp_iso, hrank_twist, natCast_zsmul, smul_smul, ← add_smul]; exact ghost _ _ (by omega)
  have high : (s.lines R).Upper (1 / 4 - s.ε) ((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj (cone l))) := by
    rw [smul_smul, ← natCast_zsmul]
    exact (upper_twist (s.turns_lines R (n := -(r * n : ℕ)) (by rw [abs_neg]; exact_mod_cast small)).below (by rw [neg_smul, neg_add_cancel]) up).of_iso
      ((𝔸.twistU R (r * n : ℕ)).app _).symm
  have tame : Tame s ((𝔸.twist R (r • n • 𝔸.h)).obj X) := .tame_of_cohomology_length (by simp +contextual [range]) (by simp [fin])
  obtain ⟨M, V, u, q, t, le, ge⟩ := exists_trunc s.b₀ 0 ((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj X))
  have hl a (m : a ∈ box r s.b₀) j : M.hl a j = ({0} : Set ℤ).indicator (((𝔸.U R).obj ((𝔸.twist R (r • n • 𝔸.h)).obj X)).hl a) j := by
    rw [cohomologyLength_trunc_left t.isExt le ge m]
    obtain h | rfl | h := lt_trichotomy j 0
    exacts [by simp [h.ne, cohomologyLength_underlying_eq_zero s tame.neg (.inl rfl) m h], by simp, by simp [h.ne', h.not_ge]]
  have finite : isFin _ M := (esize_le_hsum s (j := 0) (.inl rfl) (fun a m j h => by simp [hl a m, h.ne]) le hl).trans_lt
    (ENNReal.mul_lt_top (by simp) tame.fin.lt_top)
  obtain ⟨v, e⟩ := t.lift _ (step r le_rfl V q (by simpa using ge))
  refine ((tri_cone l).map (𝔸.U R)).cancel_right
    ((Perp.shift_iff 1).2 (high.shift (θ := 1) (-1) (by push_cast; linarith [pi_gt_three]) _ low)) ?_
  rw [← Functor.map_comp, times_comm, Functor.map_comp, ← e, Category.assoc, high ⟨M, finite⟩ (s.below_of_box le) (u ≫ _), comp_zero, comp_zero]

theorem exists_lift_of_near (h : Standard s σ) (a : Tame s X) (b : Tame s Y) {f : X ⟶ Y} (near : Near s f 0) (low : σ.below (3 / 4) A)
    (u : A.obj ⟶ Y) : ∃ v, v ≫ f = u := by
  obtain ⟨a⟩ := a.nonempty_low h
  obtain ⟨b⟩ := b.nonempty_low h
  obtain ⟨u, rfl⟩ := upper_lift b.upper low.mono u
  obtain ⟨v, rfl⟩ := (tri_cone (a.map b f)).lift u
    (low.perp (isZero_lo.1 (σ.isNorm.isZero ((a.mass_lo_le h b le_rfl near).trans_eq (mul_zero _)))) le_rfl _)
  exact ⟨v.hom ≫ a.i, by simp⟩

theorem off_cone (h : Standard s σ) {M N : GrMod 𝒜 (ModuleCat.{0} R)} (u : A.obj ⟶ (𝔸.of R).obj N) (low : σ.below (3 / 4) A)
    (up : (s.lines R).Upper (1 / 4) ((𝔸.U R).obj (cone u))) (hx : x.1 ∈ 𝒜 (n • 𝔸.h)) (small : r * n ≤ s.v) (b₀ : 0 ≤ s.b₀)
    (sat : ∀ a, IsIso ((𝔸.toH₀ R a).app N)) (fin : ∀ a, elen (N.obj a) ≠ ∞) (f : M ⟶ N) [Mono f]
    (epi : ∀ b : ℕ, b ≤ s.b₁ → Epi (f.app (b • 𝔸.h)))
    (poles : ∀ (b : ℕ) (m : N.obj (b • 𝔸.h)), ∃ (k : ℕ) (t : _), f.app _ t = N.act _ (k • n • 𝔸.h + b • 𝔸.h) (x.1 ^ k) m)
    (ghost : ∀ b : ℕ, ∀ j > 0, hrank (times x (n • 𝔸.h) ((𝔸.of R).obj M)) (b • 𝔸.h) j = 0) : Off x (cone u) := by
  have := s.pos; have := s.le; have := pi_gt_three
  have t : IsTri ((𝔸.of R).map f) ((𝔸.of R).map (cokernel.π f)) := 𝔸.isTri_of (.mk (ShortComplex.exact_cokernel f))
  have neg (M : GrMod 𝒜 (ModuleCat.{0} R)) a j (l : j < 0) := cohomologyLength_of_obj_eq_zero (𝔸 := 𝔸) M a (.inl l)
  have inj a : ((𝔸.of R).obj M).hl a 0 ≤ hrank ((𝔸.of R).map f) a 0 := by
    obtain ⟨d, t⟩ := t.inv
    grw [cohomologyLength_eq_hrank_add t, hrank_le_src d, cohomologyLength_shift₂, neg _ _ _ (by simp), zero_add]
  have fN a : ((𝔸.of R).obj N).hl a 0 ≠ ∞ := by rw [cohomologyLength_of_zero_eq_elen]; exact fin a
  have fM a := ne_top_of_le_ne_top (fN a) ((inj a).trans (hrank_le_tgt ..))
  obtain ⟨l, e⟩ := exists_lift_of_near h (.tame_of_cohomology_length (neg M) fM) (.tame_of_cohomology_length (neg N) fN) (f := (𝔸.of R).map f) (fun b m => by
    lift b to ℕ using b₀.trans m.1
    have : Epi (f.app _ ≫ (𝔸.toH₀ R (b • 𝔸.h)).app N) := epi_comp' (epi b m.2) inferInstance
    have := @imageLength_of_epi _ _ _ _ _ _ (@epi_of_epi_fac _ _ _ _ _ _ _ _ this ((𝔸.toH₀ R (b • 𝔸.h)).naturality f).symm)
    rw [natCast_zsmul, ENNReal.ofReal_zero, add_zero, two_mul]
    exact add_le_add (inj _) ((cohomologyLength_Qh_obj ..).trans ((hrank_largeLocalisation_map ..).trans this).symm).le) low u
  have ext := (ext_comp e).iso₃ t.coneIso
  have z := hrank_cone_eq_zero l (h.turns_U.below low).mono ((ext.map (𝔸.U R)).upper₁ up
    (upper_U s (Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => neg _ _ _ j.2))) hx small b₀ (fun a _ => cohomologyLength_of_obj_eq_zero M a) fM ghost
  refine .ext ext (off_of_hrank (SetLike.pow_mem_graded r hx) fun b j => ?_) (off_of fun b m => ?_)
  · have := (hrank_le_hrank_up ((𝔸.toSpace.push R).map (times (x ^ r) (r • n • 𝔸.h) (cone l))) b j).trans_eq
      ((congrArg (hrank · _ j) z).trans (hrank_zero ..))
    simpa using this
  · obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π f).app _)).1 inferInstance m
    obtain ⟨k, t, e⟩ := poles b m
    refine ⟨k, ?_⟩
    rw [← Pairing.Tot.map_of, ← Pairing.Tot.map_smul, Pairing.Tot.smul_of N (SetLike.pow_mem_graded k hx) rfl, ← e, Pairing.Tot.map_of, Pairing.Tot.of_eq_zero]
    exact congr(($(cokernel.condition f)).app _ t)

end RamanujanBound.Descent
