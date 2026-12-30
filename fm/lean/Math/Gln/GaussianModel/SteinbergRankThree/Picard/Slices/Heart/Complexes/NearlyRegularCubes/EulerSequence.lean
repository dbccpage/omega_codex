import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.NearlyRegularCubes.CohomologyRanks
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Twists

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes.Step
open CategoryTheory Limits Maass.Varieties.Printed.Divisors.Hall

variable {ι 𝒜 : Type} [SmallCategory 𝒜] [Abelian 𝒜]

theorem sum_coh_le (M : Deg ι ⥤ 𝒜) (s : Finset ℤ) (j : ℤ) (d : (Deg ι ⥤ 𝒜) → ℝ) (p : 0 ≤ d M) (i : ∀ N, (N ≅ M) → d N = d M) (z : ∀ N, IsZero N → d N ≤ 0) :
    ∑ n ∈ s, d (coh (n + j) (single.obj M)) ≤ d M := by
  refine (Finset.sum_le_sum (g := fun n => if n = -j then d M else 0) fun n _ => ?_).trans (by rw [Finset.sum_ite_eq']; split <;> simp [p])
  split
  · rw [show n + j = 0 by omega]; exact (i _ (cohIso _ _ ≪≫ HomologicalComplex.singleObjHomologySelfIso ..)).le
  · exact z _ ((HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega)).of_iso (cohIso ..))

variable [DecidableEq ι] [Ranked 𝒜] {a b c : ι → ℕ} {k : ι} (e : a + Pi.single k 1 = b) (f : b + Pi.single k 1 = c) {M N : Deg ι ⥤ 𝒜}

def first (M : Deg ι ⥤ 𝒜) : ℝ := ran (biprod.lift (M.map (Deg.x e 0)) (M.map (Deg.x e 1)))

def second (M : Deg ι ⥤ 𝒜) : ℝ := ran (biprod.desc (M.map (Deg.x e 1)) (-M.map (Deg.x e 0)))

theorem first_eq (u : N ⟶ M) [IsIso (u.app ⟨a⟩)] [IsIso (u.app ⟨b⟩)] : first e N = first e M :=
  ran_iso (u.app _) (biprod.map (u.app _) (u.app _)) (by ext <;> simp)

theorem second_eq (u : N ≅ M) : second e N = second e M := ran_iso (biprod.map (u.hom.app _) (u.hom.app _)) (u.hom.app _) (by ext <;> simp)

theorem second_le (u : N ⟶ M) [IsIso (u.app ⟨a⟩)] : second e M ≤ ran (u.app ⟨b⟩) :=
  (ran_iso (biprod.map (u.app _) (u.app _)) (𝟙 _) (by ext <;> simp)).ge.trans (ran_le_right (biprod.desc (N.map (Deg.x e 1)) (-N.map (Deg.x e 0))) _)

theorem first_add_second (M : Deg ι ⥤ 𝒜) : first e M + second f M ≤ 2 * rank (M.obj ⟨b⟩) := by
  have : Deg.x e 0 ≫ Deg.x f 1 = Deg.x e 1 ≫ Deg.x f 0 := Deg.hom_ext (add_comm ..)
  rw [two_mul, ← rank_biprod]
  exact sylvester _ _ (by rw [biprod.lift_desc, Preadditive.comp_neg, ← M.map_comp, this, M.map_comp, add_neg_cancel])

theorem ran_map_lift {X Y : CochainComplex 𝒜 ℤ} (F : CochainComplex 𝒜 ℤ ⥤ 𝒜) [F.Additive] (u v : X ⟶ Y) :
    ran (F.map (biprod.lift u v)) = ran (biprod.lift (F.map u) (F.map v)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [← biprod.map_lift_mapBiprod, ran_comp_mono]

theorem rank_obj_biprod (X : CochainComplex 𝒜 ℤ) (F : CochainComplex 𝒜 ℤ ⥤ 𝒜) [F.Additive] : rank (F.obj (X ⊞ X)) = 2 * rank (F.obj X) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [rank_iso (F.mapBiprod X X), rank_biprod, two_mul]

open HomologicalComplex in
theorem rank_third {S : ShortComplex (CochainComplex 𝒜 ℤ)} (h : S.ShortExact) (n : ℤ) :
    rank (S.X₃.homology n) = rank (S.X₂.homology n) - ran (homologyMap S.f n) + (rank (S.X₁.homology (n + 1)) - ran (homologyMap S.f (n + 1))) := by
  linarith [ran_add_ran (h.homology_exact₁ n (n + 1) rfl), ran_add_ran (h.homology_exact₂ n), ran_add_ran (h.homology_exact₃ n (n + 1) rfl)]

variable [Fintype ι] {P : ModuleCochainComplex₂ ι 𝒜} (r : ∀ n, Reg c (P.X n))
include r f

theorem rank_coh (n : ℤ) :
    rank ((coh n P).obj ⟨c⟩) = 2 * rank ((coh n P).obj ⟨b⟩) - first e (coh n P) + (rank ((coh (n + 1) P).obj ⟨a⟩) - first e (coh (n + 1) P)) := by
  obtain ⟨_, h⟩ := shortExact_euler r e f le_rfl
  let F := HomologicalComplex.homologyFunctor 𝒜 (.up ℤ)
  exact (rank_third h n).trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) (rank_obj_biprod _ (F n)) (ran_map_lift (F n) ..)) (congrArg _ (ran_map_lift (F _) ..)))

theorem sum_gap_le (g : P ⟶ single.obj M) (_ : QuasiIso ((piece a).map g)) (_ : QuasiIso ((piece b).map g)) (s : Finset ℤ) {η : ℝ}
    (h : rank (M.obj ⟨a⟩) + 2 * rank (M.obj ⟨b⟩) + rank (M.obj ⟨c⟩) ≤ 2 * first e M + 2 * second f M + η) : ∑ n ∈ s, gap g c n ≤ η := by
  have p (N : Deg ι ⥤ 𝒜) : 0 ≤ first e N ∧ 0 ≤ second f N := ⟨ran_nonneg _, ran_nonneg _⟩
  have h₁ := sum_coh_le M s (1 + 1) (fun N => rank (N.obj ⟨a⟩) - first e N) (sub_nonneg.2 (ran_le _))
    (fun N u => by rw [first_eq e u.hom, rank_iso (u.app _)]) fun N z => by linarith [p N, rank_zero (z.obj ⟨a⟩)]
  have h₂ := sum_coh_le M s 1 (fun N => 2 * rank (N.obj ⟨b⟩) - (first e N + second f N)) (sub_nonneg.2 (first_add_second e f M))
    (fun N u => by rw [first_eq e u.hom, second_eq f u, rank_iso (u.app _)]) fun N z => by linarith [p N, rank_zero (z.obj ⟨b⟩)]
  have h₃ := sum_coh_le M s 0 (fun N => rank (N.obj ⟨c⟩) - second f N) (sub_nonneg.2 (ran_le_target _))
    (fun N u => by rw [second_eq f u, rank_iso (u.app _)]) fun N z => by linarith [p N, rank_zero (z.obj ⟨c⟩)]
  have t := add_le_add (add_le_add h₁ h₂) h₃
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at t
  refine (Finset.sum_le_sum fun n _ => ?_).trans (t.trans (by linarith))
  rw [gap, rank_coh e f r, first_eq e (cohMap _ g), first_eq e (cohMap _ g), rank_iso (asIso ((cohMap _ g).app ⟨a⟩)),
    rank_iso (asIso ((cohMap _ g).app ⟨b⟩)), add_zero, ← add_assoc n]
  linarith only [second_le f (cohMap n g), second_le f (cohMap (n + 1) g)]

end SteinbergRankThree.Picard.Slices.Cubes.Step
