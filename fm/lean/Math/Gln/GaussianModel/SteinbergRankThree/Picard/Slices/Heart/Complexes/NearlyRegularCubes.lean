import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.NearlyRegularCubes.EulerSequence

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Triangles

namespace Step

variable {ι 𝒜 : Type} [SmallCategory 𝒜] [Abelian 𝒜]

def addIso (a b : ι → ℕ) : Deg.add b ⋙ Deg.add a ≅ Deg.add (a + b) :=
  NatIso.ofComponents (fun _ => ⟨⟨0, fun _ => by simp; omega⟩, ⟨0, fun _ => by simp; omega⟩, rfl, rfl⟩) fun _ => Deg.hom_ext (add_comm ..)

variable [DecidableEq ι]

def vertex (c : Finset ι) : Cube ι := ⟨⟨corner c⟩, fun k => by dsimp [corner]; split <;> omega⟩

variable [Fintype ι]

theorem exists_resolution (Y : ModuleCochainComplex₂ ι 𝒜) :
    ∃ (P : ModuleCochainComplex₂ ι 𝒜) (g : P ⟶ Y), (∀ W n, Reg W (P.X n)) ∧ cls (loc.obj P) = cls (loc.obj Y) ∧ ∀ a ≤ 1, QuasiIso ((piece a).map g) :=
  let ⟨P, e, g, r, h⟩ := exists_regular (𝟙 (loc.obj Y))
  ⟨P, g, r, cls_eq.2 ⟨e⟩, (isIso_loc g).1 (by rw [h]; infer_instance)⟩

theorem exists_eq_loc (E : Cls (Der ι 𝒜)) : ∃ P : ModuleCochainComplex₂ ι 𝒜, (∀ W n, Reg W (P.X n)) ∧ cls (loc.obj P) = E := by
  obtain ⟨X, rfl⟩ := cls_surjective E
  obtain ⟨P, e, _, r, -⟩ := exists_regular (Y := HomologicalComplex.zero) (B := X) 0
  exact ⟨P, r, cls_eq.2 ⟨e⟩⟩

variable [Ranked 𝒜]

theorem r_corner (c : Finset ι) (n : ℤ) (E : Cls (Der ι 𝒜)) : (betti ⟨⟨0⟩, fun _ => Nat.zero_le _⟩).r n ((corner c : ι → ℤ) +ᵥ E) = (betti (vertex c)).r n E := by
  obtain ⟨P, r, rfl⟩ := exists_eq_loc E
  have : (corner c : ι → ℤ) = fun k => ((corner c k : ℕ) : ℤ) := by ext; simp [corner]
  rw [this, vadd_cls (r _), r_loc, r_loc]
  exact congrArg (fun a => rank ((coh n P).obj ⟨a⟩)) (zero_add _)

def loose : Loose (Cls (Der ι 𝒜)) ι where
  toBetti := betti ⟨⟨0⟩, fun _ => Nat.zero_le _⟩
  tri := tri_vadd
  shift_vadd := shift_vadd
  vadd_zero := vadd_zero
  euler := euler
  cut m E := let ⟨A, Q, t, h⟩ := exists_cut m E; ⟨A, Q, t, fun c => by simpa only [r_corner] using h (vertex c)⟩
  halves k E := by
    obtain ⟨Y, -, rfl⟩ := exists_eq_loc E
    obtain ⟨P, g, h⟩ := exists_half k Y
    obtain ⟨N, t, e⟩ := exists_cone g
    refine ⟨_, N, t, fun c n => ?_⟩
    rw [r_corner, r_corner, e, r_loc]
    exact ⟨fun m => Maass.Varieties.Printed.Divisors.Hall.rank_zero ((h _ (vertex c).2).1 (ite_eq_right m) n).isZero_homology,
      fun m => gap_eq_zero g ((h _ (vertex c).2).2 (ite_eq_left m)) n⟩

theorem loose_r (c : Finset ι) (n : ℤ) (E : Cls (Der ι 𝒜)) : loose.r n ((corner c : ι → ℤ) +ᵥ E) = (betti (vertex c)).r n E := r_corner ..

theorem isModule {D : ι → ℕ} {η : ℝ} (p : 0 ≤ η) {M : Deg ι ⥤ 𝒜} (h : Near D η M) :
    loose.IsModule D (fun a => cls (loc.obj (single.obj ((tw a).obj M)))) (fun a => rank (M.obj ⟨a⟩)) η where
  r_eq c := by rw [loose_r, r_loc]; exact rank_iso ((cohIso _ _ ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ ((tw 0).obj M)).app _)
  pure a c n z := by
    rw [loose_r, r_loc]
    exact Maass.Varieties.Printed.Divisors.Hall.rank_zero (((HomologicalComplex.isZero_single_obj_homology _ _ _ _ z).of_iso (cohIso ..)).obj _)
  step := by
    rintro a _ k rfl l
    obtain ⟨P, g, r, e, q⟩ := exists_resolution (single.obj ((tw a).obj M))
    obtain ⟨N, t, n⟩ := exists_cone ((twist (Pi.single k 1)).map g)
    refine ⟨N, ?_, fun c s => ?_⟩
    · have : (Pi.single k 1 : ι → ℤ) = fun j => ((Pi.single k 1 : ι → ℕ) j : ℤ) := by ext; simp [Pi.single_apply]
      rw [← e, this, vadd_cls (r _)]
      exact (congrArg (Tri _ · N) (cls_eq.2 ⟨loc.mapIso ((HomologicalComplex.singleMapHomologicalComplex (tw (Pi.single k 1)) _ _).app ((tw a).obj M) ≪≫
        single.mapIso (Functor.isoWhiskerRight (addIso a (Pi.single k 1)) M))⟩)).mp t
    simp only [loose_r, n]
    obtain ⟨⟨v⟩, u : v ≤ 1⟩ := vertex c
    change ∑ n ∈ s, gap g (v + Pi.single k 1) n ≤ η
    by_cases z : v k = 0
    · exact (Finset.sum_eq_zero fun n _ => gap_eq_zero g (q _ fun j => by by_cases e : j = k; simp [e, z]; simpa [e] using u j) n).trans_le p
    obtain ⟨w, e⟩ : ∃ w, w + Pi.single k 1 = v := ⟨v - Pi.single k 1, funext fun j => by by_cases e : j = k <;> simp [e]; omega⟩
    exact sum_gap_le e rfl (r _) g (q _ ((le_self_add.trans e.le).trans u)) (q _ u) s (@h k (w + a) (v + a) (v + Pi.single k 1 + a)
      (by rw [add_right_comm, e]) (add_right_comm ..) fun j => by have := u j; have := l j; simp only [Pi.add_apply] at *; omega)

end Step

variable (ι 𝒜 : Type) [Fintype ι] [DecidableEq ι] [SmallCategory 𝒜] [Abelian 𝒜] [Ranked 𝒜]

theorem exists_loose : ∃ O : Loose (Cls (Der ι 𝒜)) ι, ∀ D, ∀ η ≥ 0, ∀ M : Deg ι ⥤ 𝒜, Near D η M →
    O.IsModule D (fun a => cls (loc.obj (single.obj ((tw a).obj M)))) (fun a => rank (M.obj ⟨a⟩)) η := ⟨Step.loose, fun _ _ p _ => Step.isModule p⟩

end SteinbergRankThree.Picard.Slices.Cubes
