import Gln.GaussianModel.Varieties.CycleClasses.ApproximateResolution
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Strictification

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Limits Filter Cut Family

variable {k R σ ι : Type} {I : Type*} [Field k] [Ring R] [Algebra k R] {X : Variety k} {o : Order I} {x : I → X.System σ}

section
variable {c : ComplexShape ι} (K : HomologicalComplex (X.Rep R) c) {p q : ι}

theorem exact_cycles (h : c.next p = q) : Injective (K.iCycles p).hom ∧ Exact (K.iCycles p).hom (K.d p q).hom :=
  ⟨(mono_rep _).1 inferInstance, (exact_rep ⟨_, _, K.iCycles_d p q⟩).1 (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel p q h))⟩

theorem exact_opcycles (h : c.prev q = p) : Exact (K.d p q).hom (K.pOpcycles q).hom ∧ Surjective (K.pOpcycles q).hom :=
  ⟨(exact_rep ⟨_, _, K.d_pOpcycles p q⟩).1 (ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel p q h)), (epi_rep _).1 inferInstance⟩

theorem exact_π (h : c.prev q = p) : Exact (K.toCycles p q).hom (K.homologyπ q).hom ∧ Surjective (K.homologyπ q).hom :=
  ⟨(exact_rep ⟨_, _, K.toCycles_comp_homologyπ p q⟩).1 (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel p q h)), (epi_rep _).1 inferInstance⟩

theorem exact_ι (h : c.next p = q) : Injective (K.homologyι p).hom ∧ Exact (K.homologyι p).hom (K.fromOpcycles p q).hom :=
  ⟨(mono_rep _).1 inferInstance, (exact_rep ⟨_, _, K.homologyι_comp_fromOpcycles p q⟩).1 (ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel p q h))⟩

theorem exact_from (h : c.prev q = p) : Exact (K.fromOpcycles p q).hom (K.pOpcycles q).hom ∧ Surjective (K.pOpcycles q).hom :=
  (exact_opcycles K h).imp_left fun e => (exact_opcycles K rfl).2.comp_exact_iff_exact.1 (by rwa [← K.p_fromOpcycles] at e)

variable [Norm R] [Neumann R] [∀ p, Spaced (K.X p)]

instance : Spaced (K.cycles p) := spaced_ker _ _ (exact_cycles K rfl).1 (exact_cycles K rfl).2
instance : Spaced (K.opcycles p) := spaced_coker _ _ (exact_opcycles K rfl).1 (exact_opcycles K rfl).2
instance : Spaced (K.homology p) := spaced_ker _ _ (exact_ι K rfl).1 (exact_ι K rfl).2

theorem dim_homology (h : c.next p = q) (g) : dim (K.homology p) g = dim (Rep.ker (K.fromOpcycles p q)) g := by
  have := linearMapRealRank_add_of_exact (Rep.part_exact (exact_ι K h).2 g)
  rw [linearMapRealRank_of_injective (Rep.part_injective (exact_ι K h).1 g)] at this
  exact (eq_sub_of_add_eq this).trans (dim_ker ..).symm

end

variable [Norm R] [Neumann R]

private theorem good_left {A B C : X.Rep R} {u : A ⟶ B} {v : B ⟶ C} {g h} (a : X.Ample h) (i : Injective u.hom) (e : Exact u.hom v.hom)
    (s : ∀ n : ℕ, Surjective (v.part (g + n • h))) (b : B.Good g) (c : C.Good g) : A.Good g :=
  Mod.good₁ (f := u.mod) (g := (Rep.toImage v).mod) i (fun m => Subtype.ext_iff.trans (e m)) v.hom.surjective_rangeRestrict b <|
    (good_of_ray (Rep.fromImage v) a fun n => ⟨Rep.part_injective Subtype.val_injective _, .of_comp (g := (Rep.toImage v).part _) (s n)⟩).2 c

private theorem good_right {A B C : X.Rep R} {u : A ⟶ B} {v : B ⟶ C} {g h} (a : X.Ample h) (i : ∀ n : ℕ, Injective (u.part (g + n • h))) (e : Exact u.hom v.hom)
    (s : Surjective v.hom) (b : A.Good g) (c : B.Good g) : C.Good g :=
  Mod.good₃ (f := (Rep.fromImage u).mod) (g := v.mod) Subtype.val_injective (fun m => (e m).trans (Set.ext_iff.1 Subtype.range_val m).symm) s
    ((good_of_ray (Rep.toImage u) a fun n => ⟨.of_comp (f := (Rep.fromImage u).part _) (i n), Rep.part_surjective u.hom.surjective_rangeRestrict _⟩).1 b) c

variable [X.Projective]

theorem spaced_H {E : Cx X R} (f : isFin _ E) (p) : Spaced ((Cx.H X R p).obj E) := ⟨fun g => have h := Cx.space_H (Cx.cohomologyLength_ne_top f g p); ⟨h.1, h.2⟩⟩

theorem toReal_hl_eq_dim_homology {K : CochainComplex (X.Rep R) ℤ} {g} (h : ∀ n, (K.X n).Good g) (p) : (((Cx.Q X R).obj K).hl g p).toReal = dim (K.homology p) g :=
  congrArg _ (Cx.cohomologyLength_eq_length_homology h p)

abbrev sections (E : I → Cx X R) (f : ∀ i, isFin _ (E i)) : Family X R I := { obj i := (Cx.H X R 0).obj (E i), spaced i := spaced_H (f i) 0 }

theorem near_sections (K : I → CochainComplex (X.Rep R) ℤ) [∀ i p, Spaced ((K i).X p)] (f) (h : ∀ᶠ j : ℤ in atTop, ∀ i p, ((K i).X p).Good (j • (x i).deg)) :
    Near o x ⟨fun i => (K i).homology 0⟩ (sections (fun i => (Cx.Q X R).obj (K i)) f) :=
  .of_ray (fun i => (Cx.toH X R 0).app (K i)) (h.mono fun _ h i => Cx.toCohomology_part_bijective (h i))

variable (o x) in
def Faint (E : I → Cx X R) (p : ℤ) : Prop := ∀ᶠ j : ℤ in atTop, o fun i => ((E i).hl (j • (x i).deg) p).toReal

theorem exists_res (amp : ∀ i, X.Ample (x i).deg) {E : I → Cx X R} (f : ∀ i, isFin _ (E i)) {m : ℕ}
    (z : ∀ᶠ j : ℤ in atTop, ∀ i, ∀ p : ℤ, 0 < p ∨ p < -m → (E i).hl (j • (x i).deg) p = 0) (low : ∀ p < 0, Faint o x E p) :
    ∃ M, Res o x (m + 1) M (fun i => (E i).cl) ∧ Near o x M (sections E f) := by
  open ZeroObject in
  choose K _ iso _ sh reg using fun i => (OfSheaves.zero (isZero_zero (CochainComplex (X.Rep R) ℤ))).exists_map 0 (f i) (amp i) 0
  have sp (i p) : Spaced ((K i).X p) := ⟨fun g => ((sh i).sheaf p |>.space 0 g).congr
    (LinearEquiv.ofBijective (((K i).X p).toH.part g) ⟨Rep.part_injective (reg i p).2.1 g, Rep.part_surjective (reg i p).2.2 g⟩).symm⟩
  have good : ∀ᶠ j : ℤ in atTop, ∀ i p, ((K i).X p).Good (j • (x i).deg) := (eventually_ge_atTop 0).mono fun j l i p => by
    lift j to ℕ using l
    exact (Mod.good_congr ((K i).X p).toH.mod (reg i p).2).2 (by simpa using ((reg i p).1 j).good)
  have H : ∀ᶠ j : ℤ in atTop, ∀ i p, ((E i).hl (j • (x i).deg) p).toReal = dim ((K i).homology p) (j • (x i).deg) :=
    good.mono fun j h i p => by rw [← Cx.cohomologyLength_congr (iso i), toReal_hl_eq_dim_homology (h i)]
  obtain ⟨j₀, h₀⟩ := eventually_atTop.1 (good.and (H.and z))
  have nul (i) (p : ℤ) (l : 0 < p ∨ p < -m) (j) (le : j₀ ≤ j) (n : ℕ) : Subsingleton (((K i).homology p).Part (j • (x i).deg + n • (x i).deg)) := by
    obtain ⟨-, a, b⟩ := h₀ (j + n) (by omega)
    rw [← natCast_zsmul, ← add_smul, ← realDim_eq_zero_iff (R := R), ← dim, ← a, b i p l]; rfl
  have key (i) : ∃ φ : ℤ → ClassSpace X R, (∀ p, φ p = (-1 : ℝ) ^ p • ((K i).X p).cl + φ (p + 1)) ∧
      ((∀ j ≥ j₀, ((K i).cycles 0).Good (j • (x i).deg)) ∧ φ 0 = (-1 : ℝ) ^ (0 : ℤ) • ((K i).cycles 0).cl) ∧
      ∀ p : ℤ, p ≤ -m → (∀ j ≥ j₀, ((K i).opcycles p).Good (j • (x i).deg)) ∧ (E i).cl - φ (p + 1) = (-1 : ℝ) ^ p • ((K i).opcycles p).cl := by
    obtain ⟨N, zero⟩ := (sh i).bounded
    have sheaf {M : X.Rep R} [Spaced M] (h : ∀ j ≥ j₀, M.Good (j • (x i).deg)) : M.IsSheaf :=
      EventuallyRegularSections.isSheaf (x := fun _ : Unit => x i) (M := ⟨fun _ => M⟩) (fun _ => amp i) (eventually_atTop.2 ⟨j₀, fun j l _ => h j l⟩) ()
    have triv {M : X.Rep R} (h : IsZero M) : (∀ g, M.Good g) ∧ M.cl = 0 :=
      have := isZero_rep.1 h
      have n : X.Null M := fun m => Subsingleton.elim 0 m ▸ zero_mem _
      ⟨fun _ => (Mod.good_of_null n).2 (Subsingleton.elim ..), ClassSpace.cl_of_null n⟩
    let φ (p : ℤ) := ∑ q ∈ .Icc p N, (-1 : ℝ) ^ q • ((K i).X q).cl
    have step (p) : φ p = (-1 : ℝ) ^ p • ((K i).X p).cl + φ (p + 1) := by
      obtain l | l := le_or_gt p N
      · simp only [φ, ← Finset.insert_Icc_add_one_left_eq_Icc l]; exact Finset.sum_insert (by simp)
      · simp [φ, l, l.trans (lt_add_one p), (triv (zero p (l.trans_le (le_abs_self p)))).2]
    refine ⟨φ, step, ?_, fun p => ?_⟩
    · suffices ∀ p ≤ (N + 1 : ℤ), 0 ≤ p → (∀ j ≥ j₀, ((K i).cycles p).Good (j • (x i).deg)) ∧ φ p = (-1 : ℝ) ^ p • ((K i).cycles p).cl from this 0 (by omega) le_rfl
      intro p l
      induction p, l using Int.leInductionDown with
      | base => have := triv ((zero (N + 1) (by grind)).of_mono ((K i).iCycles _)); simp [this.1, this.2, φ]
      | pred p _ ih =>
        intro l
        obtain ⟨a, b⟩ := ih (by omega)
        obtain ⟨inj, e⟩ := exact_cycles (K i) (p := p - 1) (q := p) (by simp)
        rw [← (K i).toCycles_i] at e
        replace e := (exact_cycles (K i) rfl).1.comp_exact_iff_exact (g := ((K i).toCycles (p - 1) p).hom) |>.1 e
        have s (j le n) (c) := (Rep.part_exact (exact_π (K i) (p := p - 1) (q := p) (by simp)).1 _ c).1 ((nul i p (by omega) j le n).elim ..)
        have g (j le) := good_left (amp i) inj e (s j le) ((h₀ j le).1 ..) (a j le)
        refine ⟨g, ?_⟩
        rw [step, sub_add_cancel, b, (Rep.Short.of_ray _ _ (amp i) fun n => ⟨Rep.part_injective inj _, Rep.part_exact e _, s j₀ le_rfl n⟩).cl (sheaf g) (sheaf a),
          zpow_sub_one₀ (by simp), inv_neg_one]
        module
    · have base (p : ℤ) (l : p < -N) : (∀ j ≥ j₀, ((K i).opcycles p).Good (j • (x i).deg)) ∧ (E i).cl - φ (p + 1) = (-1 : ℝ) ^ p • ((K i).opcycles p).cl := by
        have := triv ((zero p (by grind)).of_epi ((K i).pOpcycles _))
        rw [this.2, smul_zero, sub_eq_zero, ← Cx.cl_congr (iso i), (sh i).cl]
        exact ⟨fun _ _ => this.1 _, finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun q n => by rw [(triv (zero q (by grind))).2, smul_zero])⟩
      obtain l | l := lt_or_ge p (-N - 1)
      · exact fun _ => base p (by omega)
      induction p, l using Int.leInduction with
      | base => exact fun _ => base _ (by omega)
      | succ p _ ih =>
        intro l
        obtain ⟨a, b⟩ := ih (by omega)
        obtain ⟨e, s⟩ := exact_from (K i) (p := p) (q := p + 1) (by simp)
        have inj (j le n) := (injective_iff_map_eq_zero _).2 fun c z =>
          have ⟨d, h⟩ := (Rep.part_exact (exact_ι (K i) (p := p) (q := p + 1) (by simp)).2 _ c).1 z
          h.symm.trans ((congrArg _ ((nul i p (by omega) j le n).elim d 0)).trans (map_zero _))
        have g (j le) := good_right (amp i) (inj j le) e s (a j le) ((h₀ j le).1 ..)
        refine ⟨g, ?_⟩
        rw [step, (Rep.Short.of_ray _ _ (amp i) fun n => ⟨inj j₀ le_rfl n, Rep.part_exact e _, Rep.part_surjective s _⟩).cl (sheaf a) (sheaf g)] at b
        rw [zpow_add_one₀ (by simp)] at b ⊢
        linear_combination (norm := module) b
  choose φ step top bot using key
  have small (p : ℤ) (l : p < 0) : Small o x ⟨fun i => Rep.ker ((K i).fromOpcycles p (p + 1))⟩ :=
    ((low p l).and H).mono fun j h => o.le h.1 fun i => ((h.2 i p).trans (dim_homology _ (by simp) _)).ge
  have sq (p : ℤ) (y : ClassSpace X R) : (-1 : ℝ) ^ p • (-1 : ℝ) ^ p • y = y := by simp [smul_smul, ← mul_zpow]
  have res (n : ℕ) : ∀ p : ℤ, p + m + 1 = n → p < 0 → Res o x n ⟨fun i => (K i).opcycles p⟩ fun i => (-1 : ℝ) ^ p • ((E i).cl - φ i (p + 1)) := by
    induction n with
    | zero => exact fun p e _ => (Res.zero (eventually_atTop.2 ⟨j₀, fun j l i => (bot i p (by omega)).1 j l⟩)).cast fun i => by rw [(bot i p (by omega)).2, sq]
    | succ n ih =>
      intro p e l
      obtain ⟨p, rfl⟩ : ∃ q, q + 1 = p := ⟨p - 1, by simp⟩
      refine (Res.succ (B := ⟨fun i => (K i).X _⟩) (M := ⟨fun i => (K i).opcycles _⟩) _ _ (ih p (by omega) (by omega)) (good.mono fun _ h i => h i _)
        (fun i => exact_from (K i) (by simp)) (small p (by omega))).cast fun i => ?_
      rw [← sq (p + 1) ((K i).X (p + 1)).cl, step i (p + 1), zpow_add_one₀ (by simp)]
      module
  refine ⟨⟨fun i => (K i).homology 0⟩, (Res.succ (B := ⟨fun i => (K i).cycles 0⟩) (fun i => (K i).opcyclesToCycles (-1) 0) (fun i => (K i).homologyπ 0)
    (res m (-1) (by omega) (by omega)) (eventually_atTop.2 ⟨j₀, fun j l i => (top i).1 j l⟩) (fun i => (exact_π (K i) (p := -1) (by simp)).imp_left fun e =>
      (exact_opcycles (K i) rfl).2.comp_exact_iff_exact.1 (by rwa [← (K i).pOpcycles_opcyclesToCycles] at e))
    ((small (-1) (by omega)).of_le fun i => dim_le_of_injective (Rep.lift (Rep.fromKer _) fun c => ?_) fun _ _ h => Subtype.ext congr(($h).1))).cast fun i => by simp [(top i).2],
    (near_sections K (fun i => (sh i).isFin) good).trans (.of_bijective (fun i => ((Cx.H X R 0).mapIso (iso i)).hom) fun _ => Rep.bijective_iso _)⟩
  exact congr($((K i).opcyclesToCycles_iCycles (-1) 0).hom c.1).symm.trans ((congrArg ((K i).iCycles 0).hom c.2).trans (map_zero _))

end GaussianVarieties.Class
