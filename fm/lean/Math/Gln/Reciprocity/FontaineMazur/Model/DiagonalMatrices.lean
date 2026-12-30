import Gln.Reciprocity.FontaineMazur.Model.Rounding
import Gln.AutomorphicForms.EigenvalueOneQuarter.Model.ProfileLaw

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule MetricLattice Filter

namespace FontaineMazurTheory.Model.Volume

variable {ι : Type} [Fintype ι]

section

variable {R : Type} [CommRing R] {M : ValuedModule R} {q : ι → ℕ} {S T S' T' : M.Sub ι}

def Stretches (q : ι → ℕ) (S T : M.Sub ι) : Prop := ∀ x ∈ S, (fun i => q i • x i) ∈ T

theorem onTuples_diagonal_natCast [DecidableEq ι] (q : ι → ℕ) (x : ι → M.Carrier) :
    (Matrix.diagonal fun i => (q i : R)).onTuples M.Carrier x = fun i => q i • x i := by
  ext i
  change ∑ j, Matrix.diagonal (fun i => (q i : R)) i j • x j = _
  simp [Matrix.diagonal_apply, Nat.cast_smul_eq_nsmul]

theorem stretches_iff [DecidableEq ι] :
    Stretches q S T ↔ (Matrix.diagonal fun i => (q i : R)) ∈ S.hom T := by
  simp only [Stretches, Sub.mem_hom, onTuples_diagonal_natCast]

theorem Stretches.lax {O A : Type} [CommRing O] [CommRing A] {N : ValuedModule A} {τ : O →+* R}
    {σ : O →+* A} {f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι} (h : Stretches q S T)
    (lax : IsLax τ σ f) : Stretches q (f S) (f T) := by
  classical
  rw [stretches_iff] at h ⊢
  simpa using lax.mem_hom (.diagonal fun i => (q i : O)) (A := S) (B := T) (by simpa using h)

theorem Stretches.sup (h : Stretches q S T) (h' : Stretches q S' T') :
    Stretches q (S ⊔ S') (T ⊔ T') := fun x hx => by
  obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup.1 hx
  exact Sub.mem_sup.2 ⟨_, h y hy, _, h' z hz, by ext; simp⟩

end

variable {K : Type} [Field K] [NumberField K] (X : AdelicModel K) {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem nsmul_mem_ball_iff {q e : ℕ} (hq : q ≠ 0) (he : 𝔭.ord (q : K) = e) (n : ℕ) {v}
    (hv : v ∈ ((X.lattices 𝔭).ball 0 Unit).toSubmodule) :
    q • v ∈ ((X.lattices 𝔭).ball (n + e : ℕ) Unit).toSubmodule ↔
      v ∈ ((X.lattices 𝔭).ball n Unit).toSubmodule := by
  obtain ⟨m, onto, hm⟩ := ((ProfileModel.scalar_eq X hq 𝔭).and (eventually_ge_atTop (n + e))).exists
  replace onto := congrArg (· ⊔ (X.lattices 𝔭).ball (n + e : ℕ) Unit) onto
  beta_reduce at onto
  rw [Sub.mapSup_sup, he, Int.cast_natCast, sup_of_le_right (ball_antitone (Nat.cast_le.2 hm)),
    sup_of_le_left (ball_antitone (Nat.cast_le.2 (Nat.le_add_left e n)))] at onto
  have kernel : (X.lattices 𝔭).ball n Unit = ((X.lattices 𝔭).ball 0 Unit).infComap
      ((q : 𝓞 (AlgebraicClosure K)) • 1) ((X.lattices 𝔭).ball (n + e : ℕ) Unit) := by
    refine eq_of_le_of_val_le (Sub.le_infComap_iff.2 ⟨ball_antitone n.cast_nonneg, ?_⟩) ?_
    · simpa [he] using smul_mem_ball_hom (P := (X.lattices 𝔭).place) (q : 𝓞 K) (1 : Matrix Unit Unit _) n
    · rw [eq_sub_of_add_eq' (val_mapSup_add_val_infComap ..), onto]
      simp [val_ball]
  rw [Sub.mem_toSubmodule] at hv
  rw [kernel, Sub.mem_toSubmodule, Sub.mem_toSubmodule, Sub.mem_infComap, and_iff_right hv,
    Matrix.smul_one_eq_diagonal, onTuples_diagonal_natCast fun _ => q]

theorem length_sub_length_le {q e d d' : ι → ℕ} (hq : ∀ i, q i ≠ 0) (he : ∀ i, 𝔭.ord (q i : K) = e i)
    {S T : X.M.Sub ι} (h : Stretches q S T) (le : d ≤ d') :
    letI L := (X.lattices 𝔭).toIntegralStructure
    length L d' S - length L d S ≤ length L (d' + e) T - length L (d + e) T := by
  classical
  set L := (X.lattices 𝔭).toIntegralStructure
  obtain ⟨n, hn⟩ := Finite.exists_le (d' + e)
  let B (d : ι → ℕ) := Sub.box fun i => (X.lattices 𝔭).ball (d i) Unit
  have diff (S : X.M.Sub ι) {d d' : ι → ℕ} (le : d ≤ d') (hn : ∀ i, d' i ≤ n) :
      length L d' S - length L d S = relVal (L.lattice S n ⊓ B d) (B d') := by
    have : B d' ≤ B d := Sub.box_mono fun i => ball_antitone (mod_cast le i)
    rw [length_eq_relVal L S hn, length_eq_relVal L S fun i => (le i).trans (hn i), relVal, relVal, relVal,
      inf_assoc, inf_of_le_right this, sub_sub_sub_cancel_left]
  have key (d) {x} (hx : x ∈ L.lattice S n) : (fun i => q i • x i) ∈ B (d + e) ↔ x ∈ B d := by
    have := Sub.le_def.1 ((L.isRay S).mem_Icc n).2 x hx
    rw [ball_eq_box, Sub.mem_box] at this
    exact Sub.mem_box.trans ((forall_congr' fun i =>
      nsmul_mem_ball_iff X (hq i) (he i) (d i) (this i)).trans Sub.mem_box.symm)
  rw [diff S le fun i => (Nat.le_add_right ..).trans (hn i),
    diff T (d := d + e) (d' := d' + e) (fun i => Nat.add_le_add_right (le i) _) hn, relVal, relVal_eq_val_sup_sub]
  let t : Matrix ι ι (𝓞 (AlgebraicClosure K)) := .diagonal fun i => q i
  have image : (L.lattice S n ⊓ B d).mapSup t (B (d' + e)) ≤ L.lattice T n ⊓ B (d + e) ⊔ B (d' + e) := by
    refine Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left (stretches_iff.1 fun x hx => ?_), le_sup_right⟩
    rw [Sub.mem_inf] at hx ⊢
    exact ⟨h.lax (L.isLax_lattice n) x hx.1, (key d hx.1).2 hx.2⟩
  have kernel : (L.lattice S n ⊓ B d).infComap t (B (d' + e)) ≤ L.lattice S n ⊓ B d ⊓ B d' := by
    refine Sub.le_def.2 fun x hx => ?_
    rw [Sub.mem_infComap, onTuples_diagonal_natCast] at hx
    exact Sub.mem_inf.2 ⟨hx.1, (key d' (Sub.mem_inf.1 hx.1).1).1 hx.2⟩
  linarith [val_mono image, val_mono kernel,
    val_mapSup_add_val_infComap (L.lattice S n ⊓ B d) t (B (d' + e))]

end FontaineMazurTheory.Model.Volume
