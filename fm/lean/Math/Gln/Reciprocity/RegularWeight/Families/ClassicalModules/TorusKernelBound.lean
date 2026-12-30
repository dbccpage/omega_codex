import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorusContraction
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
section

namespace ChangeOfWeight.StandardClassicalModule
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds

theorem low_t0 {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (hyp : Hyp L s)
    {S : Finset L.Emb} (p q : Pt L s S) : lowB L.t0 p = lowB L.t0 q := by
  funext e
  obtain ⟨c₁, k₁, M₁, -, -, h₁⟩ := torAn F O L s S (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ))) (L.m - 1) hyp
    (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) p.1 e
  obtain ⟨c₂, k₂, M₂, -, -, h₂⟩ := torAn F O L s S (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ))) (L.m - 1) hyp
    (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) q.1 e
  exact (h₁ p rfl).2.2.trans (h₂ q rfl).2.2.symm

theorem twW_t0_eq_of_points {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (hyp : Hyp L s)
    (S : Finset L.Emb) (B : Type) [CommRing B] [Algebra O B] (lam i : L.Emb → Fin L.m → ℤ) (p q : Pt L s S) :
    PhiModuleTheory.O.twW L s S B lam i L.t0 p = PhiModuleTheory.O.twW L s S B lam i L.t0 q := by
  have h := low_t0 L s hyp p q
  have hw : LoFn.lowerDiagonalUnits L.t0 p = LoFn.lowerDiagonalUnits L.t0 q := by
    funext x; unfold LoFn.lowerDiagonalUnits; rw [h]
  simp only [PhiModuleTheory.O.twW, upt, hw, h]

end ChangeOfWeight.StandardClassicalModule
end
section

namespace ChangeOfWeight.StandardClassicalModule
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds

theorem t0_bd {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (hyp : Hyp L s)
    {A : Type} [CommRing A] (ϖA : A) {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
    (ϖ : O) (hdiv : ∀ e, ϖ ∣ L.τ e L.ϖp) (hϖ : algebraMap O B ϖ = algebraMap A B ϖA)
    (hπ0 : algebraMap A B ϖA ≠ 0) (hcpl : IsAdicComplete (Ideal.span {algebraMap A B ϖA}) B)
    (lam i : L.Emb → Fin L.m → ℤ)
    (K : CosetMonomialIndex L s Finset.univ × Unit → CosetMonomialIndex L s Finset.univ × Unit → B)
    (hlev : ∀ n, {jb : CosetMonomialIndex L s Finset.univ × Unit | monomialWeightedDegree₂ L s Finset.univ jb.1 ≤ n}.Finite)
    (hwt : ∀ j l, K j l ∈
      Ideal.span {algebraMap A B ϖA ^ (monomialWeightedDegree₂ L s Finset.univ l.1 - monomialWeightedDegree₂ L s Finset.univ j.1)})
    (hrep : Repr (algebraMap A B ϖA) (cosetMonomialValue L s Finset.univ B) (ptAct L.t0)
      (fun p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i L.t0 p) K) :
    ∀ j l, K j l ∈ Ideal.span {algebraMap A B ϖA ^ monomialWeightedDegree₂ L s Finset.univ l.1} := by
  classical
  haveI := hcpl
  have hπd : ∀ e : L.Emb, algebraMap A B ϖA ∣ algebraMap O B (L.τ e L.ϖp) := fun e => by
    rw [← hϖ]; exact map_dvd _ (hdiv e)
  choose c' k M hM hM0 hpt using fun (c : Cos L s) (e : (Finset.univ : Finset L.Emb)) =>
    torAn F O L s Finset.univ (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ))) (L.m - 1) hyp
      (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) c e
  let W₀ : Cos L s → Matrix Unit Unit B := fun _ _ _ =>
    if h : Nonempty (Pt L s Finset.univ) then PhiModuleTheory.O.twW L s Finset.univ B lam i L.t0 h.some else 0
  have hW₀ : ∀ c b' b, W₀ c b' b ∈ Ideal.span {algebraMap A B ϖA ^ (fun _ : Unit => (0 : ℕ)) b'} ∧
      ((fun _ : Unit => (0 : ℕ)) b < (fun _ : Unit => (0 : ℕ)) b' → W₀ c b' b = 0) :=
    fun c b' b => ⟨TorusChartWeights.mem_pow_zero _ rfl, fun h => absurd h (lt_irrefl 0)⟩
  have hMb : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), algebraMap O B (M c e α x) ∈
      Ideal.span {algebraMap A B ϖA ^ x.ht} := by
    intro c e α x
    have h1 : ((x.1.1 : ℕ)) < x.1.2 := x.2
    have h2 := x.1.2.isLt
    have h := hM c e α x (L.ϖp ^ x.ht) (by
      show L.ϖp ^ (L.m - 1 - (x.1.2 : ℕ)) * L.ϖp ^ x.ht = L.ϖp ^ (L.m - 1 - (x.1.1 : ℕ))
      rw [← pow_add]; congr 1; unfold UnipotentCoordinates.PositiveRoot.ht; omega)
    rw [map_pow, Ideal.mem_span_singleton] at h
    rw [Ideal.mem_span_singleton]
    exact dvd_trans (pow_dvd_pow_of_dvd (hπd e) _) (by rw [← map_pow]; exact map_dvd _ h)
  have hlo := TorusChartWeights.tor_lo _ (fun _ : Unit => 0) k M W₀ hW₀ hM0 hMb L.t0
  have hrep0 := TorusChartWeights.tor_repr (algebraMap A B ϖA) k M W₀ L.t0
    (fun γ p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i γ p) (fun c e p hp α => (hpt c e p hp).2.1 α)
    (fun c p hp => by
      funext b' b
      have hn : Nonempty (Pt L s Finset.univ) := ⟨p⟩
      simp only [W₀, dif_pos hn]
      exact twW_t0_eq_of_points L s hyp _ B lam i p _)
  set K₀ := KernelRepresentation.kerOf (cosAct L s L.t0) (fun c b' b => MvPowerSeries.C (W₀ c b' b))
    (fun c => TorusChartWeights.torusAffineCoordinateChange L Finset.univ B (k c) (M c)) with hK₀
  have hfinJ : ∀ n, {l : CosetMonomialIndex L s Finset.univ | monomialWeightedDegree₂ L s Finset.univ l ≤ n}.Finite := fun n =>
    ((hlev n).image Prod.fst).subset fun l hl => ⟨(l, ()), hl, rfl⟩
  have heq : ∀ j l, K j l = K₀ j l := by
    rintro ⟨j, ⟨⟩⟩ ⟨l, ⟨⟩⟩
    have hnK : IsNull (Ideal.span {algebraMap A B ϖA}) fun l : CosetMonomialIndex L s Finset.univ => K (j, ()) (l, ()) :=
      ProductIndexAdicSums.null_of_deg (fun l => monomialWeightedDegree₂ L s Finset.univ l) hfinJ _ (monomialWeightedDegree₂ L s Finset.univ j) fun l => by
        rw [span_pow_eq]; exact hwt (j, ()) (l, ())
    have hnK₀ : IsNull (Ideal.span {algebraMap A B ϖA}) fun l : CosetMonomialIndex L s Finset.univ => K₀ (j, ()) (l, ()) :=
      ProductIndexAdicSums.null_of_deg (fun l => monomialWeightedDegree₂ L s Finset.univ l) hfinJ _ (monomialWeightedDegree₂ L s Finset.univ j) fun l => by
        rw [span_pow_eq]
        have := (hlo (j, ()) (l, ())).1
        exact span_mono _ (by simp) this
    have hz := PositiveRootVariablesFinite.ident_c L s Finset.univ hcpl hπ0 hϖ
      (fun l => K (j, ()) (l, ()) + (-1) * K₀ (j, ()) (l, ()))
      (hnK.add (hnK₀.mul_left (-1))) (fun p => by
        have h := (hrep p j () ()).add ((hrep0 p j () ()).mul_left (-1))
        convert h using 1
        · funext l; simp only [Pi.add_apply]; ring
        · beta_reduce; ring)
    have := congrFun hz l
    simp only [Pi.zero_apply] at this
    linear_combination this
  intro j l
  rw [heq j l]
  simpa using (hlo j l).1

end ChangeOfWeight.StandardClassicalModule
end
section

namespace ChangeOfWeight.EmptyCoordinateFiniteness
open ChangeOfWeight ChangeOfWeight.StandardClassicalModule ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds

theorem t0_full {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (hyp : Hyp L s)
    {A : Type} [CommRing A] (ϖA : A) {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
    (ϖ : O) (hdiv : ∀ e, ϖ ∣ L.τ e L.ϖp) (hϖ : algebraMap O B ϖ = algebraMap A B ϖA)
    (hπ0 : algebraMap A B ϖA ≠ 0) (hcpl : IsAdicComplete (Ideal.span {algebraMap A B ϖA}) B)
    (lam i : L.Emb → Fin L.m → ℤ)
    (K : CosetMonomialIndex L s Finset.univ × Unit → CosetMonomialIndex L s Finset.univ × Unit → B)
    (hlev : ∀ n, {jb : CosetMonomialIndex L s Finset.univ × Unit | monomialWeightedDegree₂ L s Finset.univ jb.1 ≤ n}.Finite)
    (hwt : ∀ j l, K j l ∈
      Ideal.span {algebraMap A B ϖA ^ (monomialWeightedDegree₂ L s Finset.univ l.1 - monomialWeightedDegree₂ L s Finset.univ j.1)})
    (hrep : Repr (algebraMap A B ϖA) (cosetMonomialValue L s Finset.univ B) (ptAct L.t0)
      (fun p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i L.t0 p) K) :
    ∀ j l, K j l ∈ Ideal.span {algebraMap A B ϖA ^ monomialWeightedDegree₂ L s Finset.univ l.1} ∧
      (monomialWeightedDegree₂ L s Finset.univ j.1 < monomialWeightedDegree₂ L s Finset.univ l.1 → K j l = 0) := by
  classical
  haveI := hcpl
  have hπd : ∀ e : L.Emb, algebraMap A B ϖA ∣ algebraMap O B (L.τ e L.ϖp) := fun e => by
    rw [← hϖ]; exact map_dvd _ (hdiv e)
  choose c' k M hM hM0 hpt using fun (c : Cos L s) (e : (Finset.univ : Finset L.Emb)) =>
    torAn F O L s Finset.univ (fun i : Fin L.m => L.ϖp ^ (L.m - 1 - (i : ℕ))) (L.m - 1) hyp
      (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _)) (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) c e
  let W₀ : Cos L s → Matrix Unit Unit B := fun _ _ _ =>
    if h : Nonempty (Pt L s Finset.univ) then PhiModuleTheory.O.twW L s Finset.univ B lam i L.t0 h.some else 0
  have hW₀ : ∀ c b' b, W₀ c b' b ∈ Ideal.span {algebraMap A B ϖA ^ (fun _ : Unit => (0 : ℕ)) b'} ∧
      ((fun _ : Unit => (0 : ℕ)) b < (fun _ : Unit => (0 : ℕ)) b' → W₀ c b' b = 0) :=
    fun c b' b => ⟨TorusChartWeights.mem_pow_zero _ rfl, fun h => absurd h (lt_irrefl 0)⟩
  have hMb : ∀ c e (α x : UnipotentCoordinates.PositiveRoot L.m), algebraMap O B (M c e α x) ∈
      Ideal.span {algebraMap A B ϖA ^ x.ht} := by
    intro c e α x
    have h1 : ((x.1.1 : ℕ)) < x.1.2 := x.2
    have h2 := x.1.2.isLt
    have h := hM c e α x (L.ϖp ^ x.ht) (by
      show L.ϖp ^ (L.m - 1 - (x.1.2 : ℕ)) * L.ϖp ^ x.ht = L.ϖp ^ (L.m - 1 - (x.1.1 : ℕ))
      rw [← pow_add]; congr 1; unfold UnipotentCoordinates.PositiveRoot.ht; omega)
    rw [map_pow, Ideal.mem_span_singleton] at h
    rw [Ideal.mem_span_singleton]
    exact dvd_trans (pow_dvd_pow_of_dvd (hπd e) _) (by rw [← map_pow]; exact map_dvd _ h)
  have hlo := TorusChartWeights.tor_lo _ (fun _ : Unit => 0) k M W₀ hW₀ hM0 hMb L.t0
  have hrep0 := TorusChartWeights.tor_repr (algebraMap A B ϖA) k M W₀ L.t0
    (fun γ p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i γ p) (fun c e p hp α => (hpt c e p hp).2.1 α)
    (fun c p hp => by
      funext b' b
      have hn : Nonempty (Pt L s Finset.univ) := ⟨p⟩
      simp only [W₀, dif_pos hn]
      exact twW_t0_eq_of_points L s hyp _ B lam i p _)
  set K₀ := KernelRepresentation.kerOf (cosAct L s L.t0) (fun c b' b => MvPowerSeries.C (W₀ c b' b))
    (fun c => TorusChartWeights.torusAffineCoordinateChange L Finset.univ B (k c) (M c)) with hK₀
  have hfinJ : ∀ n, {l : CosetMonomialIndex L s Finset.univ | monomialWeightedDegree₂ L s Finset.univ l ≤ n}.Finite := fun n =>
    ((hlev n).image Prod.fst).subset fun l hl => ⟨(l, ()), hl, rfl⟩
  have heq : ∀ j l, K j l = K₀ j l := by
    rintro ⟨j, ⟨⟩⟩ ⟨l, ⟨⟩⟩
    have hnK : IsNull (Ideal.span {algebraMap A B ϖA}) fun l : CosetMonomialIndex L s Finset.univ => K (j, ()) (l, ()) :=
      ProductIndexAdicSums.null_of_deg (fun l => monomialWeightedDegree₂ L s Finset.univ l) hfinJ _ (monomialWeightedDegree₂ L s Finset.univ j) fun l => by
        rw [span_pow_eq]; exact hwt (j, ()) (l, ())
    have hnK₀ : IsNull (Ideal.span {algebraMap A B ϖA}) fun l : CosetMonomialIndex L s Finset.univ => K₀ (j, ()) (l, ()) :=
      ProductIndexAdicSums.null_of_deg (fun l => monomialWeightedDegree₂ L s Finset.univ l) hfinJ _ (monomialWeightedDegree₂ L s Finset.univ j) fun l => by
        rw [span_pow_eq]
        have := (hlo (j, ()) (l, ())).1
        exact span_mono _ (by simp) this
    have hz := PositiveRootVariablesFinite.ident_c L s Finset.univ hcpl hπ0 hϖ
      (fun l => K (j, ()) (l, ()) + (-1) * K₀ (j, ()) (l, ()))
      (hnK.add (hnK₀.mul_left (-1))) (fun p => by
        have h := (hrep p j () ()).add ((hrep0 p j () ()).mul_left (-1))
        convert h using 1
        · funext l; simp only [Pi.add_apply]; ring
        · beta_reduce; ring)
    have := congrFun hz l
    simp only [Pi.zero_apply] at this
    linear_combination this
  intro j l
  rw [heq j l]
  simpa using hlo j l

end ChangeOfWeight.EmptyCoordinateFiniteness
end
