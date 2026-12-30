import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.CoveringTransfer
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.TautologicalClass
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section
namespace RamanujanBound.Variety.BlowUp
open Function Filter Test Covering Blow
variable {k : Type} [Field k] {X : Variety k} {x z : X.Point} (B : BlowUp fun _ : Unit => z) {Γ : Type} [Group Γ] (C : X.Covering Γ)

local notation "𝟏" => Representation.trivial ℂ Γ ℂ

abbrev F : Variety k := B.W.cut (.span {(B.form ()).val})

abbrev incl : ((C.comap B.map).comap (B.W.cutMap (.span {(B.form ()).val}))).Hom (C.comap B.map) := Covering.hom ..

abbrev proj : ((C.comap B.map).comap (B.W.cutMap (.span {(B.form ()).val}))).Hom (C.comap (X.cutMap z.ideal)) :=
  factor ((C.hom B.map).comp (B.incl C)) (C.hom _) (B.exceptional ()).toCentre rfl

instance {ι : Type} [Fintype ι] {z : ι → X.Point} (B : BlowUp z) [h : C.Smooth] : (C.comap B.map).Smooth := ⟨B.smoothAlong h.out⟩

instance {ι : Type} [Fintype ι] {z : ι → X.Point} (B : BlowUp z) (i : ι) (E : (B.W.cut (.span {(B.form i).val})).Covering Γ) : E.Smooth :=
  ⟨fun x _ => B.smooth_cut i x (by simp)⟩

instance {ι : Type} [Fintype ι] {z : ι → X.Point} (B : BlowUp z) [X.Integral] : B.W.Integral := .of_point (B.surjective X.generic).choose

theorem isDivisor : (B.incl C).IsDivisor (B.form ()) := isDivisor_cut_of_regular _ (B.exceptional ()).regular

theorem pt_proj (w : B.F.Point) : (X.cutMap z.ideal).pt ((B.exceptional ()).toCentre.pt w) = B.map.pt ((B.W.cutMap _).pt w) := by
  rw [← Map.pt_comp, ← Map.pt_comp]; rfl

theorem proj_surjective : Surjective (B.exceptional ()).toCentre.pt := fun y => by
  obtain ⟨w, e⟩ := B.surjective ((X.cutMap z.ideal).pt y)
  obtain ⟨v, rfl⟩ := Map.Onto.exists_pt (B.W.cutMap (.span {(B.form ()).val})) (x := w) <| Ideal.mk_ker.le.trans <|
    (Ideal.span_singleton_le_iff_mem _).2 <| (B.exceptional ()).le_pt.1 <| e ▸ Ideal.mk_ker.ge.trans (Map.Onto.ker_le (X.cutMap z.ideal) y)
  exact ⟨v, Map.Onto.pt_injective (X.cutMap z.ideal) ((B.pt_proj v).trans e)⟩

variable [X.Projective] [X.Integral]

theorem dim_F : X.dim = (B.W.cut (.span {(B.form ()).val})).dim + 1 := by
  rw [← B.dim, ← dim_generic, ← dim_generic, ← Map.Onto.dim_pt (B.W.cutMap _)]
  refine Point.dim_of_minimal (s := B.form ()) (by simpa [generic_eq_bot] using (B.exceptional ()).regular.ne_zero)
    ⟨⟨generic_le _, Map.Onto.ker_le _ _ (Ideal.mk_ker.ge (Ideal.mem_span_singleton_self _))⟩, fun w h _ => ?_⟩
  obtain ⟨v, rfl⟩ := Map.Onto.exists_pt (B.W.cutMap (.span {(B.form ()).val})) (x := w)
    (Ideal.mk_ker.le.trans ((Ideal.span_singleton_le_iff_mem _).2 h.2))
  exact Map.pt_mono _ (generic_le v)

variable {p : ℕ} [CharP k p] [Fact p.Prime] [IsGround k] [C.Smooth] (l : x < z) (sx : X.SmoothAlong x.ideal) (hC : C.Z = .Ici z)
include p l sx hC

theorem total_pull_point : ∃ n : ℕ, 0 < n ∧ total ((C.hom B.map).pull (C.point 𝟏 z 1)) = n := by
  let C' := Covering.trivial X Γ x.ideal
  have : C'.Smooth := ⟨sx⟩
  let R : LocalSystemAddMap C 𝟏 C' 𝟏 := ⟨fun _ => .id ℂ, fun _ m => l.le.trans (hC.le m), fun _ _ _ => rfl⟩
  obtain ⟨a, ha, n⟩ := Set.not_subset.1 l.not_ge
  obtain ⟨y, le, max, n⟩ := Point.exists_isMax_notMem n
  refine (total_pull (C'.hom B.map) (e := 0) B.dim Projective.exists_polarises.choose_spec.ample (x := y) le max (B.surjective y)
    (B.flat.mono fun w m i h => n (((B.exceptional i).le_pt.2 h).trans (max m) ha))).imp fun _ => .imp_right (Eq.trans ?_)
  rw [pow_zero, Module.End.one_apply, ← point_of_le (C := C') (le_refl x) le]
  erw [point_of_le (C := C') (ρ := 𝟏) (le_refl x) l.le 1, ← Blow.recolour_point R (hC.ge (le_refl z)) 1]
  rw [Hom.pull_recolour (C.hom B.map) (C'.hom B.map) rfl R (Blow.comap R _) fun _ _ _ => rfl]
  refine (eq_total (total.toAddMonoidHom.comp (recolour (Blow.comap R B.map))) (fun w h _ m => ?_)
    (Hom.pull_mem_below _ (point_mem_below z 1) (by rw [B.dim]))).symm
  exact (congrArg total (Blow.recolour_point _ h m)).trans (total_point ((Blow.comap R B.map).subset h) m)

theorem eventually_formula [(C.comap (X.cutMap z.ideal)).Smooth] (d : z.dim + z.dim = X.dim) {h : X.G} (a : X.Ample h)
    {φ : ℂ →ₗ[ℚ] ℚ} (one : φ 1 = 1) : ∀ᶠ n : ℕ in atTop, ∃ ν δ r, (-1) ^ z.dim * φ ν < 0 ∧
      (C.hom B.map).pull (C.cyc 𝟏 z 1) =
        (B.incl C).gysin (B.form ()).deg (chern ((B.incl C).deg (B.map.deg (n • h) - (B.form ()).deg)) r + (B.proj C).pull δ) ∧
      chern ((X.cutMap z.ideal).deg (n • h)) δ = (C.hom (X.cutMap z.ideal)).pull (C.cyc 𝟏 z 1) + point _ 𝟏 (X.cut z.ideal).generic ν := by
  have dF := B.dim_F
  obtain ⟨e, he⟩ : ∃ e, z.dim = e + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have dz := X.dim_cut_point z
  have mem : z ∈ C.Z := hC.ge (le_refl z)
  have low := C.gen_sub_cyc (ρ := 𝟏) z 1
  have b : C.cyc 𝟏 z 1 ∈ C.below 𝟏 (e + 2) := (Submodule.sub_mem_iff_right _ (gen_mem_below (by omega) _)).1 (below_mono (by omega) low)
  obtain ⟨α, hα, eα⟩ := exists_gysin (B.incl C) (fun w m => Ideal.mk_ker.le.trans <| (Ideal.span_singleton_le_iff_mem _).2 <|
    (B.exceptional ()).le_pt.1 (hC.le (B.map.le_pt.2 m))) (B.form ()).deg ((C.hom B.map).pull_mem_below (j := e + 2) b (by rw [B.dim]))
  obtain ⟨m, am⟩ := (B.ample a).exists
  rw [Fintype.sum_unique] at am
  refine (eventually_expands (B.proj C) (B.flat_centre ()) (B.conical ()) (f := (B.incl C).deg (B.form ()).deg) (fun g => ?_) (e := e) (by omega)
    ((C.hom _).mem_Z.2 ((pt_generic_cut z).symm ▸ mem)) ((X.cutMap z.ideal).deg h) B.proj_surjective (by omega) (g := m • h)
    (am.comap_finite (B.W.cutMap _)) hα ?_ ((C.hom (X.cutMap z.ideal)).pull_mem_below b (by omega)) one).mono ?_
  · obtain ⟨a, n, e⟩ := B.degrees g
    exact ⟨a, n (), by rwa [Fintype.sum_unique] at e⟩
  · obtain ⟨N, pN, hN⟩ := pow_gen a mem
    obtain ⟨K, pK, hK⟩ := B.total_pull_point C l sx hC
    refine ⟨N * K, by positivity, ?_⟩
    rw [← total_gysin (B.incl C) (B.form ()).deg (pow_mem_below _ hα (by omega))]
    erw [Blow.map_pow _ ((B.incl C).gysin_chern (B.form ()).deg (B.map.deg h))]
    rw [eα, ← Blow.map_pow _ ((C.hom B.map).pull_chern · h), ← he, ← sub_eq_zero.1 ((map_sub ..).symm.trans (Blow.pow_eq_zero h low le_rfl)), hN,
      map_smul, map_smul, hK, Nat.cast_mul, smul_eq_mul]
  · rintro n ⟨ν, δ, r, pos, u, v⟩
    exact ⟨ν, δ, r, by rw [he, pow_succ]; linarith, eα.symm.trans (congrArg _ u), v⟩

end RamanujanBound.Variety.BlowUp
