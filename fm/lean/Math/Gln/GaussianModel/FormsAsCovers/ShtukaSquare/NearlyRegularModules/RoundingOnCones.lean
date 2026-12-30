import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Rounding
import Gln.GaussianModel.AllRanks.Complexes.Main

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Pairing Grand Grand.GradedComplexes Function
open scoped ModuleCat.Algebra

section
variable {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : ℤ → S} [GradedRing 𝒜] {R : Type} [Ring R] {N : GradedModule₂ 𝒜 R} {a : ℤ}

theorem sum_window {x} (h : x ∈ window N (.Ici 0) a) : ∑ k ∈ .Icc 0 a, Tot.of N k (totPart N k x) = x :=
  window_induction h (fun k p l m => (Finset.sum_eq_single_of_mem k (Finset.mem_Icc.2 ⟨p, l⟩) fun _ _ n => by
    rw [totPart_of_ne n.symm, map_zero]).trans (by simp)) (by simp) fun _ _ a b => by simp only [map_add, Finset.sum_add_distrib, a, b]

theorem shortExact_window (stable) {T : ShortComplex (GradedModule₂ 𝒜 R)} (t : T.ShortExact) : (T.map (windowF (T := .Ici 0) R stable)).ShortExact := by
  rw [GrMod.shortExact_iff] at t ⊢
  have mem {N : GradedModule₂ 𝒜 R} (a : ℤ) (u : ∀ k : ℤ, N.obj k) : ∑ k ∈ .Icc 0 a, Tot.of N k (u k) ∈ window N (.Ici 0) a :=
    Submodule.sum_mem _ fun k m => have ⟨p, l⟩ := Finset.mem_Icc.1 m; mem_window (Set.mem_Ici.2 p) l (u k)
  have lift {M N : GradedModule₂ 𝒜 R} (f : M ⟶ N) {a} (x : window N (.Ici 0) a) (h : ∀ k, ∃ u, f.app k u = totPart N k x) :
      ∃ u, ((windowF R stable).map f).app a u = x := by
    choose u e using h
    exact ⟨⟨_, mem a u⟩, Subtype.ext ((map_sum (Tot.map f) ..).trans (by simpa only [Tot.map_of, e] using sum_window x.2))⟩
  refine fun a => .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun x z => lift T.f x fun k => (ShortComplex.moduleCat_exact_iff _).1 (t k).exact _ ?_)
    ((ModuleCat.mono_iff_injective _).2 fun x y e => Subtype.ext (tot_ext fun k => (t k).moduleCat_injective_f ?_))
    ((ModuleCat.epi_iff_surjective _).2 fun x => lift T.g x fun k => (t k).moduleCat_surjective_g _)
  · exact (totPart_map T.g _).symm.trans (congr(totPart T.X₃ k ($z).1).trans (map_zero _))
  · exact (totPart_map T.f _).symm.trans (congr(totPart T.X₂ k ($e).1).trans (totPart_map T.f _))

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r e b : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M N : GradedModule₂ 𝒜 R} {C η : ℝ}

theorem saturated_of_pad {K : GradedComplex 𝒜 R} {a} (h : (pad 𝔸).Saturated K a) : 𝔸.Saturated (((𝟭 _).mapHomologicalComplex _).obj K) a :=
  have e : 𝟭 _ ≅ (toPad 𝔸).res R := NatIso.ofComponents
    (fun M => Hom.isoMk' (fun _ => .refl _) fun _ _ _ m => (M.restrict_act _ _ (toPad 𝔸).mem m).symm) fun _ => rfl
  ((AxesMap.Affine.saturated_iff (f := toPad 𝔸) fun i => ⟨1, Ideal.subset_span ⟨i.succ, by simp⟩⟩).2 h).of_iso
    ((NatIso.mapHomologicalComplex e.symm _).app K)

theorem noSocle_cone (z : 𝔸.x 0 = 0) (M : GradedModule₂ 𝒜 R) : NoSocle (pad (rayCoords 𝔸).cone.axes) ((coneF 𝔸 R).obj M) := fun d u h => by
  obtain ⟨p, top⟩ := exists_isTop (((rayHom 𝔸).res R).obj M) (ray_stable 𝔸) (rayCoords 𝔸)
  rw [← cone_zero z] at top
  exact (top fun _ => id).inj (a := d • 1) (b := (d + 1) • 1) (by simp) ((h (Fin.succ 0)).trans (map_zero _).symm)

theorem IsRegular.cone (h : IsRegular 𝔸 M) (z : 𝔸.x 0 = 0) : IsRegular (rayCoords 𝔸).cone.axes ((coneF 𝔸 R).obj M) := fun d => by
  obtain ⟨p, top⟩ := exists_isTop (((rayHom 𝔸).res R).obj M) (ray_stable 𝔸) (rayCoords 𝔸)
  rw [← cone_zero z] at top
  have l : (0 : ℤ) ≤ d • 1 := by simp
  have g (b : ℤ) (l : 0 ≤ b) : (rayCoords 𝔸).cone.axes.Good (((rayCoords 𝔸).top.res R).obj (((rayHom 𝔸).res R).obj M)) b :=
    (Hom.good_res_iff _).2 ((Hom.good_res_iff _).2 (by lift b to ℕ using l; simpa using h b))
  exact ((top fun _ => id).good fun b k => @IsIso.mono_of_iso _ _ _ _ _ (good_iff.1 (g b (l.trans k))).1).2 l fun b k => g b (l.trans k)

variable [BigLength R]

theorem IsNear.mono {f : M ⟶ N} {δ} (h : IsNear 𝔸 b f η) (l : η ≤ δ) : IsNear 𝔸 b f δ :=
  ⟨h.nonneg.trans l, fun d k => (h.le d k).trans (by gcongr)⟩

theorem IsNear.cone {f : M ⟶ N} (h : IsNear 𝔸 b f η) : IsNear (rayCoords 𝔸).cone.axes b ((coneF 𝔸 R).map f) ((b + 1 : ℕ) * η) := by
  refine ⟨mul_nonneg (by positivity) h.nonneg, fun d l => (near_window (((rayHom 𝔸).res R).map f) (b := d • 1) (d + 1)
    (fun k _ => natCast_zsmul 𝔸.h k ▸ h.le k (by omega)) (by simp)).trans (add_le_add (mul_le_mul' le_rfl ?_) ?_)⟩
  · exact (moduleLength_mono (by rintro _ ⟨m, h, rfl⟩; exact ⟨_, ⟨⟨m, h⟩, rfl⟩, rfl⟩)).trans
      (moduleLength_map_le (window (((rayHom 𝔸).res R).obj N) (.Ici 0) (d • 1)).subtype (((coneF 𝔸 R).map f).app (d • 1)).hom.range)
  · grw [l, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

theorem IsFinite.cone (h : IsFinite M) : IsFinite ((coneF 𝔸 R).obj M) := window_ne_top fun _ => h _

theorem Rounding.unpad {P : GradedModule₂ 𝒜 R → Prop} (o : Rounding (pad 𝔸) P e b C) : ∃ o' : Rounding 𝔸 P e b C, ∀ M, o'.irr M = o.irr M := by
  have : Derives (pad 𝔸) 𝔸 (𝟭 (GradedModule₂ 𝒜 R)) := derives_of_exact _ _ _ fun _ h i => h i.succ
  have m := model (pad 𝔸) 𝔸 (𝟭 (GradedModule₂ 𝒜 R))
  suffices ∃ o' : Rounding 𝔸 P e b (1 * 1 * C), ∀ M, o'.irr M = o.irr M by rwa [one_mul, one_mul] at this
  refine o.pull le_rfl (𝟭 _) (derive (pad 𝔸) 𝔸 (𝟭 _)) (n := 1) (by simp) (fun X => ?_) (deriveOf ..).app id id (fun h d => good_pad (h d))
    (fun h => by rw [one_mul]; exact ⟨h.1, h.2⟩) fun d k => ⟨_, d, k, fun X z => ?_⟩
  · obtain ⟨K, s, ⟨i⟩⟩ := X.exists_saturated
    rw [Nat.cast_one, one_mul, esize_eq_esum_first, esize_eq_esum_first]
    refine finiteSupportSum_mono fun j => le_trans (Finset.sum_le_sum fun n _ => ?_) (Finset.sum_le_sum_of_subset (Finset.range_mono (r + 1).le_succ))
    rw [cohomologyLength_congr₂ (m.on i), cohomologyLength_congr₂ i, cohomologyLength_of_saturated₂ (s _), cohomologyLength_of_saturated₂ (saturated_of_pad (s _))]; rfl
  · obtain ⟨K, -, ⟨i⟩⟩ := X.exists_saturated
    have n := m.iso.inv.naturality (((toTwistF _ _ ‹_› (e • 𝔸.h)).mapHomologicalComplex _).app K)
    rw [Functor.comp_map _ (derive ..), (times_eq_zero_iff i).1 z, Functor.map_zero (derive ..)] at n
    exact (times_eq_zero_iff (m.on i)).2 ((cancel_mono (m.iso.inv.app _)).1 (n.trans (comp_zero.trans zero_comp.symm)))

variable (𝔸)

theorem exists_rounding_of_cone (z : 𝔸.x 0 = 0) (b : ℕ) : ∃ c : ℝ, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {P : GradedModule₂ 𝒜 R → Prop} {P' e C},
    ∀ o : Rounding (rayCoords 𝔸).cone.axes P' e b C, (∀ {M}, P M → P' ((coneF 𝔸 R).obj M)) →
      ∃ o' : Rounding 𝔸 P e b (c * c * C), ∀ M, o'.irr M = o.irr ((coneF 𝔸 R).obj M) := by
  obtain ⟨n, res⟩ := exists_restrict 𝔸
  refine ⟨(n + b + 1 : ℕ), fun {R} _ _ _ P P' e C o mem => ?_⟩
  obtain ⟨Φ, ⟨adj⟩, size, iso⟩ := res R
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  refine o.pull (by norm_cast; omega) (coneF 𝔸 R) Φ (by norm_cast; omega) size (fun M => (iso M).some)
    (fun t => shortExact_window (ray_stable 𝔸) (t.map_of_exact ((rayHom 𝔸).res R))) mem (·.cone z)
    (fun h => h.cone.mono (mul_le_mul_of_nonneg_right (by norm_cast; omega) h.nonneg)) fun {M y} d k => ?_
  obtain ⟨x', y', h, k⟩ := ((sepMod_iff (x := fun _ => y) (y := fun _ => y)).2 k).cone (fun _ => d) fun _ => d
  rw [show e • (rayCoords 𝔸).cone.axes.h = e from nsmul_one e]
  exact ⟨y' (), (k ()).2.1, sepMod_iff.1 h, fun X z => sep_iff.1 ((sep_iff.2 z).adjoint adj (natCast_zsmul ..) k)⟩

theorem fine_pad (_ : FineAxes 𝔸) : FineAxes (pad 𝔸) := inferInstance

theorem exists_rounding [FineAxes 𝔸] (e : ℕ) : ∃ b C, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    Nonempty (Rounding 𝔸 (IsFinite (R := R)) e b C) := by
  have := fineAxes_cone (𝔸 := pad 𝔸) rfl
  let 𝔹 := pad (rayCoords (pad 𝔸)).cone.axes
  have : FineAxes 𝔹 := fine_pad _ this
  have := fineAxes_cone (𝔸 := 𝔹) rfl
  obtain ⟨v, ex⟩ := eventually_standard (rayCoords 𝔹).cone.axes {-(e • 1)}
  obtain ⟨s, l, b₀⟩ : ∃ s : Scale (r + 1 + 1), v ≤ s.v ∧ s.b₀ = 0 := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, le_rfl, rfl⟩
  obtain ⟨c, first⟩ := exists_rounding_of_cone (pad 𝔸) rfl s.b₁.toNat
  obtain ⟨c', second⟩ := exists_rounding_of_cone 𝔹 rfl s.b₁.toNat
  refine ⟨s.b₁.toNat, c * c * (c' * c' * (180 * κ * s.C ^ 3)), fun R _ _ _ => ?_⟩
  obtain ⟨σ, st, turns⟩ := ex s l R
  obtain ⟨o, -⟩ := nonempty_rounding (e := e) st b₀ ((turns _ (Finset.mem_singleton_self _)).mono (by linarith [s.le, two_le_pi])).below
  obtain ⟨o, -⟩ := second (P := fun M => IsFinite M ∧ NoSocle 𝔹 M) o fun h => ⟨h.1.cone, fun a l => (h.2.cone rfl (show 0 ≤ a * 1 by omega)).1⟩
  exact (first o.unpad.choose fun h => ⟨IsFinite.cone h, noSocle_cone rfl _⟩).choose.unpad.nonempty

end FormsAsCovers.Blur.Letters
