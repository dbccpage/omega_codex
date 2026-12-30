import Gln.GaussianModel.Ramanujan.Descent.CutLocality
import Gln.GaussianModel.Ramanujan.Descent.BoundedPoles
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Gln.GaussianModel.Ramanujan.Module.Main
import Gln.GaussianModel.Ramanujan.Sheaf.Saturation

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Axes Axes.Large Descent.Cube
open scoped ENNReal ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n : ℕ} {k K : Type} [Field k] [Field K] {X : Variety k} {𝔸' : Axes X.deg r}
  (φ : Hom 𝔸' 𝔸) {C : LenCat K}

theorem rooted_of {L : 𝔸.Line} [Algebra K R] {p : Polynomial K} {N : GrMod 𝒜 (ModuleCat.{0} R)}
    (h : ∀ a, Ratio p (N.act a (a + L.deg) L.x) (N.act a _ L.y)) : Rooted L p ((𝔸.of R).obj N) := by
  let x : N ⟶ N.twist L.deg := (toTwistF 𝒜 _ L.x L.deg).app N
  let y : N ⟶ N.twist L.deg := (toTwistF 𝒜 _ L.y L.deg).app N
  have : IsIso x := (GrMod.isIso_iff _).2 fun a => (h a).isIso
  have k : Ratio p x y := ratio_iff.2 (GrMod.hom_ext fun a => by
    have : (GrMod.eval 𝒜 (ModuleCat.{0} R) a).Linear K := ⟨fun _ _ => rfl⟩
    refine (map_aeval (GrMod.eval 𝒜 _ a) _ p).symm.trans ?_
    rw [Functor.map_comp, Functor.map_inv]; exact ratio_iff.1 (h a))
  have : (HomologicalComplex.single (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ) 0).Linear K := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear K)
  exact (k.map (𝔸.of R)).comp ((𝔸.twistOf R L.deg).app N).inv ((Iso.comp_inv_eq _).2 (𝔸.toTwist_of R _ N).symm)
    ((Iso.comp_inv_eq _).2 (𝔸.toTwist_of R _ N).symm)

theorem hrank_times_eq_zero (fits : 𝔸'.Fits) {M : X.Sheaf (ModuleCat.{0} R)} {x : Subring.center X.A} {g a : X.G} {i : ℕ} (hx : x.1 ∈ X.deg g)
    (h : ∀ c ∈ ((M.mod (𝟭 _)).H i).deg a, x.1 • c = 0) : hrank (times x g ((𝔸'.of R).obj M)) a i = 0 := by
  let E := fits.elements' M
  let E' : fits.affine.Elements (fun g => g) (GrMod.twist M g) ((M.mod (𝟭 _)).twist g) :=
    ⟨fun _ _ => rfl, fun a => E.of (a + g), fun _ => E.injective _, E.mem_deg, fun h => E.of_act (by simpa)⟩
  have z : (𝔸'.ModuleCohomology R a i).map ((toTwistF X.deg _ x g).app M) = 0 := ModuleCat.hom_ext (LinearMap.ext fun b => E'.compare_injective a i
    ((E.compare_map E' a i ((toTwistF X.deg _ x g).app M) (u := LinearMap.lsmul X.A _ x.1) (fun _ => M.smul_of (𝟭 _) hx (add_comm ..)) b).symm.trans
      ((Variety.mapH_lsmul ..).trans ((h _ ((E.mem_deg_H a i).2 ⟨b, rfl⟩)).trans (map_zero _).symm))))
  rw [hrank_congr (.refl _) ((𝔸'.twistOf R g).app M) ((𝔸'.toTwist_of R x M).trans (Category.id_comp _).symm)]
  exact (hrank_largeLocalisation_map ..).trans ((congrArg erank z).trans (by simp))

theorem isIso_toH₀ [X.Projective] (fits : 𝔸'.Fits) (e : Enlargement C) {N : GrMod 𝒜 C} (h : X.SaturatedOn .univ (GrMod.el (N.restrict φ.deg φ.ring φ.mem))) (a) :
    IsIso ((𝔸.toH₀ e.R (φ.deg a)).app (N.map e.F)) ∧ IsIso ((𝔸'.toH₀ e.R a).app ((N.restrict φ.deg φ.ring φ.mem).map e.F)) :=
  have sat := GrMod.saturated_mod h (𝟭 C) e.F
  ⟨((φ.affine fits).elements N e.F).isIso_of_saturated a sat, (fits.elements _ e.F).isIso_of_saturated a sat⟩

variable [NeZero r] {s : Scale r}

theorem exists_gentle (L : Fin n → 𝔸.Line) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∃ c ≥ 0, ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)),
    Standard s σ → ∀ i, Gentle σ c (L i) := by
  choose v turns using 𝔸.eventually_turns
  choose c size using 𝔸.exists_esize_twist_le
  obtain ⟨w, l⟩ := Finite.exists_le fun i => v (L i).deg + v (-(L i).deg) + c (L i).deg
  refine ⟨w, fun s le => ?_⟩
  have := s.one_le_C
  have small : s.ε ≤ π / 6 := by linarith [s.le, pi_gt_three]
  refine ⟨s.C * (w * s.C), by positivity, fun R _ _ σ h i => ?_⟩
  have := l i
  refine ⟨(turns _ s (by omega) R σ h).mono small, ((turns _ s (by omega) R σ h).mono small).below, fun E => ?_⟩
  have : ‖(FinPart.map (𝔸.twist R (L i).deg)).obj E‖ ≤ w * ‖E‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg w.cast_nonneg (FinPart.norm_nonneg _)), ENNReal.ofReal_mul w.cast_nonneg, FinPart.ofReal_norm,
      FinPart.ofReal_norm, ENNReal.ofReal_natCast]
    exact (size _ R E.obj).trans (by gcongr; omega)
  grw [h.mass_le, this, h.norm_le E]; exact le_of_eq (by ring)

theorem Cutoff.isIso_times {σ : Stability (𝔸.Mod R)} {Y : 𝔸.Large R} (a : Cutoff s σ Y) {L : Fin n → 𝔸.Line} {c : ℝ} (gentle : ∀ i, Gentle σ c (L i))
    (avoids : ∀ i, IsIso (times (L i).x (L i).deg Y)) {g : G} (m : g ∈ AddSubmonoid.closure (.range fun i => (L i).deg)) {f : Subring.center B}
    (h : IsIso (times f g Y)) : IsIso (times f g (cone a.j)) := by
  suffices ∃ x : Subring.center B, x.1 ∈ 𝒜 g ∧ ∀ Y : 𝔸.Large R, (∀ i, IsIso (times (L i).x (L i).deg Y)) → IsIso (times x g Y) from
    have ⟨_, _, k⟩ := this
    isIso_times_cut a.below a.upper (k _ fun i => (gentle i).avoids_cut a.below a.upper (avoids i)) (k _ avoids) h
  clear h
  induction m using AddSubmonoid.closure_induction with
  | mem g m => obtain ⟨i, rfl⟩ := m; exact ⟨_, (L i).x_mem, fun _ h => h i⟩
  | zero => exact ⟨1, SetLike.one_mem_graded 𝒜, fun Y _ => isIso_times_one Y⟩
  | add g e _ _ p q =>
    obtain ⟨⟨x, hx, p⟩, y, hy, q⟩ := And.intro p q
    exact ⟨x * y, SetLike.mul_mem_graded hx hy, fun Y h => by have := p Y h; have := q Y h; rw [times_mul hx y (add_comm e g)]; infer_instance⟩

variable [X.Projective]

theorem Cutoff.off (fits : 𝔸'.Fits) {e : Enlargement C} {σ : Stability (𝔸.Mod e.R)} {σ' : Stability (𝔸'.Mod e.R)} (h : Standard s σ) (h' : Standard s σ')
    {N : GrMod 𝒜 C} (a : Cutoff s σ ((𝔸.of e.R).obj (N.map e.F))) (sat : X.SaturatedOn .univ (GrMod.el (N.restrict φ.deg φ.ring φ.mem)))
    {y : X.A} {m D c j : ℕ} {ε : ℝ} (hy : y ∈ X.deg (m • 𝔸'.h)) (p : (GrMod.mod (N.restrict φ.deg φ.ring φ.mem) e.F).SmallPoles 𝔸'.h y m ε D c)
    (hε : 0 ≤ ε) (hm : 0 < m) (hj : 0 < j) (b₀ : 0 ≤ s.b₀) (b₁ : ε * s.b₁ + c ≤ j * m) (small : r * ((c + j) * m) ≤ s.v) {x : Subring.center B} (hx : φ.ring y = x) :
    Off x (cone a.j) := by
  have := s.pos; have := s.le
  obtain ⟨M, f, inj, poles, higher⟩ := exists_bounded_poles p hy j
  have : Mono f := (GrMod.mono_iff f).2 fun a => (ModuleCat.mono_iff_injective _).2 (inj a)
  let y' : Subring.center X.A := ⟨y, by simp [Subring.center_eq_top]⟩
  have mem : (y' ^ (c + j)).1 ∈ X.deg (((c + j) * m) • 𝔸'.h) := mul_smul (c + j) m 𝔸'.h ▸ SetLike.pow_mem_graded _ hy
  have i : (φ.push e.R).obj ((𝔸.of e.R).obj (N.map e.F)) ≅ (𝔸'.of e.R).obj ((N.restrict φ.deg φ.ring φ.mem).map e.F) :=
    (φ.pushOf e.R).app _ ≪≫ (𝔸'.of e.R).mapIso (GrMod.isoMk (fun _ => .refl _) fun _ _ _ => rfl)
  let u := (φ.push e.R).map a.j ≫ i.hom
  have iso : cone u ≅ (φ.push e.R).obj (cone a.j) := coneCongr (.refl _) i (Category.id_comp _).symm ≪≫ coneMap ..
  refine .of_push φ (y := y') hy hx (Off.of_pow (off_cone h' (A := (FinPart.map (φ.push e.R)).obj a.A) u
    (((h.turns_push φ h').below a.below).mono (by linarith [a.mem.2]))
    ((a.lines.mono (by linarith [a.mem.1])).of_iso ((𝔸'.U e.R).mapIso iso ≪≫ (φ.pushCompUnderlyingIso e.R).app _).symm) mem small b₀
    (fun a => (isIso_toH₀ φ fits e sat a).2) (fun _ => (e.elen_obj _).trans_ne ENNReal.ofReal_ne_top) f (fun b l => ?_) (fun b t => ?_)
    fun b i l => ?_) |>.of_iso iso)
  · refine (ModuleCat.epi_iff_surjective _).2 fun t => ?_
    have := poles b 0 (le_trans (by gcongr; exact_mod_cast l) b₁) (b • 𝔸'.h) (by simp) t
    rwa [pow_zero, GrMod.act_one, e.F.map_id] at this
  · obtain ⟨l, le⟩ := exists_nat_ge (ε * b + c)
    have : l ≤ (j + (c + j) * l) * m := (le_add_left (Nat.le_mul_of_pos_left l (by omega))).trans (Nat.le_mul_of_pos_right _ hm)
    exact ⟨l, pow_mul y (c + j) l ▸ poles b ((c + j) * l) (le.trans (by exact_mod_cast this)) _ (by module) t⟩
  · lift i to ℕ using l.le
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < i by omega)
    exact hrank_times_eq_zero fits mem (higher i b)

structure Roofs (L : Fin n → 𝔸.Line) (b : ℕ) (M : ℝ) (η : ℕ → ℝ) (ρ : ℕ → ℕ) (T : Fin n → Bool → Finset K) (N : Cube n ⥤ GrMod 𝒜 C) : Prop where
  saturated (v) : X.SaturatedOn .univ (GrMod.el ((N.obj v).restrict φ.deg φ.ring φ.mem))
  size : ∀ d ≤ b, len ((N.obj corner).obj (d • 𝔸.h)) ≤ M
  disjoint (i) : Disjoint (T i true) (T i false)
  card (j : Fin n) (i : ℕ) : j < i → (T j true).card + (T j false).card ≤ ρ i
  ratio (v i σ) : v.side i = some σ → ∀ a, Ratio (∏ t ∈ T i σ, (.X - .C t)) ((N.obj v).act a (a + (L i).deg) (L i).x) ((N.obj v).act a _ (L i).y)
  near (i : Fin n) (u v) (f : u ⟶ v) : Step i u v → ∀ d ≤ b, isoError ((N.map f).app (d • 𝔸.h)) ≤ η (ρ i)

theorem exists_scale (r : ℕ) [NeZero r] : ∃ ε > (0 : ℝ), ∀ m > 0, ∀ c v : ℕ, ∃ (s : Scale r) (j : ℕ), s.b₀ = 0 ∧ v ≤ s.v ∧ 0 < j ∧
    ε * s.b₁ + c ≤ j * (m : ℕ) ∧ r * ((c + j) * m) ≤ s.v := by
  have := r.pos_of_neZero
  generalize hρ : Scale.reach r (1 / 10) = ρ
  refine ⟨1 / (2 * r * (ρ + 1)), by positivity, fun m pos c v => ?_⟩
  refine ⟨⟨1 / 10, by simp, le_rfl, 0, 2 * r * (m * (v + 2 * c + 1))⟩, v + 3 * c + 2, rfl, ?_, by simp, ?_, ?_⟩
  · exact le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left _ pos)) (Nat.le_mul_of_pos_left _ (by omega))
  · have r1 : (1 : ℝ) ≤ r := by exact_mod_cast this
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast pos
    simp only [Scale.b₁, hρ, zero_add]; push_cast
    calc _ ≤ (1 / (2 * r * (ρ + 1)) * ((ρ + 1) * (2 * r * (m * (v + 2 * c + 1)) + 2 * r)) + c : ℝ) := by gcongr <;> linarith
      _ = m * (v + 2 * c + 1) + 1 + c := by field_simp
      _ ≤ _ := by nlinarith [c.cast_nonneg (α := ℝ)]
  · calc _ ≤ r * ((2 * (v + 2 * c + 1)) * m) := by gcongr; omega
      _ = _ := by ring

theorem exists_descent (p : ℕ) [Fact p.Prime] [CharP k p] (fits : 𝔸'.Fits) (reg : 𝔸.Regular) (reg' : 𝔸'.Regular) (L : Fin n → 𝔸.Line) :
    ∃ ε > 0, ∀ m > 0, ∀ c, ∃ b, ∀ M, ∀ δ > 0, ∃ η W : ℕ → ℝ, (∀ l, 0 < η l) ∧
      ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K} (e : Enlargement C) (N : Cube n ⥤ GrMod 𝒜 C) (ρ T), Roofs φ L b M η ρ T N →
        ∃ (A : 𝔸.Mod e.R) (Q : 𝔸.Large e.R), IsExt A.obj ((𝔸.of e.R).obj ((N.obj corner).map e.F)) Q ∧
          Descends (fun i => (L i).deg) δ (W (ρ n)) A ∧
          (∀ y ∈ X.deg (m • 𝔸'.h), ∀ D, (GrMod.mod ((N.obj corner).restrict φ.deg φ.ring φ.mem) e.F).SmallPoles 𝔸'.h y m ε D c →
            ∀ x : Subring.center B, φ.ring y = x → Off x Q) ∧
          ∀ g ∈ AddSubmonoid.closure (.range fun i => (L i).deg), ∀ f : Subring.center B, Inverts g f.1 (N.obj corner) → IsIso (times f g Q) := by
  obtain ⟨ε, hε, scale⟩ := exists_scale r
  obtain ⟨v₁, std⟩ := exists_standard reg
  obtain ⟨v₂, std'⟩ := exists_standard reg'
  obtain ⟨v₃, gentle⟩ := exists_gentle L
  refine ⟨ε, hε, fun m hm c => ?_⟩
  obtain ⟨s, j, b₀, big, hj, b₁, small⟩ := scale m hm c (v₁ + v₂ + v₃)
  obtain ⟨w, hw, gentle⟩ := gentle s (by omega)
  refine ⟨s.b₁.toNat, fun M δ hδ => ?_⟩
  obtain ⟨η, W, pos, H⟩ := exists_cutoff s L hw (ENNReal.toReal_nonneg (a := ∑ _ ∈ Finset.Icc s.b₀ s.b₁, .ofReal M)) hδ
  refine ⟨η, W, pos, fun {K} _ _ C e N ρ T N' => ?_⟩
  have z {R : Type} [Ring R] (f : k →+* R) : (p : R) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  have zR := z ((algebraMap K e.R).comp (algebraMap k K))
  have : SameChar B e.R := ⟨p, Fact.out, z (φ.ring.comp (algebraMap k X.A)), zR⟩
  have : SameChar X.A e.R := ⟨p, Fact.out, z (algebraMap k X.A), zR⟩
  obtain ⟨σ, h⟩ := std s (by omega) e.R
  obtain ⟨σ', h'⟩ := std' s (by omega) e.R
  have sat v (d : ℤ) : IsIso ((𝔸.toH₀ e.R (d • 𝔸.h)).app ((N.obj v).map e.F)) := by
    rw [← φ.deg_h, ← map_zsmul]; exact (isIso_toH₀ φ fits e (N'.saturated v) _).1
  have hl v (d : ℤ) := (cohomologyLength_of_zero_eq_elen (𝔸 := 𝔸) ((N.obj v).map e.F) (d • 𝔸.h)).trans (e.elen_obj _)
  have sum v : ((𝔸.of e.R).obj ((N.obj v).map e.F)).hsum s {0} = ∑ d ∈ .Icc s.b₀ s.b₁, .ofReal (len ((N.obj v).obj (d • 𝔸.h))) :=
    Finset.sum_congr rfl fun d _ => (tsum_singleton ..).trans (hl v d)
  have root v i b q := rooted_of (L := L i) (N := (N.obj v).map e.F) fun a => (N'.ratio v i b q a).map e.F
  obtain ⟨a, descends⟩ := H h (gentle _ σ h) (N ⋙ GrMod.mapCoefficientsFunctor 𝒜 e.F ⋙ 𝔸.of e.R) T ρ
    (fun v => ⟨Finset.sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => cohomologyLength_of_obj_eq_zero _ _ (.inl j.2),
      (sum v).trans_ne (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)⟩)
    (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) ((sum _).trans_le (Finset.sum_le_sum fun d l => by
      rw [Finset.mem_Icc] at l
      lift d to ℕ using by omega
      rw [natCast_zsmul]; exact ENNReal.ofReal_le_ofReal (N'.size d (by omega))))) N'.disjoint N'.card root fun i u v f q d ⟨_, _⟩ => by
        have rk := (hrank_of_map_eq_imageLength (𝔸 := 𝔸) ((GrMod.mapCoefficientsFunctor 𝒜 e.F).map (N.map f)) (d • 𝔸.h)).trans (e.erank_map _)
        refine congr($(hl u d) + $(hl v d)).trans_le (le_of_le_of_eq ?_ congr(2 * $rk + _).symm)
        lift d to ℕ using by omega
        rw [natCast_zsmul, ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), two_mul]
        grw [← ENNReal.ofReal_add_le, ← ENNReal.ofReal_add_le]
        exact ENNReal.ofReal_le_ofReal (by linarith [N'.near i u v f q d (by omega), isoError_eq ((N.map f).app (d • 𝔸.h))])
  refine ⟨a.A, _, ext_cone a.j, descends, fun y hy D poles x => Cutoff.off φ fits h h' (N := N.obj corner) a (N'.saturated _) hy poles hε.le hm hj b₀.ge b₁ small,
    fun g hg f inv => a.isIso_times (gentle _ σ h) (fun i => (root corner i true rfl).isIso) hg ?_⟩
  have : IsIso ((toTwistF 𝒜 _ f g).app ((N.obj corner).map e.F)) := (GrMod.isIso_iff _).2 fun a =>
    have := inv a _ (add_comm g a); e.F.map_isIso ((N.obj corner).act a (a + g) f)
  exact IsIso.of_isIso_fac_right (𝔸.toTwist_of e.R f (g := g) ((N.obj corner).map e.F))

end RamanujanBound.Descent
