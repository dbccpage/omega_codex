import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Descent

noncomputable section
namespace QuaternionForms.Change
open GaussianFoundations.Laurent Set Function Filter MeasureTheory
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F F' D D' κ : Type} [VField F] [VField F'] [Fintype κ]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {π : ScaledHom D' D} {ψ : F →ᵥ F'}

theorem pair_mem_stab [VComplete F] {T : SeriesSpace F} {K} (k : T.IsKernel K) {a : Pair F} (h : a ⫫ T.frames) : T.pair a ∈ RIdeal.stab K := by
  obtain ⟨f, rfl, l⟩ := k.exists_img
  obtain ⟨z, s⟩ := Green.far_pair ((RIdeal.stab (img f)).comap T.pair.toRingHom)
    ((Green.far_apart T.frames).mono fun a p => by simpa [T.pair_fst (T.apart_frames p 0)] using k.stable (T.apart_frame p))
    ((Green.far_apart (T.frames 0)).mono fun a p => by
      simpa [T.pair_snd p] using (Apart.comm (a := C a) (l.of_frame (Series.C_apart₁ p))).mem_stab)
  exact Act.preserves_of_apart z s (T.lies_pair.of_frame (T.apart_frames h 0)) (img_apart (l.of_frame (T.apart_frames h 0)).symm).symm

theorem series_ext {A B ι : Type} [Ring A] [Ring B] (Φ Ψ : A⟦X⟧ →ₙ+* MvPowerSeries ι B) (i) (x : Φ X = .X i) (x' : Ψ X = .X i)
    (c : ∀ a, Φ (C a) = Ψ (C a)) (f) : Φ f = Ψ f :=
  Series.hom_ext Φ Ψ c (fun _ => x.trans x'.symm) (fun _ => (congrArg _ x').trans (by simp)) f

variable (h : S'.IsQuot S ψ.int π) (r : ConstResidue F) (T : SeriesSpace F')

def back : Const F' →ᵣ Const F := (exists_back h r).choose

@[simp] theorem map_back (a) : ψ.int (𝒪.ofConst F (back h r a)) = 𝒪.ofConst F' a := (exists_back h r).choose_spec a
@[simp] theorem back_forth (a) : back h r (forth h.toAbove a) = a := ofConst_injective (ψ.isometry_int.injective (by rw [map_back, map_const h.toAbove]))
@[simp] theorem forth_back (a) : forth h.toAbove (back h r a) = a := ofConst_injective (by rw [← map_const, map_back])

theorem series_back (f : MvPowerSeries κ (Const F')) : ψ.int.series ((𝒪.ofConst F).series ((back h r).series f)) = (𝒪.ofConst F').series f := by
  ext1; simp

def space : SeriesSpace F where
  frame := T.frame
  act := (back h r).series.toAct.comp (T.act.comp ψ.int.toAct)
  lies := T.lies.of (by simp +contextual)
  const {a} p := by simp [map_const h.toAbove, T.const ((forth h.toAbove).apart p)]
  rk_eq {a} p := fun ⟨s, w⟩ => by
    have w : Within 0 s (ψ.int a : F') := by simpa
    obtain ⟨n, d⟩ := (act_dvd T (ψ.int.apart p) w).exists
    exact (rk_series _ d).trans (by simpa using T.rk_eq (ψ.int.apart p) ⟨s, w⟩)
  cofinal := by
    obtain ⟨a, w⟩ := Valued.Depth.exists_int F zero_le_one one_lt_two
    obtain ⟨g, p⟩ := Green.far_copy (Green.far_apart T.frame) a
    replace w : Within 1 2 (g • a : 𝒪 F).val := w.smul g
    have w' : Within 1 2 (ψ.int (g • a) : F') := ψ.within_map.2 w
    obtain ⟨n, d, d'⟩ := ((dvd_act T (ψ.int.apart p) one_pos w'.le).and (act_dvd T (ψ.int.apart p) w')).exists
    exact ⟨g • a, 1, 2, n, p, one_pos, w, by simpa using map_dvd (back h r).series d, by simpa using map_dvd (back h r).series d'⟩

@[simp] theorem frames_space : (space h r T).frames = T.frames := rfl
@[simp] theorem perm_space : (space h r T).perm = T.perm := rfl

theorem series_actOver (a) : ψ.int.series ((space h r T).actOver (𝒪.ofConst F) a) = T.actOver (𝒪.ofConst F') (ψ.int a) := series_back h r _

theorem series_pair {a : Pair F} (p : a ⫫ T.frames 0) : ψ.int.series ((space h r T).pair a) = T.pair (up h.toAbove a) := by
  refine ConfigurationRing.eq_of_apart (ψ.int.series.toAct.comp (space h r T).pair) (T.pair.comp (up h.toAbove).toAct) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) p <;> intro a p
  · simp [(space h r T).pair_fst p, T.pair_fst (ψ.int.apart p), series_actOver]
  · simp [(space h r T).pair_snd p, T.pair_snd (ψ.int.apart p)]

@[simp] def upArg : Arg 2 (𝒪.ofConst F) → Arg 2 (𝒪.ofConst F')
  | .var j => .var j
  | .pt _ => .pt (.id F')

theorem series_subst (i) {y : Arg 2 (𝒪.ofConst F)} (p : y.Plain) (f) :
    ψ.int.series ((space h r T).subst i y f) = T.subst i (upArg y) (ψ.int.series f) := by
  refine series_ext (ψ.int.series.toAct.toNonUnitalRingHom.comp ((space h r T).subst i y))
    ((T.subst i (upArg y)).comp ψ.int.series.toAct.toNonUnitalRingHom) i (by simp) (by simp) (fun a => ?_) f
  simp only [NonUnitalRingHom.comp_apply, Act.coe_toNonUnitalRingHom, NHom.coe_toAct, NHom.series_C₁, SeriesSpace.subst_C]
  obtain j | x := y
  · simp only [upArg, SeriesSpace.arg_var, NHom.series_inVar, map_smul, ← SeriesSpace.actOver_apply, series_actOver, perm_space]
  · simp [show x = _ from p]

variable [VComplete F'] (Δ' : Disc S') (P : Profile D)

variable (ψ π) in
def ker : RIdeal (𝒪 F)⟦X⟧ := RIdeal.pull ψ.int.series (Δ'.K (P.comap π))

theorem mem_ker {f} : f ∈ ker π ψ Δ' P ↔ ψ.int.series f ∈ Δ'.K (P.comap π) := .rfl

include h in
theorem push_ker : RIdeal.push ψ.int.series (ker π ψ Δ' P) = Δ'.K (P.comap π) := by
  obtain ⟨f, i, k⟩ := exists_fixed_generator π Δ' P
  choose g e using fun m => h.fixed (k m)
  obtain rfl : ψ.int.series (PowerSeries.mk g) = f := PowerSeries.ext (by simpa)
  rw [ker, ← i, ← RIdeal.push_img, (RIdeal.gc _).l_u_l_eq_l]

theorem basis_ker {p : κ → Const F'} {b : κ → (Const F')⟦X⟧}
    (B : IsBasisMod C (Δ'.K (P.comap π)) (fun i => 𝒪.ofConst F' (p i)) fun i => (𝒪.ofConst F').series (b i)) :
    IsBasisMod C (ker π ψ Δ' P) (fun i => 𝒪.ofConst F (back h r (p i))) fun i => (𝒪.ofConst F).series ((back h r).series (b i)) := by
  have inj := ψ.isometry_int.injective
  refine ⟨fun i => inj (by simpa using B.idem i), fun i => PowerSeries.ext fun n => inj (by simpa using congrArg (coeff n) (B.mul i)), fun f => ?_,
    fun c m i => inj ?_⟩
  · choose c e using fun i => h.fixed (a := B.rem (ψ.int.series f) i) fun σ o => rem_fixed Δ' B o (PowerSeries.ext (by simp [h.comm, o])) i
    exact ⟨c, by simpa only [mem_ker, map_sub, map_sum, map_mul, series_back, NHom.series_C₁, e] using B.sub_rem _⟩
  · simp only [mem_ker, map_sum, map_mul, series_back, NHom.series_C₁] at m
    simpa using B.free _ m i

theorem isKernel_ker : (space h r Δ'.toSeriesSpace).IsKernel (ker π ψ Δ' P) := by
  have k := Δ'.isKernel (P.comap π)
  obtain ⟨m, p, b, -, B⟩ := exists_basis k
  refine ⟨k.lies.of fun g e => ?_, fun p f m => ?_, m, _, _, basis_ker h r Δ' P B⟩
  · ext f; rw [RIdeal.mem_copy, mem_ker, map_smul, ← RIdeal.mem_copy, e, mem_ker]
  · rw [mem_ker, map_mul, series_actOver]; exact k.stable (ψ.int.apart p) _ m

variable [VComplete F]

theorem push_ideal (i) {y : Arg 2 (𝒪.ofConst F)} (p : y.Plain) :
    RIdeal.push ψ.int.series ((space h r Δ'.toSeriesSpace).ideal (ker π ψ Δ' P) i y) = Δ'.ideal (Δ'.K (P.comap π)) i (upArg y) := by
  obtain ⟨f, e, l⟩ := (isKernel_ker h r Δ' P).exists_img
  rw [SeriesSpace.IsKernel.ideal_eq e l, RIdeal.push_img, series_subst h r _ i p,
    SeriesSpace.IsKernel.ideal_eq (f := ψ.int.series f) (by rw [← RIdeal.push_img, e, push_ker h]) (ψ.int.series.lies l)]

theorem mem_ideal {i f} {y : Arg 2 (𝒪.ofConst F)} (p : y.Plain) (m : f ∈ (space h r Δ'.toSeriesSpace).ideal (ker π ψ Δ' P) i y) :
    ψ.int.series f ∈ Δ'.ideal (Δ'.K (P.comap π)) i (upArg y) := push_ideal h r Δ' P i p ▸ RIdeal.mem_push _ m

def quot : Disc S where
  toSeriesSpace := space h r Δ'.toSeriesSpace
  K := ker π ψ Δ'
  isKernel := isKernel_ker h r Δ'
  residue := r
  anti _ _ l _ m := Δ'.anti (Profile.comap_mono π l) m
  len_eq P a p := by
    obtain ⟨m, q, b, -, B⟩ := exists_basis (Δ'.isKernel (P.comap π))
    have e := series_pair h r Δ'.toSeriesSpace (Δ'.apart_frames p 0)
    have p' : up h.toAbove a ⫫ Δ'.frames := NHom.apart _ p
    rw [← len_series ψ (basis_ker h r Δ' P B) B (fun _ => id) (by simp) (fun _ => series_back ..) (pair_mem_stab (isKernel_ker h r Δ' P) p)
      (e ▸ pair_mem_stab (Δ'.isKernel _) p'), e, Δ'.len_eq _ p', ← P.map_measure_comap h.surjective, lintegral_map _ π.measurable]
    · refine lintegral_congr fun σ => ?_
      have : ((S'.move σ (.id F')).pair (.id F')).comp (up h.toAbove) = ψ.int.comp ((S.move (π σ) (.id F)).pair (.id F)) :=
        ConfigurationRing.hom_ext (by simp [map_const h.toAbove]) (by simp [h.comm])
      rw [← NHom.comp_apply, this]; simp
    · simpa [comp_def] using (Pt.measurable_len a).comp (Green.continuous_pair S (x := .id F) (by simp [Point.depth]) (.id F)).measurable
  shift_le := h.surjective.forall.2 fun τ P => (RIdeal.push_le _).2 fun f m => by
    rw [mem_ker, Profile.comap_shift, show ψ.int.series ((S.int (π τ)).series f) = (S'.int τ).series (ψ.int.series f) from
      PowerSeries.ext (by simp [h.comm])]
    exact Δ'.shift_le _ _ (RIdeal.mem_push _ m)
  adj_le P := by
    let θ := (𝒪.ofConst F).comp ((back h r).comp Δ'.residue.red)
    have e P i j : RIdeal.push θ.series (Δ'.ideal (Δ'.K (Profile.comap P π)) i (.var j : Arg 2 (𝒪.ofConst F'))) =
        (space h r Δ'.toSeriesSpace).ideal (ker π ψ Δ' P) i (.var j : Arg 2 (𝒪.ofConst F)) := by
      erw [← push_ideal h r Δ' P i (y := .var j) trivial]
      rw [RIdeal.push_push _ _ (θ.comp ψ.int).series (by simp)]
      exact SeriesSpace.series_ideal _ _ (NHom.ext (by simp [θ, map_const h.toAbove])) _
    rw [← e, ← e, Profile.comap_adj]
    exact RIdeal.push_mono _ (Δ'.adj_le _)
  binomial_le {B Q P} A i f m := by
    have := Δ'.binomial_le (A.comap π) (i.comap π) ⟨mem_ideal h r Δ' P (y := .pt _) rfl m.1, mem_ideal h r Δ' A (y := .pt _) rfl m.2⟩
    obtain ⟨_, p, b, l, u⟩ := exists_basis (Δ'.isKernel (B.comap π))
    obtain ⟨_, p', b', l', u'⟩ := exists_basis (Δ'.isKernel ((A + Q).comap π))
    have L : Lies (range (Δ'.frames 0)) (p, b, p', b') := by simp_all only [lies_prod, and_self]
    refine mem_of_series ψ ((isKernel_ker h r Δ' B).tower (isKernel_ker h r Δ' (A + Q)) zero_ne_one (y := .var 1) (by simp) (by simp [Point.depth])
      (L.of (by simp +contextual [funext_iff, ← map_smul])) (basis_ker h r Δ' _ u) (basis_ker h r Δ' _ u'))
      ((Δ'.isKernel _).tower (Δ'.isKernel _) zero_ne_one (y := .var 1) (x := .id F') (by simp) (by simp [Point.depth]) L u u')
      ((RIdeal.push_le _).1 ?_) (by simp) (fun _ => by simp only [map_mul, NHom.series_inVar, map_smul, series_back, perm_space]) this
    rw [RIdeal.push_sup, push_ideal h r Δ' _ _ (y := .var 1) trivial, push_ideal h r Δ' _ _ (y := .pt _) rfl]; rfl

end QuaternionForms.Change
