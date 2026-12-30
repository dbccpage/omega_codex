import Gln.GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Fourier
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {U : Ultrafilter ℕ} {X X' : ℕ → Ser (Ser F)} {Z Z' : Ser (Ser (UltraPower F U))}

structure Limit (X : ℕ → Ser (Ser F)) (Z : Ser (Ser (UltraPower F U))) : Prop where
  bounded : ∃ m : ℤ, Z ∈ Val₂ m m ∧ ∀ n, X n ∈ Val₂ m m
  eq (i j) : coeff i (coeff j Z) = UltraPower.mk U fun n => coeff i (coeff j (X n))

variable (U) in
theorem exists_limit {m : ℤ} (h : ∀ n, X n ∈ Val₂ m m) : ∃ Z, Limit (U := U) X Z :=
  (exists_coeff₂_eq (a := m) (b := m) fun _ _ l => by simp [Val₂.coeff_eq_zero (h _) l]).imp fun _ k => ⟨⟨m, k.1, h⟩, k.2⟩

namespace Limit

theorem plane : Limit X Z → Z ∈ plane _ ∧ ∀ n, X n ∈ plane F := fun ⟨⟨_, h, k⟩, _⟩ => ⟨Val₂.plane h, fun n => Val₂.plane (k n)⟩

theorem const {X : Ser (Ser F)} (h : X ∈ Ser.plane F) : Limit (fun _ => X) (Ser.map (Ser.map (UltraPower.diag U)) X) :=
  ⟨by simpa using exists_val₂ h, by simp [plane_series h, plane_coeff h]⟩

theorem copy (h : Limit X Z) (g : Sym) : Limit (g • X ·) (g • Z) :=
  ⟨h.1.imp fun _ k => ⟨Val₂.copy k.1, fun n => Val₂.copy (k.2 n)⟩, by simp [coeff₂_smul, h.plane, h.eq]⟩

theorem mul : Limit X Z → Limit X' Z' → Limit (fun n => X n * X' n) (Z * Z') := fun ⟨⟨m, h, k⟩, e⟩ ⟨⟨m', h', k'⟩, e'⟩ =>
  ⟨⟨m + m', mod_cast Val₂.mul h h', fun n => mod_cast Val₂.mul (k n) (k' n)⟩, fun i j => by
    simp only [coeff₂_mul h h', coeff₂_mul (k _) (k' _), e, e', ← map_mul, ← map_sum]; congr 1; ext; simp⟩

end Limit

namespace Disc
variable (𝒟 : Disc F G)

theorem box_ne_zero (φ : F →ₒ F') {a b : Frame} {g : Sym} {Z A A' x} (p : Z ∈ plane F') (z : Z ≠ 0) (ab : a ⫫ b) (h : (a, b, Z) ⫫ (g • a, g • b, g • Z))
    (o : IsOpen A) (o' : IsOpen A') (m : x ∈ A) (m' : 1 ∈ A') : Ser.map (Ser.map φ) (𝒟.box a b (g • a) (g • b) A A') * (Z * g • Z) ≠ 0 := fun e => by
  let ι := AlgClosure.emb (Ser F')
  let P : Point (ι.comp (C.comp φ)) := { c := ι.scalar (t F'), n := 1 }
  obtain ⟨u, s⟩ := Cover.iso_one_iff.1 (((AlgClosed.iso_one (𝒟.Y.image (ι.comp (Ser.map φ)))).image C).trans (by simp))
  simp only [prod_apart, apart_prod] at h
  obtain ⟨⟨_, _, i⟩, ⟨_, _, j⟩, k, l, v⟩ := h
  let W := Ser.map ι (Ser.swap Z)
  have copy (g : Sym) : Ser.map ι (Ser.swap (g • Z)) = g • W := p.elim fun n k => by rw [Ser.swap.map_smul (n := n) g k, map_smul]
  replace e : 𝒟.fibre P a (g • a) A * (u (g • b) * (u b)⁻¹) A' * (W * g • W) = 0 := by
    have k := 𝒟.poles.meromorphic.series
    have : P.emb = ((Ser.map ι).comp (Ser.map (Ser.map φ))).comp mulVar := hom_ext (by simp) (by simp [P, Point.val])
    replace e := congrArg (fun X => Ser.map ι (Ser.swap X)) e
    rw [← s (by apart), fibre_apply, this, ← copy]
    simp (disch := in_plane) only [box, map_mul, swap_mul, swap_map] at e
    simpa [k, -Ser.map_map, -map_comp_map] using e
  obtain ⟨B, mb, sub, n⟩ : ∃ B, MeasurableSet B ∧ B ×ˢ B ⊆ {v | v.1 * v.2⁻¹ ∈ A'} ∧ u b B * W ≠ 0 := by
    by_contra! no
    refine z ((swap_eq_zero p).1 ((map_eq_zero_iff _ (Ser.map ι).injective).1 (eq_zero_of_val fun n => ?_)))
    suffices Side.left.mul 1 (Side.left.mul (u b univ) W) ∈ Val n by simpa only [Label.univ, Side.one_mul]
    refine val_of_local _ fun y _ => ?_
    have : {v : G × G | v.1 * v.2⁻¹ ∈ A'} ∈ 𝓝 (y, y) := ContinuousAt.eventually_mem (by fun_prop) (o'.mem_nhds (by simpa))
    obtain ⟨V, v, l⟩ := mem_prod_self_iff.1 (nhds_prod_eq (x := y) (y := y) ▸ this)
    filter_upwards [eventually_smallSets_subset.2 v] with B i k
    simp [no B k ((Set.prod_mono i i).trans l)]
  have move {γ : Type} [MulAction Sym γ] {y : γ} {Z} (p : Z ∈ plane F') (h : Z ⫫ y) := (Ser.map ι).apart (swap_apart p h)
  have q := copy_mem_plane (g := g) p
  replace i : W ⫫ _ := move p i; replace j : W ⫫ _ := move p j
  replace k := copy g ▸ move q k.symm; replace l := copy g ▸ move q l.symm; replace v : _ ⫫ W := copy g ▸ move q (move p v).symm
  have := ab.smul g; clear_value W
  refine (𝒟.connected_fibre P).mul_ne_zero (.id _) (a := a) (b := g • a) (X' := u (g • b) B * g • W) (by apart) o ⟨x, m⟩ n
    (by simpa using (smul_ne_zero_iff_ne g).2 n) ?_
  have absorb : u (g • b) B * u b B * (u (g • b) * (u b)⁻¹) A' = u (g • b) B * u b B := by
    obtain ⟨Q, x, y⟩ := (Apart.labels (u := u (g • b)) (v := u b) (by apart)).exists_pair
    rw [← x, ← y, ← apply_prod _ mb mb, inv_map, map_mul_map, map_apply _ o'.measurableSet]
    exact mul_of_subset (o'.measurableSet.preimage (by fun_prop)) sub
  replace e := congrArg (u (g • b) B * u b B * ·) e
  have c : Commute (u (g • b) B * u b B) (𝒟.fibre P a (g • a) A) := Apart.commute (by apart)
  have c' : Commute (u b B * W) (u (g • b) B) := Apart.commute (by apart)
  rw [mul_zero, ← mul_assoc, c.left_comm, absorb] at e
  rw [OpHom.id_apply, OpHom.id_apply, mul_assoc, c'.left_comm]; simpa only [mul_assoc] using e

open scoped ComplexOrder Matrix in
variable {𝒟} in
theorem Harmonic.eq_one [𝒟.HasEquivalentFibres] {p q : Point φ} {ν} (h : 𝒟.Harmonic p q ν) {ρ : Irrep G} (e : fourier ρ ν = 1) (x) : ρ.hom x = 1 := by
  by_contra ne
  have := h.1.1; have := ρ.continuous; have D := 𝒟.one_le
  let χ (g) := ((ρ.hom g - 1)ᴴ * (ρ.hom g - 1)).trace.re
  have c : Continuous χ := by fun_prop
  have real (g) := Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self (ρ.hom g - 1)).trace_nonneg
  have pos (g) : 0 ≤ χ g := (real g).1
  have zero {g} (l : χ g ≤ 0) : ρ.hom g = 1 :=
    sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext (l.antisymm (pos g)) (real g).2.symm))
  have kernel : χ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg pos (h.integrable c)).1 <| by
    have (g : G) : χ g = 2 * (ρ.dim - (1 * ρ.hom (g * 1)).trace.re) := by
      have : (ρ.hom g)ᴴ * ρ.hom g = 1 := by rw [← Matrix.star_eq_conjTranspose, ρ.star_eq, ← map_mul]; simp
      simp [χ, sub_mul, mul_sub, this]; ring
    simp only [this, integral_const_mul]; rw [integral_sub h.integrable h.integrable, h.mean]; simp [e]
  obtain ⟨δ, δp, gap⟩ := isCompact_univ.exists_forall_le' (f := fun g => (χ (x * g) + χ g) / 4) (a := 0) (by fun_prop) fun g _ => not_le.1 fun l =>
    ne (by simpa [zero (g := g) (by linarith [pos (x * g)])] using zero (g := x * g) (by linarith [pos g]))
  have : ∀ᶠ v : G × G in 𝓝 (x, 1), ∀ g ∈ univ, 3 * δ < χ (v.1 * g * v.2) + χ g :=
    isCompact_univ.eventually_forall_of_forall_eventually fun g m => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp only [mul_one]; linarith [gap g m])
  obtain ⟨A, A', oa, m, oa', m', far⟩ := mem_nhds_prod_iff'.1 this
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨_, fresh⟩ := Frame.exists_fresh (a, b)
  choose Θ o _ using fun n : ℕ => 𝒟.exists_outer (f := fun g => n * max 0 (χ g - δ)) (by fun_prop) ab fresh.symm
  have val (n) := (o n).val (s := .left) (r := 0) fun _ => by dsimp; positivity
  obtain ⟨Z, lim⟩ := exists_limit (hyperfilter ℕ) fun n => Val₂.mono (val n) ((Int.floor_le _).trans (by linarith)) (Int.floor_le _)
  obtain ⟨g, i⟩ := exists_apart_copy ((a, b, Z), Θ) ((a, b, Z), Θ)
  have prod := (Limit.const (Val₂.plane (box_val : 𝒟.box a b (g • a) (g • b) A A' ∈ _))).mul (lim.mul (lim.copy g))
  refine 𝒟.box_ne_zero _ lim.plane.1 (fun z => ?_) ab (apart_prod.1 (prod_apart.1 i).1).1.symm oa oa' m m' (ext₂ prod.plane.1 (zero_mem _) fun k l => ?_)
  ·
    let B := {g | χ g < δ}
    obtain ⟨S, le⟩ := exists_rk_eval_le φ (p.val / q.val) q.val 0 (0 - 3 * 𝒟.D) (1 + 600 * 𝒟.D * p.n)
    refine 𝒟.c_ne_zero p q ab (B := B) (isOpen_lt c continuous_const) ⟨1, by simpa [B, χ]⟩ (norm_le_zero_iff.1 ?_)
    refine (ge_of_tendsto' (tendsto_finsetSum S fun s _ => UltraPower.tendsto_rank (hyperfilter ℕ) _) fun n => .trans ?_ (le _ (val n))).trans (by simp [← lim.eq, z])
    have v := h.above (o n) .right (B := B) (r := 0) fun g m => by
      dsimp; rw [integral_eq_zero_of_ae (kernel.mono fun y e => by simp [show χ (y * g) = χ g by simp [χ, zero e.le], le_of_lt (a := χ g) m])]; simp
    rw [← rk_idem (idem ..) one_pos, ← (o n).cancel h.lt .left (𝒟.c p q a b B)]
    exact rk_mul_val v
  · simp only [prod.eq, map_zero]
    refine (UltraPower.mk_congr _ (Nat.hyperfilter_le_atTop ?_)).trans (map_zero _)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const δp).eventually_gt_atTop (l + 10 * 𝒟.D)] with n big
    refine Val₂.coeff_eq_zero (((o n).analytic .left).mul (k := fun _ => n * δ) ((o n).copy g) (by fun_prop) ab ?_ fun x i y j g => ?_).val (.inr (by linarith))
    · exact (i.of (by simp +contextual)).symm.of (by simp +contextual [funext_iff])
    · have := far (a := (x, y)) ⟨i, j⟩ g trivial
      simp only [Side.left_sign, one_mul, ← mul_add]; gcongr
      linarith [le_max_right 0 (χ g - δ), le_max_right 0 (χ (x * g * y) - δ)]

end Disc
end GaussianFoundations.Laurent.Dirichlet
