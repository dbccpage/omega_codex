import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Periods
import Gln.GaussianModel.Foundations.Motives.Reductions.TypicalPlaces
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Filter Topology Set Galois Rules MeasureTheory Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {F : SubField L} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  (D : PrimeDivisors L Nat.Primes) (ρ : Acts Z F) (θ : PrimePlace L → Z)

def Agrees (X : L.Sub ι) : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ x in most D, thickDist D x (h * Z.exp z) (ρ z X) (ρ (z * (θ x)⁻¹) X) ≤ ε

variable {D ρ θ} in
theorem Agrees.step {X : L.Sub ι} {Y : L.Sub κ} {B : L.Sub μ} (x : Agrees D ρ θ X) (y : Agrees D ρ θ Y) (H : ∀ z, ∃ f, Typical f ∧ ∀ v, RegularPlace v → ∀ a > 0, ∀ u,
    locDist v a (ρ z B) (ρ u B) ≤ 2 * (locDist v a (ρ z X) (ρ u X) + locDist v a (ρ z Y) (ρ u Y) + f v a)) : Agrees D ρ θ B := fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨h, p, x⟩ := x _ e
  obtain ⟨k, q, y⟩ := y _ e
  refine ⟨min h k, lt_min p q, fun z => ?_⟩
  obtain ⟨f, t, H⟩ := H z
  have n := mul_pos (lt_min p q) (Z.exp_pos z)
  classical
  filter_upwards [x z, y z, t.most D e n, (t.mono (g := fun v a => if RegularPlace v then f v a else ε) (by simp +contextual)).most D e n,
    most_le_likely likely_order_pos] with ω a b c r o
  replace r : RegularPlace ω.2 := by_contra fun k => by linarith [(ite_eq_right k).symm.trans_le (r _ le_rfl)]
  replace a := (monotone_thickDist ω _ _ (mul_le_mul_of_nonneg_right (min_le_left h k) (Z.exp_pos z).le)).trans a
  replace b := (monotone_thickDist ω _ _ (mul_le_mul_of_nonneg_right (min_le_right h k) (Z.exp_pos z).le)).trans b
  exact (H _ r _ (mul_pos n (mul_pos (weight_pos _) o)) _).trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) (c _ le_rfl)) zero_le_two).trans (by linarith))

def agreeing : SubField L where
  Mem X := F X ∧ Agrees D ρ θ X
  top := ⟨by simp, fun ε e => ⟨1, one_pos, fun z => .of_forall fun x => (locDist_le ..).trans (by simp [e.le])⟩⟩
  inf {_ _ X Y} x y := ⟨F.inf x.1 y.1, x.2.step y.2 fun z => ⟨_, (Follows.leaf (ρ z X)).inf (.leaf (ρ z Y)), fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X ⊓ Y))) = rk (redAt v a (ρ u (X ⊓ Y))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.inf x.1 y.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_inf _ x.1 y.1, PHom.map_inf _ x.1 y.1]
    grw [(redAt v a).inf_le (ρ u X), excess_le_dist₂, dist_triangle_left _ _ (redAt v a (ρ z X) ⊓ redAt v a (ρ z Y)), dist_inf_inf]⟩⟩
  map {_ _ _ _ f X} x := ⟨F.map x.1, x.2.step x.2 fun z => ⟨_, (Follows.leaf (ρ z X)).map f, fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X.map f))) = rk (redAt v a (ρ u (X.map f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.map x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_map _ f x.1, PHom.map_map _ f x.1]
    grw [← (redAt v a).map_le (ρ u X), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (ρ z X)).map f), dist_map_le]
    linarith [dist_nonneg (x := redAt v a (ρ z X)) (y := redAt v a (ρ u X))]⟩⟩
  comap {_ _ _ _ f X} x := ⟨F.comap x.1, x.2.step x.2 fun z => ⟨_, typical_sup (.map f ⊤) (ρ z X), fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X.comap f))) = rk (redAt v a (ρ u (X.comap f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.comap x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_comap _ f x.1, PHom.map_comap _ f x.1]
    grw [(redAt v a).comap_le (ρ u X), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (ρ z X)).comap f), dist_comap_le]
    rw [dist_comm (Lin.Sub.comap ..), dist_of_le ((redAt v a).comap_le (ρ z X) f), redAt_map (v := v) (a := a) f Neutral.top]
    simp only [Spec.rk_eq, rk_comap, exc, Lax.map_top]
    linarith [dist_nonneg (x := redAt v a (ρ z X)) (y := redAt v a (ρ u X))]⟩⟩
  closed ι _ := isClosed_of_closure_subset fun X m => by
    have x : F X := closure_minimal (fun _ h => h.1) (F.closed ι) m
    refine ⟨x, fun ε e => ?_⟩
    replace e : 0 < ε / 3 := by positivity
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ e
    refine (y.2 _ e).imp fun h k => ⟨k.1, fun z => (k.2 z).mono fun ω l => (locDist_le_add _ _ _ _ _ _).trans ((add_le_add l le_rfl).trans ?_)⟩
    simp only [PartialRankEmbedding.dist_eq _ x y.1]; linarith
  perm_mem g X x := ⟨F.perm_mem g x.1, by simpa only [Agrees, thickDist, PartialFieldEmb.map_perm _ g x.1, locDist_perm] using x.2⟩

variable {D}

structure Inside (q : Onto Z Z') (C : FullCurve D Z') : Prop where
  mem (w ψ) : F (C.K w ψ)
  act (u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → ρ u (C.K w ψ) = C.K w (Z'.shift (q u) ψ)

theorem locDist_shift_le {C : FullCurve D Z'} {α w u z v a} {δ : ℝ} (o : IsOpenProfile α) (d : 0 ≤ δ) (m : (1 + δ) * mass α < (w : ℕ))
    (h : ReductionLE v a (C.K w ((1 + δ) • Z'.shift u α)) (C.K w (Z'.shift z α))) : locDist v a (C.K w (Z'.shift z α)) (C.K w (Z'.shift u α)) ≤ 2 * δ := by
  have n := mass_nonneg o.profile
  have l : mass α < w := by nlinarith
  have o' := (o.shift u).smul (t := 1 + δ) (by linarith)
  grw [locDist_comm, locDist_le_add _ _ _ _ (C.K w ((1 + δ) • Z'.shift u α)) (C.K w (Z'.shift z α))]
  rw [h, dist_self, dist_comm, C.dist_K_of_le (o.shift u) o' (by simpa) (le_smul_of_one_le_left (o.shift u).nonneg (by simpa)), C.rk_K o' (by simpa),
    C.rk_K (o.shift z) (by simpa)]
  simp only [mass_smul, mass_shift, sub_div, mul_div_assoc]
  nlinarith [div_le_one_of_le₀ l.le (n.trans l.le)]

variable {ρ θ} {q : Onto Z Z'} {C : FullCurve D Z'}

theorem Inside.agrees (i : Inside ρ q C) (e : C.frob = q ∘ θ) {α} {w : ℕ} (o : IsOpenProfile α) (k : ∀ z, 0 < α z → -1 ≤ Z'.pos z ∧ α z = 1) (m : mass α < w) :
    agreeing D ρ θ (C.K w α) := by
  refine ⟨i.mem .., fun ε p => ?_⟩
  obtain ⟨δ, l, d, d'⟩ := ((nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun δ => (1 + δ) * mass α) (g := fun _ => (w : ℝ)) (by fun_prop) (by fun_prop)
    (by simpa)) |> Eventually.and) (Ioo_mem_nhdsGT (half_pos p))).exists
  refine ⟨δ * Real.exp (-1), by positivity, fun z => most_le_likely (likely_of_ae (C.eventually_good.mono fun p g => (C.crossing_all p g).mono fun v h => ?_))⟩
  have z0 := Z.exp_pos z
  rw [thickDist, i.act _ o m, i.act _ o m]
  refine (locDist_shift_le o d.le l ?_).trans (by linarith)
  convert h w _ _ ((o.shift (q (z * (θ (p, v))⁻¹))).smul (t := 1 + δ) (by linarith)) (o.shift (q z)) (by simpa) (δ * Real.exp (-1) * Z.exp z) (by positivity)
    fun y n => ?_ using 1
  · ring
  obtain ⟨a, b⟩ := k _ n
  simp only [Z'.pos_mul, Z'.pos_inv, q.pos_hom] at a
  simp [Flow.shift, e, mul_assoc, b, Flow.exp, ← Real.exp_add, div_le_iff₀ (Real.exp_pos _), d]; linarith

def halfBandIndicator (Z : Flow) : Z → ℝ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 (1 / 2))

theorem isOpenProfile_band₃ : IsOpenProfile (halfBandIndicator Z) :=
  Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)

theorem mass_halfBandIndicator : mass (halfBandIndicator Z) = 1 / 2 := by
  simp [mass, halfBandIndicator, constIndicatorProfile, integral_indicator (Z.measurable_pos measurableSet_Ioo), Measure.real, Z.volume_preimage_pos]

@[simp] theorem mass_band_lt_four : mass (halfBandIndicator Z) < 4 := by norm_num [mass_halfBandIndicator]

theorem band_isShort : IsShort (halfBandIndicator Z) := ⟨0, fun _ h => by
  simpa using Ioo_subset_Icc_self (mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo 0 (1 / 2)) (f := fun _ => (1 : ℝ)) h.ne')⟩

theorem pos_and_eq_one_of_halfBandIndicator_pos {z} (h : 0 < halfBandIndicator Z z) : 0 < Z.pos z ∧ halfBandIndicator Z z = 1 := by
  have m := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo 0 (1 / 2)) (f := fun _ => (1 : ℝ)) h.ne'
  exact ⟨m.1, indicator_of_mem m fun _ => (1 : ℝ)⟩

theorem energy_band (C : FullCurve D Z) : C.energy (halfBandIndicator Z) ≠ ⊤ := C.energy_band _ _ one_pos

theorem ht_K_band_pos (C : FullCurve D Z) : 0 < ht (C.K 4 (halfBandIndicator Z)) := by
  have h := C.ht_K (w := 4) isOpenProfile_band₃ (by simp) (energy_band C)
  have l : mass (halfBandIndicator Z) ≤ comass (halfBandIndicator Z) := mass_mono isOpenProfile_band₃.profile (isOpenProfile_band₃.mul Z.continuous_exp Z.exp_pos).profile fun z => by
    obtain e | p := (isOpenProfile_band₃.nonneg z).eq_or_lt
    exacts [by simp [← e], le_mul_of_one_le_left p.le (Real.one_le_exp (pos_and_eq_one_of_halfBandIndicator_pos p).1.le)]
  simp only [mass_halfBandIndicator, Nat.cast_ofNat] at h l
  linarith [(C.energy (halfBandIndicator Z)).toReal_nonneg]

variable [HasCopies L] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem Inside.le_fieldOf (i : Inside N.act q C) : Θ.field ≤ fieldOf (N.act · (C.K 4 (halfBandIndicator Z'))) :=
  GaloisCurveConstruction.le_fieldOf N (i.mem ..) ⟨ht (C.K 4 (halfBandIndicator Z')), fun z => by
    simp [i.act z (w := 4) isOpenProfile_band₃ (by simp), C.ht_K_shift (w := 4) isOpenProfile_band₃ (by simp) (energy_band C), mul_comm]⟩ fun n => (ht_K_band_pos C).ne' n.2

theorem isCode_of_curves (h : ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → ∃ C : FullCurve D Z', Inside N.act q C ∧ C.frob = q ∘ θ) {X : L.Sub Unit} (x : N.field X) :
    IsCode D θ (N.act · X) := by
  suffices agreeing D N.act θ X by
    refine ⟨N.act.uniformContinuous x, fun ε e => ?_, by simpa only [most_iff, Agrees] using this.2⟩
    obtain ⟨A, a, d, C, k⟩ := LowTwists.heights N x e
    exact ⟨C, fun z => ⟨_, (k z).1, by rw [dist_comm, PartialRankEmbedding.dist_eq _ x a]; exact d.le, (k z).2⟩⟩
  refine N.facts.intermediate ?_ (fun _ _ _ h => h.1) x fun g fix => ?_
  · obtain ⟨C, i, e⟩ := h _ (.ofHom Z.toLine) Flow.line.lie
    refine i.le_fieldOf.trans (fieldOf_le.2 ⟨fun _ _ X n => ⟨N.act.constants_le n, fun ε e =>
      ⟨1, one_pos, fun z => .of_forall fun x => (locDist_le ..).trans (by simp [N.act.const _ n, e.le])⟩⟩, fun u => ⟨N.act.mem u (i.mem ..), fun ε p => ?_⟩⟩)
    obtain ⟨t, t0, k⟩ := (i.agrees e (w := 4) isOpenProfile_band₃ (fun _ h => (pos_and_eq_one_of_halfBandIndicator_pos h).imp_left (by grind)) (by simp)).2 ε p
    exact ⟨t * Z.exp u, mul_pos t0 (Z.exp_pos u), fun z => by simpa [i.mem, mul_assoc] using k (u * z)⟩
  suffices g = 1 from this ▸ N.act.one_apply x
  by_contra n
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom (compl_singleton_mem_nhds (x := g.1) (y := 1) fun e => n (Subtype.ext e.symm))
  obtain ⟨C, i, e⟩ := h Z' (.ofHom f) lie
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  refine ker g (Separates.eq_one_of_le s C.rk_K (by simpa [Z.mem_ker.1 g.2] using log_prime_pos p) one_pos fun α o k w m => ?_) rfl
  rw [one_mul] at m
  rw [one_smul, ← fix _ _ (i.agrees e o k m)]; exact (congrArg (Places.val v ·) (i.act g o m)).ge

end GaussianFoundations.Motives.GaloisCurveConstruction
