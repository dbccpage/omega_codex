import Gln.GaussianModel.RankTwo.Points.RandomPoints.Rounding
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Main

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter MeasureTheory
open scoped MatrixGroups Topology

variable {N : Ideal FldInt} {ε : ℝ} {μ : RayPrime → Measure G} {J : RayPrime → ℕ} {α : Type} [Finite α]

def rep (N : Ideal FldInt) (g : G) : G := basis g * ofInt (coord g : _ ⧸ gamma N).out

@[fun_prop] theorem measurable_rep : Measurable (rep N) :=
  measurable_lattice_coord (f := fun Λ γ => basis Λ * ofInt (γ : _ ⧸ gamma N).out) (by fun_prop)

theorem rep_mul (g) : ∀ γ ∈ Γm N, rep N (g * γ) = rep N g := by
  rintro _ ⟨γ, m, rfl⟩; simp only [rep, mk_mul_ofInt, coord_mul, QuotientGroup.mk_mul_of_mem _ m]

theorem exists_rep (N g γ) : ∃ δ ∈ gamma N, rep N g * ofInt γ = g * ofInt γ * ofInt δ := by
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (gamma N) (coord g)
  exact ⟨_, (gamma_normal N).conj_mem' _ δ.2 γ, by simp [rep, e, ← mul_assoc]⟩

theorem randomLaw_mul (r : RandomLaw μ) (γ) : RandomLaw fun p => (μ p).map (· * ofInt γ) := fun J ε e => (r J ε e).mono fun _ r => r.mul_ofInt γ

variable [∀ p, IsProbabilityMeasure (μ p)] {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Coordinate W)

theorem randomBasis_mul (r : RandomLaw μ) (γ) : RandomBasis fun p => (Weight.ofMeasure (μ p)).map (· * ofInt γ * toLine p) := by
  refine ⟨inferInstance, fun p => .map _ (by fun_prop), fun J j ε e => ((randomLaw_mul r γ).basis.near J j ε e).mono fun p h f c => ?_⟩
  have i {u : G → G} (m : Measurable u) (ν : Measure G) [IsFiniteMeasure ν] : Integrable (f <| u ·) ν :=
    Bdd.integrable ⟨1, fun _ => c.abs_le _⟩ (c.measurable.comp m).aestronglyMeasurable
  convert h f c using 3
  rw [Weight.map_apply, Weight.map_apply, Weight.ofMeasure_apply (i (by fun_prop) _), Weight.ofMeasure_apply (i (by fun_prop) _),
    integral_map (by fun_prop) (i (by fun_prop) _).1]

theorem typical_rep (r : RandomLaw μ) (t : Tendsto J cofinite atTop) (γ) : ∀ᶠ F in typicalFar W, ∀ᶠ g in (Weight.loeb F.𝒰 fun i => μ (F.p i)).ae,
    (F.value Y.toRules fun i => (g i * ofInt γ, 0)) = F.value Y.toRules fun i => (rep ((F.p i).asIdeal ^ J (F.p i)) (g i) * ofInt γ, 0) := by
  have key (u : RayPrime → G → G) (m : ∀ p, Measurable (u p)) (h : ∀ p g, ∃ δ ∈ gamma (p.asIdeal ^ J p), u p g * ofInt γ = g * ofInt γ * ofInt δ) :=
    (randomBasis_mul r γ).value_eq (nonempty_smallNumbers W).some (scattered Y) (fun p B => (u p (B * (toLine p)⁻¹ * (ofInt γ)⁻¹) * ofInt γ, 0))
      (fun p => ((m p).comp ((measurable_mul_const _).mul_const _)).mul_const _) (fun _ _ => rfl) fun m Θ δ d => by
    obtain ⟨j, c⟩ := (eventually_congruent W Θ (m.scale 0) (half_pos d) (m.leg 1)).exists
    filter_upwards [t.eventually_gt_atTop j, eventually_prime_ge j, eventually_toLine W m Θ (half_pos d), eventually_far_le m] with p pos big line l
    refine (Weight.prob_mono _ (t := ∅) (show {B | ¬_} ⊆ _ from fun B n => absurd ?_ n)).trans (by simpa using d.le)
    obtain ⟨v, k, e⟩ := h p (B * (toLine p)⁻¹ * (ofInt γ)⁻¹)
    obtain ⟨v', e', -, a⟩ := exists_conj (gamma_mem pos.pos k).2
    refine (Planes.Congruent.trans ?_ (line _)).mono (add_halves δ).le
    rw [e, mul_assoc _ (ofInt v), e']
    simpa [Member.problem, mul_assoc] using c p (m.leg 0 * p.leg) (by rwa [Leg.coe_mul, p.coe_leg]) (by rw [Leg.coe_mul, p.coe_leg]; rfl) v'
      (a j big (mem_keeps.2 (Ideal.pow_le_pow_right pos.le k.2.2.1))) (m.g * B)
  filter_upwards [key (fun _ g => g) (fun _ => measurable_id) fun _ _ => ⟨1, one_mem _, by simp⟩,
    key (fun p => rep (p.asIdeal ^ J p)) (fun _ => measurable_rep) fun _ _ => exists_rep ..] with F a b
  have l := (Weight.isLimit_ultralimit F.𝒰 fun i => .ofMeasure (μ (F.p i))).map fun i => (· * ofInt γ * toLine (F.p i))
  filter_upwards [eventually_map.1 (Weight.ae_map .. ▸ (a _ l).and (b _ l))] with g h
  simpa only [mul_inv_cancel_right] using h.1.symm.trans h.2

structure IsTest (F : Far W) (γ : α → IntMat) (E : F.I → G → ℝ) : Prop where
  measurable (i) : Measurable (E i)
  le (i g) : |E i g| ≤ 1
  tendsto : ∃ Φ : _ → ℝ, ∀ g : F.I → G, Tendsto (fun i => E i (g i)) F.𝒰 (𝓝 (Φ fun a => F.value Y.toRules fun i => (g i * ofInt (γ a), 0)))

theorem typical_haar (r : RandomLaw μ) (t : Tendsto J cofinite atTop) (k : ∀ᶠ p in cofinite, Lattices.Random (Γm (p.asIdeal ^ J p)) (1 / (J p + 1)) (μ p))
    (γ : α → _) : ∀ᶠ F in typicalFar W, ∀ E, IsTest Y F γ E →
      Tendsto (fun i => ∫ g, E i g ∂μ (F.p i) - ∫ x : G ⧸ Γm ((F.p i).asIdeal ^ J (F.p i)), E i (rep ((F.p i).asIdeal ^ J (F.p i)) x.out)) F.𝒰 (𝓝 0) := by
  filter_upwards [eventually_all.2 fun a => typical_rep Y r t (γ a)] with F h E ⟨m, b, Φ, l⟩
  have c : Bdd fun g : F.I → G => Φ fun a => F.value Y.toRules fun i => (g i * ofInt (γ a), 0) := ⟨1, fun g => le_of_tendsto' (l g).abs fun _ => b ..⟩
  have c' := c.comp fun (g : F.I → G) i => rep ((F.p i).asIdeal ^ J (F.p i)) (g i)
  have x := Weight.tendsto_loeb (μ := fun i => μ (F.p i)) (.of_forall fun i => (m i).aestronglyMeasurable) l c
  have y := Weight.tendsto_loeb (μ := fun i => μ (F.p i)) (f := fun i g => E i (rep ((F.p i).asIdeal ^ J (F.p i)) g)) 
    (.of_forall fun i => ((m i).comp measurable_rep).aestronglyMeasurable) (fun _ => l _) c'
  rw [Weight.congr_ae _ ((eventually_all.2 h).mono fun g e => congrArg Φ (funext e)) c c'] at x
  refine (sub_self (_ : ℝ) ▸ x.sub y).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((F.tendsto_cofinite.eventually k).mono fun i k => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (t.comp F.tendsto_cofinite)))
  have e (g γ k) := congrArg (E i) (rep_mul (N := (F.p i).asIdeal ^ J (F.p i)) g γ k)
  rw [dist_sub_left]
  have := k.near (measurable_out (f := fun g => E i (rep _ g)) e ((m i).comp measurable_rep)) fun _ => b ..
  simp only [out_eq (f := fun g => E i (rep _ g)) e] at this; exact this

theorem typical_invariant (r : RandomLaw μ) (γ : α → _) (δ) : ∀ᶠ F in typicalFar W, ∀ E, IsTest Y F γ E →
    Tendsto (fun i => ∫ g, E i (g * ofInt δ) ∂μ (F.p i) - ∫ g, E i g ∂μ (F.p i)) F.𝒰 (𝓝 0) := by
  obtain ⟨J, t, k⟩ := exists_slow fun n => r n _ (Nat.one_div_pos_of_nat (n := n))
  replace k := k.mono fun p k => k _ le_rfl
  filter_upwards [typical_haar Y r t k γ, typical_haar Y (randomLaw_mul r δ) t (k.mono fun _ k => k.mul_ofInt δ) γ] with F x y E e
  simpa [integral_map (measurable_mul_const _).aemeasurable (e.measurable _).aestronglyMeasurable] using (y E e).sub (x E e)

end RankTwoForms.Integers.Dense.Columns
