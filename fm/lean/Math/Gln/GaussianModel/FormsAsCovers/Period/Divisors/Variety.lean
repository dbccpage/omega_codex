import Gln.GaussianModel.FormsAsCovers.Period.Divisors.PlacesOverShtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ShtukaStages
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Defs
import Mathlib.Algebra.Category.Grp.Injective

namespace FormsAsCovers.Period.Over

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FarHeightComposite FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent (Op Products OpHom UltraPower)
open QuaternionForms (Within)
open scoped Grand.Volume

structure Total {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (𝓗 : Setting L (base n)) (𝓒 : Powers.Factor)
    (f : (ℕ →₀ ℝ) →+ 𝓒.E) where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [products : Products Ω]
  k : SubField Ω
  [exact : Exact k]
  [algebra : Algebra ℚ (Op k.lin)]
  left : SitedFieldEmbedding (Sht (matrices L) n) Ω
  right : SitedFieldEmbedding (Sht (matrices L) (base n)) Ω
  third : SitedFieldEmbedding 𝓒.F Ω
  legs {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z →
    left (Sht.leg₁ L n Z) = right (Sht.leg₁ L (base n) Z) ∧ left (Sht.leg₂ L n Z) = right (Sht.leg₂ L (base n) Z)
  counter : Counter (Op k.lin) (Op Ω) (hyperfilter ℕ)
  monos : Monos (Wide n) counter
  mono_left {ψ a} : 𝓖.isUnits.Agrees ψ a → monos.Mono ((-ψ, 0), 0) (ops left a)
  mono_right {ψ a} : 𝓗.isUnits.Agrees ψ a → monos.Mono ((0, -ψ), 0) (ops right a)
  mono_third {χ a} : 𝓒.isUnits.Agrees (f χ) a → monos.Mono (0, -χ) (ops third a)
  numbers : Numbers (Wide n) (2 * frank n)
  counts : Counts monos numbers
  Q : Val (Wide n) → ℝ
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  big : 0 < numbers.num (Chow.of Q ^ (2 * frank n))
  holds_left : Holds monos Q (heights 𝓖.sights) (.ofFEmb left)
  holds_right : Holds monos Q (heights 𝓗.sights) (.ofFEmb right)
  holds_third : Holds monos Q 𝓒.H (.ofFEmb third)
  restrict : ∃ c > (0 : ℝ), (numbers.comap (-(AddMonoidHom.inl (Joint n) (ℕ →₀ ℝ)).comp (.inl ..))).num = c • 𝓖.numbers.num
  null {D} : IsToric D → 0 ≤ D → IsNull 𝓒.numbers (fun G => D (G.comp (-f))) → IsNull numbers fun G => D (G.comp (.inr ..))
  variety (s : Finset (Wide n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (g : E →+ Wide n) (X : Variety (Op k.lin) E (2 * frank n)),
    ↑s ⊆ Set.range g ∧ X.numbers = numbers.comap g

attribute [instance] Total.tensor Total.complete Total.products Total.exact Total.algebra

theorem exists_val {E X : Type} [AddCommGroup E] {l : Filter X} [CountableInterFilter l] {v : E → X → ℝ} (add : ∀ a b, ∀ᶠ x in l, v (a + b) x = v a x + v b x)
    {s : Set E} (count : s.Countable) : ∀ᶠ x in l, ∃ G : Val E, ∀ a ∈ s, G a = v a x := by
  have := count.to_subtype
  let A := Submodule.span ℤ (Set.range ((↑) : s → E))
  filter_upwards [eventually_countable_forall.2 fun a : A => eventually_countable_forall.2 fun b : A => add a b] with x add
  exact ((Module.Baer.of_divisible ℝ).extension_property_addMonoidHom A.subtype.toAddMonoidHom Subtype.val_injective (.mk' (v · x) add)).imp
    fun G e a m => DFunLike.congr_fun e ⟨a, Submodule.subset_span ⟨⟨a, m⟩, rfl⟩⟩

theorem isToric_abs {E : Type} [AddCommGroup E] (φ : E) : IsToric fun G : Val E => |G φ| := (isPolytope_lin φ).toric.sup (isPolytope_lin φ).toric.neg

theorem below_of_nsmul {E : Type} [AddCommGroup E] {m d} {Y : Numbers E m} {Q φ ε} {j : ℕ} (pos : 0 < j) (h : Place.Below Y d Q (fun G => |G (j • φ)|) (j * ε)) :
    Place.Below Y d Q (fun G => |G φ|) ε := ⟨isToric_abs φ, fun p => by
  have o (φ) : (fun G : Val E => |G φ|)⁺ = fun G => |G φ| := posPart_eq_self.2 fun _ => abs_nonneg _
  have l := h.le p
  rw [o, show (fun G : Val E => |G (j • φ)|) = j • fun G : Val E => |G φ| by ext; simp, Chow.of_nsmul (isToric_abs φ), smul_mul_assoc, map_nsmul, nsmul_eq_mul,
    mul_assoc] at l
  rw [o]; exact le_of_mul_le_mul_left l (Nat.cast_pos.2 pos)⟩

namespace Total

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {𝓒 : Powers.Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E}
  (J : Total 𝓖 𝓗 𝓒 f)

theorem nonempty_room : Nonempty (Room J.monos (2 * frank n - 1) J.numbers J.Q) :=
  J.counts.nonempty_room Joined.two_mul_frank J.polytope J.nonneg (div_pos J.big (by positivity))

theorem exists_below {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {H : Count.Sizes k} {σ : SitedFieldEmbedding Ω J.Ω} {φ} {E : Type} [AddCommGroup E]
    [Module ℚ E] {u : E → ℕ → InvertibleMatrixClass Ω} (hold : Holds J.monos J.Q H (.ofFEmb σ)) (U : IsUnits φ H (hyperfilter ℕ) u) : ∃ M ≥ 0, ∀ ⦃ψ χ s⦄,
      (∀ {a}, U.Agrees ψ a → J.monos.Mono (-χ) (ops σ a)) → 0 ≤ s → (∀ h ∈ H, h.matrixSizes.Within (hyperfilter ℕ) (u ψ) s) →
        Place.Below J.numbers (2 * frank n - 1) J.Q (fun G => |G χ|) (M * s) := by
  obtain ⟨R⟩ := J.nonempty_room
  obtain ⟨e, M, M0, h⟩ := hold.exists_orders R U
  refine ⟨2 * M, by positivity, fun ψ χ s m pos w => ?_⟩
  replace e := e (U.agrees_rep ψ); replace m := m (U.agrees_rep ψ)
  simpa only [map_neg, abs_neg, mul_assoc] using R.below (N := M * s) (R.sec (isPolytope_lin (-χ)) e (.of_mono m (by simp [-map_neg])))
    ((QuaternionForms.SubAux.isUnit_map R.j.hom).1 (e ▸ .of_mul_eq_one _ (map_mul_eq_one _ (J.monos.inv m).choose_spec.2.1))) (by positivity)
    fun ρ p μ _ m => (h ρ p μ m).1 _ s (by simpa using w)

theorem exists_gauge : ∃ k C, ∀ φ : Joint n, Place.Below J.numbers (2 * frank n - 1) J.Q (fun G => |G (φ, 0)|) (C * φ.gauge k) := by
  obtain ⟨M, _, h⟩ := J.exists_below J.holds_left 𝓖.isUnits
  obtain ⟨M', _, h'⟩ := J.exists_below J.holds_right 𝓗.isUnits
  obtain ⟨⟨C, _, s⟩, C', _, s'⟩ := And.intro (exists_size 𝓖) (exists_size 𝓗)
  obtain ⟨k, a, b⟩ := ((eventually_chebNorm_le n).and (eventually_chebNorm_le (base n))).exists
  refine ⟨k, (M * C + M' * C') * k, fun φ => ?_⟩
  have x := φ.1.val.chebNorm_nonneg; have y := φ.2.val.chebNorm_nonneg
  refine (((h (χ := ((φ.1, 0), 0)) (fun a => by simpa using J.mono_left a) (by positivity) (s φ.1)).add
    (h' (χ := ((0, φ.2), 0)) (fun a => by simpa using J.mono_right a) (by positivity) (s' φ.2))).of_le (isToric_abs _) fun G => ?_).mono J.polytope ?_
  · exact le_trans (by simp [← map_add]) (abs_add_le ..)
  grw [mul_assoc, Joint.gauge, mul_add (k : ℝ), ← a, ← b]
  linarith [show 0 ≤ M * C * φ.2.val.chebNorm + M' * C' * φ.1.val.chebNorm by positivity]

variable (𝓒 f) in
def _root_.FormsAsCovers.Period.Over.IsSteady : Prop :=
  ∀ i, ∃ s ≥ 0, ∀ t, |t| ≤ 1 → ∀ h ∈ 𝓒.H, h.matrixSizes.Within (hyperfilter ℕ) (𝓒.u (f (.single i t))) s

theorem sized (steady : IsSteady 𝓒 f) : Sized (2 * frank n - 1) J.numbers J.Q := ⟨Joined.two_mul_frank, J.polytope, J.big, J.exists_gauge, fun i ε e => by
  obtain ⟨⟨M, _, h⟩, s, pos, w⟩ := And.intro (J.exists_below J.holds_third 𝓒.isUnits) (steady i)
  obtain ⟨j, l⟩ := exists_lt_nsmul e (M * s)
  rw [nsmul_eq_mul] at l
  filter_upwards [(Continuous.tendsto' (f := fun t : ℝ => |j • t|) (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos] with t small
  exact below_of_nsmul (j := j) (Nat.cast_pos.1 (pos_of_mul_pos_left (l.trans_le' (by positivity)) e.le))
    ((h (fun a => by simpa only [Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, Finsupp.smul_single] using J.mono_third a) pos (w _ small)).mono J.polytope l.le)⟩

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

theorem ae_pair (R : Room J.monos (2 * frank n - 1) J.numbers J.Q) {μ} [IsProbabilityMeasure μ] (mod : R.Moderate 1 μ) {s : Set (Joint n)} (count : s.Countable) :
    ∀ᵐ p ∂μ, ∃ c : Pair n, ∀ φ ∈ s, Within (c.chain.val φ.1) (c.chain.val φ.1) (special p (R.lim (ops J.left fun i => (𝓖.u φ.1 i).rep))) ∧
      Within (c.det.val φ.2) (c.det.val φ.2) (special p (R.lim (ops J.right fun i => (𝓗.u φ.2 i).rep))) := by
  obtain ⟨-, _, -, h⟩ := J.holds_left.exists_orders R 𝓖.isUnits
  obtain ⟨-, _, -, h'⟩ := J.holds_right.exists_orders R 𝓗.isUnits
  obtain ⟨-, S, f, t, w⟩ := h 1 one_pos μ mod
  obtain ⟨-, S', f', t', w'⟩ := h' 1 one_pos μ mod
  have same {ψ χ} : (∃ a b, 𝓖.isUnits.Agrees ψ a ∧ 𝓗.isUnits.Agrees χ b ∧ ∀ i, J.left (a i).1.graph = J.right (b i).1.graph) →
      ∀ᵐ p ∂μ, S'.order (𝓗.u χ) (f' p) = S.order (𝓖.u ψ) (f p) := fun ⟨a, b, x, y, e⟩ => by
    replace e : ops J.left a = ops J.right b := by simpa only [funext_iff, ← Op.graph_inj, Laurent.graph_ofFEmb, graph_ofMap] using e
    filter_upwards [w x, w' y] with p x y
    rw [← x.mean_pure, ← y.mean_pure]; exact congrArg (fun g => QuaternionForms.mean (special p (R.lim g))) e.symm
  have share := shares_anomaly 𝓖 𝓗 (σ := J.left) (τ := J.right) fun _ z => J.legs z
  have : Countable (Fld n) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Fld n)ˣ := Units.val_injective.countable
  have c := count.union ((Set.countable_range fun a : (Fld n)ˣ => (anomalyExponent a, anomalyExponent (n := base n) a)).union
    (Set.countable_range fun a : (Fld n)ˣ => ((anomalyExponent a).exponentFieldMirror, (anomalyExponent (n := base n) a).exponentFieldMirror)))
  filter_upwards [t.eventually (Value.hasChains 𝓖 S _ (c.image Prod.fst)), t'.eventually (Value.hasChains 𝓗 S' _ (c.image Prod.snd)),
    ae_all_iff.2 fun a => (same (share a).1).and (same (share a).2),
    (ae_ball_iff count).2 fun φ _ => (w (𝓖.isUnits.agrees_rep φ.1)).and (w' (𝓗.isUnits.agrees_rep φ.2))] with p ⟨c, fixed, v⟩ ⟨c', fixed', v'⟩ legs w
  simp only [Set.forall_mem_image] at v v'
  refine ⟨⟨c, c', fixed, fixed', fun a => ?_, fun a => ?_⟩, fun φ m => by rw [v (.inl m), v' (.inl m)]; exact w φ m⟩
  · exact (val_anomalyExponent c' a).symm.trans (((v' (.inr (.inl ⟨a, rfl⟩))).trans (legs a).1).trans ((v (.inr (.inl ⟨a, rfl⟩))).symm.trans (val_anomalyExponent c a)))
  · exact (val_fmirror_anomalyExponent c' a).symm.trans
      (((v' (.inr (.inr ⟨a, rfl⟩))).trans (legs a).2).trans ((v (.inr (.inr ⟨a, rfl⟩))).symm.trans (val_fmirror_anomalyExponent c a)))

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem ae_third (R : Room J.monos (2 * frank n - 1) J.numbers J.Q) {μ} [IsProbabilityMeasure μ] (mod : R.Moderate 1 μ) {s : Set 𝓒.E} (count : s.Countable) :
    ∀ᵐ p ∂μ, ∃ G : Val 𝓒.E, ∀ ψ ∈ s, Within (G ψ) (G ψ) (special p (R.lim (ops J.third fun i => (𝓒.u ψ i).rep))) := by
  obtain ⟨e, _, -, h⟩ := J.holds_third.exists_orders R 𝓒.isUnits
  obtain ⟨-, S, f, -, w⟩ := h 1 one_pos μ mod
  have r := 𝓒.isUnits.agrees_rep
  have add {ψ χ a b} (x : 𝓒.isUnits.Agrees ψ a) (y : 𝓒.isUnits.Agrees χ b) :
      ∀ᵐ p ∂μ, S.order (𝓒.u (ψ + χ)) (f p) = S.order (𝓒.u ψ) (f p) + S.order (𝓒.u χ) (f p) := by
    have eq : R.lim (ops J.third (a * b)) = R.lim (ops J.third a) * R.lim (ops J.third b) := R.j.hom.injective <| by
      rw [map_mul, ← e x, ← e y, ← e (x.mul y), ← map_mul]
      exact congrArg _ (funext fun i => map_mul (OpHom.ofFEmb J.third) (ofMap (a i).1) (ofMap (b i).1))
    filter_upwards [w x, w y, w (x.mul y), mod.ae_finite (R.lim (ops J.third a)), mod.ae_finite (R.lim (ops J.third b))] with p x y z i j
    exact z.mean_pure.symm.trans ((congrArg QuaternionForms.mean ((congrArg _ eq).trans ((special p).map_mul i j))).trans (x.mul y).mean_pure)
  filter_upwards [exists_val (v := fun ψ p => S.order (𝓒.u ψ) (f p)) (fun ψ χ => add (r ψ) (r χ)) count, (ae_ball_iff count).2 fun ψ _ => w (r ψ)]
    with p ⟨G, e⟩ w using ⟨G, fun ψ m => e ψ m ▸ w ψ m⟩

theorem livesOn : LivesOn J.numbers {G | G.comp (.inl ..) ∈ Pair.val '' .univ} := by
  obtain ⟨R⟩ := J.nonempty_room
  have x (φ : Wide n) := 𝓖.isUnits.agrees_rep (-φ.1.1)
  have y (φ : Wide n) := 𝓗.isUnits.agrees_rep (-φ.1.2)
  have z (φ : Wide n) := 𝓒.isUnits.agrees_rep (f (-φ.2))
  have mul {a b x y} (e : UltraPower.mk (hyperfilter ℕ) a = R.j.hom x) (e' : UltraPower.mk _ b = R.j.hom y) : UltraPower.mk _ (a * b) = R.j.hom (x * y) := by
    rw [map_mul, map_mul, e, e']
  have eq (φ) := mul (mul ((J.holds_left.exists_orders R _).1 (x φ)) ((J.holds_right.exists_orders R _).1 (y φ))) ((J.holds_third.exists_orders R _).1 (z φ))
  have mono (φ) := J.monos.mul (J.monos.mul (J.mono_left (x φ)) (J.mono_right (y φ))) (J.mono_third (z φ))
  refine livesOn_of_ambient Joined.two_mul_frank R.polytope R.nonneg R.big R.dense (fun φ => ?_)
    (fun φ => R.sec (isPolytope_lin φ) (eq φ) (.of_mono (mono φ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := J.monos.inv (mono φ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (eq φ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  filter_upwards [J.ae_pair R mod (count.image (-·.1)), J.ae_third R mod (count.image fun φ => f (-φ.2)), (ae_ball_iff count).2 fun φ _ =>
    (mod.ae_finite (R.lim (ops J.left fun i => (𝓖.u (-φ.1.1) i).rep))).and <| (mod.ae_finite (R.lim (ops J.right fun i => (𝓗.u (-φ.1.2) i).rep))).and <|
      mod.ae_finite (R.lim (ops J.third fun i => (𝓒.u (f (-φ.2)) i).rep))] with p ⟨c, v⟩ ⟨G, w⟩ fin
  refine ⟨c.val.coprod (G.comp f), ⟨c, trivial, by simp⟩, fun φ m => ?_⟩
  obtain ⟨i, j, k⟩ := fin φ m
  rw [(special p).map_mul (mul_mem i j) k, (special p).map_mul i j, ← map_neg]
  exact ((v _ ⟨φ, m, rfl⟩).1.mul (v _ ⟨φ, m, rfl⟩).2).mul (w _ ⟨φ, m, rfl⟩)

theorem exists_places (steady : IsSteady 𝓒 f) : ∃ (P : Type) (_ : Meets (2 * frank n - 1) P) (x : P → _),
    Realises x J.numbers {q | ∀ D, IsToric D → 0 ≤ D → IsNull 𝓒.numbers (fun G => D (G.comp (-f))) → D (extra q.2) = 0} ∧ Tests.Stage.Exist (Op J.k.lin) P := by
  have s := J.sized steady
  refine (s.exists_places ((livesOn_support (s.livesOn J.livesOn)).mono (Set.image_mono ?_))).imp fun P ⟨_, x, r⟩ =>
    ⟨_, x, r, Tests.Stage.exist r.computes s.dim r.mem_units J.variety⟩
  exact fun q m D a p z => m.2 D a (J.null a p z)

end Total

end FormsAsCovers.Period.Over
