import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.EqualAnomalies
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ModeratePlaces
import Gln.GaussianModel.AllRanks.Values.Main

noncomputable section
namespace FormsAsCovers.Graph
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FarHeightComposite JointVariety
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open QuaternionForms (Within)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem JointVariety.exists_size (𝓖 : Setting L n) :
    ∃ C ≥ 0, ∀ ψ : Exponent n, ∀ h ∈ heights 𝓖.sights, h.matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) (C * ψ.val.chebNorm) := by
  have size : ∀ h ∈ heights 𝓖.sights, ∀ᶠ C : ℝ in atTop, ∀ ψ : Exponent n, h.matrixSizes.Within (hyperfilter ℕ) (𝓖.u ψ) (C * ψ.val.chebNorm) :=
    forall_heights.2 fun s m => by
      obtain ⟨C, -, w⟩ := s.ρ.bound
      exact (eventually_ge_atTop C).mono fun j l ψ ε e => Nat.hyperfilter_le_atTop <|
        (𝓖.tracks ψ).within m (fun _ => (w _).mono (mul_le_mul_of_nonneg_right l (Test.chebNorm_nonneg _)) le_rfl) ε e
  exact ((eventually_ge_atTop 0).and ((eventually_all_finset _).2 size)).exists.imp fun _ h => ⟨h.1, fun ψ _ m => h.2 _ m ψ⟩

variable (n) in
theorem JointVariety.eventually_chebNorm_le : ∀ᶠ j : ℕ in atTop, ∀ ψ : Exponent n, ψ.val.chebNorm ≤ j * ψ.gauge j := by
  obtain ⟨j, D, q, k⟩ := Test.cheb_le_gauge n
  refine (eventually_le_gauge D (n + 1 + j)).mono fun _ l ψ => le_trans (?_ : _ ≤ D * ψ.val.gauge _) (l ψ)
  grw [Test.chebNorm, k, ← ψ.val.le_gauge (le_refl (n + 1 + j)) le_add_self, Test.gauge]; exact le_of_eq (by ring)

namespace Joined
variable (J : Joined L n)

def Same (φ : Joint n) : Prop := ∃ a b, J.𝓖.isUnits.Agrees φ.1 a ∧ J.𝓗.isUnits.Agrees φ.2 b ∧ ops J.left a = ops J.right b

theorem same_anomaly [Subsingleton (NumberField.InfinitePlace (Fld n))] (a : (Fld n)ˣ) :
    J.Same (anomalyExponent a, anomalyExponent (n := base n) a) ∧ J.Same ((anomalyExponent a).exponentFieldMirror, (anomalyExponent (n := base n) a).exponentFieldMirror) :=
  by simpa only [Same, funext_iff, ← Op.graph_inj, Laurent.graph_ofFEmb, graph_ofMap] using
    shares_anomaly J.𝓖 J.𝓗 (fun _ z => ⟨J.leg₁ z, J.leg₂ z⟩) a

theorem two_mul_frank : 2 * frank n = 2 * frank n - 1 + 1 := by have := fieldRank_pos n; omega

theorem nonempty_room : Nonempty (Room J.monos (2 * frank n - 1) J.numbers J.Q) :=
  J.counts.nonempty_room two_mul_frank J.polytope J.nonneg (div_pos J.big (by positivity))

theorem livesOn_of [Subsingleton (NumberField.InfinitePlace (Fld n))] {Q : Chain n → Prop}
    (values : ∀ (S : ModeratePlaces (listed (heights J.𝓖.sights)) (hyperfilter ℕ)) (s : Set (Exponent n)), s.Countable →
      ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ Q c ∧ ∀ ψ ∈ s, c.val ψ = S.order (J.𝓖.u ψ) x) : LivesOn J.numbers (Pair.val '' {p | Q p.chain}) := by
  obtain ⟨R⟩ := J.nonempty_room
  obtain ⟨e, _, -, h⟩ := J.holds_left.exists_orders R J.𝓖.isUnits
  obtain ⟨e', _, -, h'⟩ := J.holds_right.exists_orders R J.𝓗.isUnits
  have x (φ : Joint n) := J.𝓖.isUnits.agrees_rep (-φ.1)
  have y (φ : Joint n) := J.𝓗.isUnits.agrees_rep (-φ.2)
  have eq (φ) := ((map_mul ..).trans (congrArg₂ (· * ·) (e (x φ)) (e' (y φ)))).trans (map_mul ..).symm
  have mono (φ) := J.monos.mul (J.mono_left (x φ)) (J.mono_right (y φ))
  refine livesOn_of_ambient two_mul_frank R.polytope R.nonneg R.big R.dense (fun φ => ?_)
    (fun φ => R.sec (isPolytope_lin φ) (eq φ) (.of_mono (mono φ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := J.monos.inv (mono φ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (eq φ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  obtain ⟨-, S, f, t, w⟩ := h 1 one_pos μ mod
  obtain ⟨-, S', f', t', w'⟩ := h' 1 one_pos μ mod
  have same {φ} : J.Same φ → ∀ᵐ p ∂μ, S'.order (J.𝓗.u φ.2) (f' p) = S.order (J.𝓖.u φ.1) (f p) := fun ⟨a, b, x, y, e⟩ => by
    filter_upwards [w x, w' y] with p x y
    rw [← x.mean_pure, ← y.mean_pure]; exact congrArg (fun g => QuaternionForms.mean (special p (R.lim g))) e.symm
  have : Countable (Fld n) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Fld n)ˣ := Units.val_injective.countable
  replace c := (count.image (-·)).union ((Set.countable_range fun a : (Fld n)ˣ => (anomalyExponent a, anomalyExponent (n := base n) a)).union
    (Set.countable_range fun a : (Fld n)ˣ => ((anomalyExponent a).exponentFieldMirror, (anomalyExponent (n := base n) a).exponentFieldMirror)))
  filter_upwards [t.eventually (values S _ (c.image Prod.fst)), t'.eventually (Value.hasChains J.𝓗 S' _ (c.image Prod.snd)),
    ae_all_iff.2 fun a => (same (J.same_anomaly a).1).and (same (J.same_anomaly a).2),
    (ae_ball_iff count).2 fun φ _ => ((w (x φ)).and (w' (y φ))).and
      ((mod.ae_finite (R.lim (ops J.left fun i => (J.𝓖.u (-φ.1) i).rep))).and (mod.ae_finite (R.lim (ops J.right fun i => (J.𝓗.u (-φ.2) i).rep))))]
    with p ⟨c, fixed, q, v⟩ ⟨c', fixed', v'⟩ legs w
  simp only [Set.forall_mem_image] at v v'
  refine ⟨_, ⟨⟨c, c', fixed, fixed', fun a => ?_, fun a => ?_⟩, q, rfl⟩, fun φ m => ?_⟩
  · exact (val_anomalyExponent c' a).symm.trans (((v' (.inr (.inl ⟨a, rfl⟩))).trans (legs a).1).trans ((v (.inr (.inl ⟨a, rfl⟩))).symm.trans (val_anomalyExponent c a)))
  · exact (val_fmirror_anomalyExponent c' a).symm.trans
      (((v' (.inr (.inr ⟨a, rfl⟩))).trans (legs a).2).trans ((v (.inr (.inr ⟨a, rfl⟩))).symm.trans (val_fmirror_anomalyExponent c a)))
  obtain ⟨⟨a, b⟩, i, j⟩ := w φ m
  rw [(special p).map_mul i j, ← map_neg, Pair.val, AddMonoidHom.coprod_apply, v (.inl ⟨φ, m, rfl⟩), v' (.inl ⟨φ, m, rfl⟩)]
  exact a.mul b

theorem livesOn [Subsingleton (NumberField.InfinitePlace (Fld n))] : LivesOn J.numbers (.range Pair.val) :=
  (J.livesOn_of (Q := fun _ => True) fun S s c => by simpa only [true_and] using Value.hasChains J.𝓖 S s c).mono (Set.image_subset_range ..)

theorem exists_below : ∃ C ≥ 0, ∀ φ : Joint n,
    Place.Below J.numbers (2 * frank n - 1) J.Q (fun G => |G φ|) (C * (φ.1.val.chebNorm + φ.2.val.chebNorm)) := by
  obtain ⟨R⟩ := J.nonempty_room
  obtain ⟨e, M, M0, h⟩ := J.holds_left.exists_orders R J.𝓖.isUnits
  obtain ⟨e', M', M1, h'⟩ := J.holds_right.exists_orders R J.𝓗.isUnits
  obtain ⟨C, C0, s⟩ := exists_size J.𝓖
  obtain ⟨C', C1, s'⟩ := exists_size J.𝓗
  have below {φ g b} {N} (m : J.monos.Mono φ g) (e : UltraPower.mk _ g = R.j.hom b) := R.below (N := N) (R.sec (isPolytope_lin φ) e (.of_mono m (by simp)))
    ((QuaternionForms.SubAux.isUnit_map R.j.hom).1 (e ▸ .of_mul_eq_one _ (map_mul_eq_one _ (J.monos.inv m).choose_spec.2.1)))
  refine ⟨2 * (M * C + M' * C'), by positivity, fun φ => ?_⟩
  have x := J.𝓖.isUnits.agrees_rep φ.1
  have y := J.𝓗.isUnits.agrees_rep φ.2
  have a := φ.1.val.chebNorm_nonneg
  have b := φ.2.val.chebNorm_nonneg
  refine (((below (J.mono_left x) (e x) (by positivity) fun ρ p μ _ m => (h ρ p μ m).1 _ (C * φ.1.val.chebNorm) (by simpa using s φ.1)).add
    (below (J.mono_right y) (e' y) (by positivity) fun ρ p μ _ m => (h' ρ p μ m).1 _ (C' * φ.2.val.chebNorm) (by simpa using s' φ.2))).of_le
    ((isPolytope_lin φ).toric.sup (isPolytope_lin φ).toric.neg) fun G => ?_).mono J.polytope ?_
  · exact le_trans (by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ← Prod.neg_mk, map_neg, abs_neg]; rfl) (abs_add_le ..)
  nlinarith [mul_nonneg (mul_nonneg M0.le C0) b, mul_nonneg (mul_nonneg M1.le C1) a]

theorem exists_gauge : ∃ k C, ∀ φ : Joint n, Place.Below J.numbers (2 * frank n - 1) J.Q (fun G => |G φ|) (C * φ.gauge k) := by
  obtain ⟨C, p, h⟩ := J.exists_below
  obtain ⟨k, a, b⟩ := ((eventually_chebNorm_le n).and (eventually_chebNorm_le (base n))).exists
  exact ⟨k, C * k, fun φ => (h φ).mono J.polytope (by grw [a, b, Joint.gauge]; linarith)⟩

theorem exists_cheb : ∃ C, ∀ ψ : Exponent (base n), Place.Below J.numbers (2 * frank n - 1) J.Q (fun G => |G (0, ψ)|) (C * ψ.val.chebNorm) :=
  J.exists_below.imp fun C h ψ => by simpa [Test.chebNorm] using h.2 (0, ψ)

end Joined
end FormsAsCovers.Graph
