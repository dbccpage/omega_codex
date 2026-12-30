import Gln.GaussianModel.TensorProducts.FibreProduct.Compositum.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.ModeratePlaces

noncomputable section
namespace GaussianTensorProducts.Product.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FarHeightComposite FormsAsCovers FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open QuaternionForms (Within)
open Chow (of)
open scoped Grand.Volume

attribute [local instance] ratField

variable {L : Lin} [World L] [Arith L]

theorem femb_eq_femb (m n : ℕ) [NeZero m] [NeZero n] : embeddingInAlgebraicClosure₂ m = embeddingInAlgebraicClosure₂ n := Subsingleton.elim (α := ℚ →+* _) ..

theorem legField_eq (m n : ℕ) [NeZero m] [NeZero n] : legField L m = legField L n := by unfold legField; rw [femb_eq_femb m n]

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)] (F : Fibre L r)

def Same (i j) (ψ : Exponent (r i)) (χ : Exponent (r j)) : Prop :=
  ∃ a b, (F.𝓖 i).isUnits.Agrees ψ a ∧ (F.𝓖 j).isUnits.Agrees χ b ∧ ops (F.emb i) a = ops (F.emb j) b

theorem same_anomaly (i j) (a : ℚˣ) : F.Same i j (anomalyExponent a) (anomalyExponent a) ∧ F.Same i j (anomalyExponent a).exponentFieldMirror (anomalyExponent a).exponentFieldMirror := by
  simp only [Same, funext_iff, ← Op.graph_inj, Laurent.graph_ofFEmb, graph_ofMap]
  have : Subsingleton (NumberField.InfinitePlace (Fld (r i))) := inferInstanceAs (Subsingleton (NumberField.InfinitePlace ℚ))
  obtain ⟨x, h⟩ := exists_imitates (n := r i) (a := a) L (Graph.Base.isRound _)
  obtain ⟨x, rfl⟩ : ∃ y : ℕ → Auto L, (fun i => matrixClass (y i)) = x := ⟨fun i => (x i).rep, by simp⟩
  have k : Imitates (n := r j) a atTop fun i => matrixClass (x i) := ⟨by rw [legField_eq _ (r i)]; exact h.1, by rw [femb_eq_femb _ (r i)]; exact h.2⟩
  have m (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (h.1 i)
  have m' (i) := InvertibleMatrixClass.over_matrixClass_iff.1 (k.1 i)
  constructor
  · obtain ⟨y, p, u⟩ := agrees_map (F.𝓖 i) m h.isUnitOf_first
    obtain ⟨z, q, v⟩ := agrees_map (F.𝓖 j) m' k.isUnitOf_first
    exact ⟨y, z, p, q, fun n => by rw [u, v, (F.legs i j (m n)).1]⟩
  · obtain ⟨y, p, u⟩ := agrees_map (F.𝓖 i) m h.isUnitOf_second
    obtain ⟨z, q, v⟩ := agrees_map (F.𝓖 j) m' k.isUnitOf_second
    exact ⟨y, z, p, q, fun n => by rw [u, v, (F.legs i j (m n)).2]⟩

theorem ae_whole {n : ℕ} [NeZero n] (𝓖 : Grand.Setting L n) (S : ModeratePlaces (listed (heights 𝓖.sights)) (hyperfilter ℕ)) {t : Set (Exponent n)}
    (count : t.Countable) : ∀ᵐ x ∂S.μ, ∃ c : Chain n, Boundary.Bars.Whole c ∧ ∀ ψ ∈ t, c.val ψ = S.order (𝓖.u ψ) x := by
  choose s m e using fun j => (forall_heights (P := fun h => ∃ s ∈ 𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _ (listed_mem j)
  exact (Value.ae_fixed_whole (funext e) S (fun j ψ => (𝓖.agrees (m j) ψ).mono_left Nat.hyperfilter_le_atTop) count).mono fun _ => .imp fun _ => And.right

theorem anomaly_ext {m n} {c : Chain m} {d : Chain n} (h : ∀ a : ℚˣ, c.anomaly a = d.anomaly a) : c.anomaly = d.anomaly := funext fun k => by
  obtain rfl | ne := eq_or_ne k 0
  exacts [by simp [Chain.anomaly, Chain.shrink], h (.mk0 k ne)]

theorem livesOn : LivesOn F.Y (val '' {c | Matched c}) := by
  obtain ⟨R⟩ := F.nonempty_room
  choose e M _ h using fun j => (F.holds j).exists_orders R (F.𝓖 j).isUnits
  have x (φ : Exps r) (j) := (F.𝓖 j).isUnits.agrees_rep (-φ j)
  obtain ⟨b, eb⟩ : ∃ b : Exps r → J → R.L, ∀ φ j, R.lim (ops (F.emb j) fun i => ((F.𝓖 j).u (-φ j) i).rep) = b φ j := ⟨_, fun _ _ => rfl⟩
  have all (φ : Exps r) (l : List J) : ∃ g, F.monos.Mono (l.map fun j => Pi.single j (φ j)).sum g ∧ UltraPower.mk _ g = R.j.hom (l.map (b φ)).prod := by
    induction l with
    | nil => exact ⟨1, F.monos.one, by simp⟩
    | cons j l ih =>
      obtain ⟨g, m, k⟩ := ih
      refine ⟨_, by simpa using F.monos.mul (F.mono (x φ j)) m, ?_⟩
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, k, ← eb]; exact congrArg (· * _) (e j (x φ j))
  choose g mono eq using fun φ => all φ Finset.univ.toList
  simp only [Finset.sum_map_toList, Finset.univ_sum_single] at mono
  refine livesOn_of_ambient two_mul_half R.polytope R.nonneg R.big R.dense (fun φ => ?_)
    (fun φ => R.sec (isPolytope_lin φ) (eq φ) (.of_mono (mono φ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := F.monos.inv (mono φ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (eq φ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  choose S f t w using fun j => (h j 1 one_pos μ mod).2
  have same {i j ψ χ} : F.Same i j ψ χ → ∀ᵐ p ∂μ, (S i).order ((F.𝓖 i).u ψ) (f i p) = (S j).order ((F.𝓖 j).u χ) (f j p) := fun ⟨a, b, x, y, e⟩ => by
    filter_upwards [w i x, w j y] with p x y
    rw [← x.mean_pure, ← y.mean_pure]; exact congrArg (fun g => QuaternionForms.mean (special p (R.lim g))) e
  have : Countable ℚˣ := Units.val_injective.countable
  have c (j) := (count.image (-· j)).union ((Set.countable_range fun a : ℚˣ => anomalyExponent (n := r j) a).union
    (Set.countable_range fun a : ℚˣ => (anomalyExponent (n := r j) a).exponentFieldMirror))
  filter_upwards [ae_all_iff.2 fun j => (t j).eventually (ae_whole _ (S j) (c j)),
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun a => (same (F.same_anomaly i j a).1).and (same (F.same_anomaly i j a).2),
    (ae_ball_iff count).2 fun φ _ => ae_all_iff.2 fun j => (w j (x φ j)).and (mod.ae_finite (b φ j))] with p c legs w
  choose c whole v using c
  have rat {j} (c : Chain (r j)) (a : ℚˣ) : c.anomaly a = c.fieldAnomaly a := (c.fieldAnomaly_rat (a := a) rfl).symm
  refine ⟨_, ⟨c, ⟨fun i j => anomaly_ext fun a => ?_, fun i j => anomaly_ext fun a => ?_, whole⟩, rfl⟩, fun φ m => ?_⟩
  · simpa only [← v _ _ (.inr (.inl ⟨a, rfl⟩)), val_anomalyExponent, rat] using (legs i j a).1
  · simpa only [← v _ _ (.inr (.inr ⟨a, rfl⟩)), val_fmirror_anomalyExponent, ← rat, Chain.fieldMirror_anomaly] using (legs i j a).2
  rw [← map_neg, val_apply, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset J).toList with
  | nil => simpa [(special p).map_one] using QuaternionForms.within_one
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [(special p).map_mul (w φ m j).2 (list_prod_mem (List.forall_mem_map.2 fun j _ => (w φ m j).2)), v j ((-φ) j) (.inl ⟨φ, m, rfl⟩), ← eb]
    exact (w φ m j).1.mul ih

theorem eventually_below (j) : ∀ᶠ C : ℝ in atTop, ∀ φ : Exponent (r j),
    Place.Below F.Y (2 * half r - 1) F.Q (fun G => |G (inj r j φ)|) (C * φ.val.chebNorm) := by
  obtain ⟨R⟩ := F.nonempty_room
  obtain ⟨e, M, M0, h⟩ := (F.holds j).exists_orders R (F.𝓖 j).isUnits
  obtain ⟨C, C0, s⟩ := exists_size (F.𝓖 j)
  have below {φ g b} {N} (m : F.monos.Mono φ g) (e : UltraPower.mk _ g = R.j.hom b) := R.below (N := N) (R.sec (isPolytope_lin φ) e (.of_mono m (by simp)))
    ((QuaternionForms.SubAux.isUnit_map R.j.hom).1 (e ▸ .of_mul_eq_one _ (map_mul_eq_one _ (F.monos.inv m).choose_spec.2.1)))
  filter_upwards [eventually_ge_atTop (2 * M * C)] with K le φ
  have x := (F.𝓖 j).isUnits.agrees_rep φ
  have a := φ.val.chebNorm_nonneg
  have := below (F.mono x) (e x) (by positivity) fun ρ p μ _ m => (h ρ p μ m).1 _ (C * φ.val.chebNorm) (by simpa using s φ)
  simp only [Pi.single_neg, map_neg, abs_neg] at this
  exact this.mono F.polytope (by nlinarith)

theorem exists_below : ∃ C ≥ 0, ∀ j (φ : Exponent (r j)), Place.Below F.Y (2 * half r - 1) F.Q (fun G => |G (inj r j φ)|) (C * φ.val.chebNorm) :=
  ((eventually_ge_atTop 0).and (eventually_all.2 F.eventually_below)).exists

theorem exists_gauge : ∃ k C, ∀ j (φ : Exponent (r j)), Place.Below F.Y (2 * half r - 1) F.Q (fun G => |G (inj r j φ)|) (C * φ.gauge k) := by
  obtain ⟨C, p, h⟩ := F.exists_below
  obtain ⟨k, a⟩ := (eventually_all.2 fun j => eventually_chebNorm_le (r j)).exists
  exact ⟨k, C * k, fun j φ => (h j φ).mono F.polytope (by grw [a, mul_assoc])⟩

theorem isSteady : Sign.IsSteady F.Y := fun φ k u => ⟨F.Y.num (of (seg φ) * ∏ i, of (seg (u i))), fun t m => by
  have x : ∏ i, of (seg (u i)) ∈ nef _ := prod_mem fun _ _ => of_mem_nef (isPolytope_seg _)
  have a := (isToric_seg (t • φ)).sub (isToric_seg φ)
  have z := F.livesOn (D := fun _ => (seg (t • φ) - seg φ)⁺) (fun _ => a.posPart) (fun _ => posPart_nonneg _) antitone_const (by
    rintro _ ⟨p, -, rfl⟩
    have : val p (t • φ) = t * val p φ := by simp [val_apply, Finset.mul_sum]
    refine tendsto_const_nhds_iff.2 (max_eq_right (sub_nonpos.2 (max_le ?_ (le_max_right ..))))
    exact this.trans_le ((mul_le_mul_of_nonneg_left (le_max_left _ 0) m.1).trans (mul_le_of_le_one_left (le_max_right ..) m.2))) x
  have := (num_mono F.Y a a.posPart (le_posPart _) x).trans_eq (tendsto_const_nhds_iff.1 z)
  rwa [Chow.of_sub (isToric_seg _) (isToric_seg _), sub_mul, map_sub, sub_nonpos] at this⟩

end GaussianTensorProducts.Product.Fibre
