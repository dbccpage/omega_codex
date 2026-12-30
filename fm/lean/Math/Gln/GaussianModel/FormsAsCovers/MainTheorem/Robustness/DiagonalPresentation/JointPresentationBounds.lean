import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.JointPresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.FreeModuleLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RelationTransfer

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od)
open FormsAsCovers.Blur.True (IsScalar)
open scoped ENNReal NNReal

open Grand GaussianFoundations.Galois
set_option maxHeartbeats 800000

section
variable {R Λ : Type} [Sections R] [Ring Λ] {k : ℕ} (M : Presentation R Λ (k + 1)) (G : Gauge Λ) (π : ℚ → ℚ → R → consts R) (a : ℚ) {θ θ' : R} (t : ℚ)

variable (θ) in
def Scheme.Input.inner (U : Submodule Λ M.W) : ℝ≥0∞ := G (M.const (π t (t + a) θ)).range (Layer.rel M.const π M.deg M.q (coeffs M) (t + a) ⊔ U)

theorem Slow.span_scalar (U : Submodule Λ M.W) (x) :
    (Submodule.pi univ fun _ : Fin (k + 1) => U).map (.pi fun _ : Unit => Layer.lin M.const fun _ => x) = (U.map (M.const x)).map (.pi fun _ => .id) :=
  (lin_scalar M U x).trans (le_antisymm (by rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, ⟨_, m () trivial, rfl⟩, rfl⟩) (by rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨fun _ => ξ, fun _ _ => m, rfl⟩))

variable (h : IsScalar θ)
include h

theorem Slow.inner_eq (U : Submodule Λ M.W) : letI N := (Formal.image M a θ).presentationModule M π; G (N.top t) (N.bot t ⊔ U.map (.pi fun _ => .id)) = Scheme.Input.inner M G π a θ t U := by
  change G (⨆ x ∈ ({⟨none, a, fun _ _ => θ⟩} : Set (Row R (k + 1) Unit)), x.span M π (t - -a)) ((⨆ x ∈ givenRows M, x.span M π (t - -a)) ⊔ U.map (.pi fun _ : Unit => .id)) = _
  rw [iSup_singleton, iSup_range, sub_neg_eq_add, Scheme.Input.inner, ← Submodule.comap_map_eq_of_injective (f := .pi fun _ : Unit => .id) (fun _ _ e => congrFun e ()) (_ ⊔ U), ← G.map_left,
    ← Submodule.map_top, ← Slow.span_scalar, Submodule.pi_top]
  simp only [Row.span, h.odd_eq_self, add_sub_cancel_right, Layer.rel, Submodule.map_sup, Submodule.map_iSup, ← Submodule.map_comp]; rfl

theorem Slow.inner_bot : letI N := (Formal.image M a θ).presentationModule M π; G (N.top t) (N.bot t) = Scheme.Input.inner M G π a θ t ⊥ := by simpa using Slow.inner_eq M G π a t h ⊥

theorem Slow.inner_rest (U) : (Formal.image M a θ).rest M G U π t = Scheme.Input.inner M G π a θ t (U.map (M.const (π t (t + a) θ))) :=
  .trans (congrArg (G _) (congrArg _ (iSup_singleton.trans (by
    simpa only [Formal.image, h.odd_eq_self, sub_neg_eq_add, add_sub_cancel_right] using! Slow.span_scalar M U (π t (t + a) θ))))) (Slow.inner_eq M G π a t h _)

theorem Slow.inner_cut (k : IsScalar θ') (a') : letI N := ((Formal.image M a θ).cut a' θ').presentationModule M π
    G (N.top t) (N.bot t) = Scheme.Input.inner M G π a θ t (M.const (π (t - a') (t + a) (θ' * θ))).range := by
  refine .trans (congrArg (G _) (iSup_union.trans (congrArg _ (iSup_image.trans (iSup_singleton.trans ?_))))) (Slow.inner_eq M G π a t h _)
  refine .trans ?_ ((Slow.span_scalar M ⊤ (π (t - a') (t + a) (θ' * θ))).trans (congrArg _ (Submodule.map_top _)))
  simp only [Row.span, (k.mul h).odd_eq_self, Submodule.pi_top, Formal.image, sub_neg_eq_add, add_sub_add_right_eq_sub]; rfl

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {Λ : Type} [Ring Λ] {G G' : Gauge Λ} {k l l' j : ℕ}
  {X : Scheme c.R k l} {A : Ambient c.R Λ} {T a a' b t w τ : ℚ} {𝓓 𝓑 : Finset ℚ} {η δ : ℝ} {m : ℝ≥0}

theorem exists_net (a : Op (Sht (matrices L) n)) {K : Set (Diagonal.Label n)} (compact : IsCompact K) (p : 0 < η) : ∃ 𝓐 : Finset (Op (Sht (matrices L) n)),
    ∀ g : c.𝔾, g.1 ∈ Subtype.val '' K → ∃ a₀ ∈ 𝓐, ‖c.act g (c.Q.pair.fam a) - show c.R from c.Q.pair.fam a₀‖ ≤ η := by
  classical
  obtain ⟨s, -, cover⟩ := compact.elim_nhds_subcover _ fun x _ => Diagonal.eventually_translate x a p
  refine ⟨s.image (Diagonal.translate · a), fun g ⟨x, m, e⟩ => ?_⟩
  obtain ⟨y, m, near⟩ := mem_iUnion₂.1 (cover m)
  have : c.act g (c.Q.pair.fam a) = c.Q.pair.fam (Diagonal.translate x a) := (UltraPower.map_diag ..).trans
    (congrArg _ ((congrArg _ (c.Q.fixed_eq _)).trans ((c.M.hom_emb ..).trans (by rw [← e]; exact (c.Q.fixed_eq _).symm))))
  exact ⟨_, Finset.mem_image_of_mem _ m, le_of_eq_of_le ((congrArg (‖· - _‖) this).trans ((congrArg norm (map_sub c.Q.pair.fam ..).symm).trans
    ((Variety.norm_hom ..).trans (norm_sub_rev ..)))) near⟩

variable (X T τ) in
structure Scheme.In (μ : ScaledLengthModel c.M.X) : Prop where
  top : τ ≤ μ.τ
  eqs (r i : Fin k) : X.eqs.q r i ∈ μ.𝓡.sec (X.eqs.deg r)
  row (i : Fin l) : X.row.q i ∈ μ.𝓡.sec (T + X.w)
  lifts (t : ℚ) (i : Fin X.l') : od ((X.lifts t).q i) ∈ μ.𝓡.sec (t - (X.ω - 2 * X.w))
  theta (a : ℚ) : 0 ≤ a → c.Θ a ∈ μ.𝓡.sec a

theorem Scheme.IsSlow.eventually (h : X.IsSlow c T b w η) (τ) : ∀ᶠ μ in scaledLengthModels c.M.X, X.In T τ μ :=
  ((scaledLengthModels_top τ).and <| scaledLengthModels_ring <| (eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (𝓐 := sections c.R) (X.eqs.mem r i)).and <|
    (eventually_all.2 fun i => Graded.eventually_mem (h.mem i).1).and <| (eventually_countable_forall.2 fun t => eventually_all.2 fun i =>
      Graded.eventually_mem (𝓐 := sections c.R) (Image.move_mem TestsBoundedBy.odd (h.lifts t i).1)).and <| eventually_countable_forall.2 fun a =>
        eventually_imp_distrib_left.2 fun p : 0 ≤ a => Graded.eventually_mem (𝓐 := sections c.R) (c.Θ_mem p)).mono fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩

theorem Mimics.back {C : Chart c.R j} {π δ ε} (h : Mimics c X C A G π T m δ t) {U U'} (a : U ≤ X.top A π t) (b : U' ≤ X.top A π t) (sub : X.rels A π t ≤ U')
    (le : G (A.im (C.L t) U) (A.im (C.L t) U') ≤ ε) : G U U' ≤ ε + δ := by
  refine near_trans (Y := U' ⊔ X.top A π t ⊓ (A.act (C.L t)).ker) (le_trans ?_ le) ((near_sup (G.eq_zero le_rfl).le ((G.anti_right sub).trans h.ker)).trans_eq (zero_add _))
  rw [G.map_left, Submodule.comap_map_eq, ← G.self_inf U (U' ⊔ (A.act (C.L t)).ker), inf_comm, ← sup_inf_assoc_of_le _ b]
  exact G.anti_right (le_inf inf_le_right (inf_le_left.trans a))

theorem Ambient.IsShort.le (h : A.IsShort G c.Y m) (t : ℚ) : G (A.Γ t) ⊥ ≤ m * c.Y.G (c.Y.Γ t) ⊥ := by
  simpa only [Ambient.im, map_one, Module.End.one_eq_id, Submodule.map_id, iSup_of_empty] using Atlas.coker_le (x := 1) (t := t) (f := Empty.elim) (a := 0) ⟨h.thick, le_rfl⟩ (one_mem _) nofun

namespace Scheme.Input
variable (I : X.Input A T) (S : Size k l l' 𝓓)

theorem isSlow (h : X.IsSlow c T b w η) {u} {m₀ : ℝ≥0} (pT : 0 ≤ T) (le : b ≤ u) (le' : T + w ≤ u) (size : G' (⊤ : Submodule Λ I.W) ⊥ ≤ m₀) (i) :
    Robustness.IsSlow c G' u m₀ η ((I.present S).side i) := by
  have := h.pos; have := h.lt; have := h.le
  have pη : 0 ≤ η := let ⟨_, a, b, _⟩ := h.row; (Rat.cast_nonneg.2 a).trans b
  let P (D : ℚ) {n} (q : Fin n → c.R) := ∃ w : ℚ, 0 ≤ w ∧ w ≤ η ∧ ∃ σ ∈ sec c.R w, IsUnit σ ∧ ∀ i, ∃ a : c.R, a ∈ range c.Q.pair.fam ∧ ‖c.Θ (D - w) * ev a * od σ - q i‖ ≤ η
  have zero (D n) : P D (0 : Fin n → _) := ⟨0, le_rfl, by simpa, 1, (sections _).one_mem, isUnit_one, fun _ => ⟨0, ⟨0, map_zero _⟩, by simpa⟩⟩
  have all : ∀ r : Index k 𝓓, (I.line r).deg ∈ Icc 0 u ∧ P (I.line r).deg ((I.line r).q i)
    | .eq r => ⟨⟨(h.deg r).1.1, (h.deg r).1.2.trans le⟩, h.eqs r⟩
    | .low j => ⟨⟨le_rfl, show 0 ≤ u by linarith⟩, show P 0 fun _ : Fin 1 => if i = j then 1 else 0 by
        split_ifs; exacts [⟨0, le_rfl, by simpa, 1, (sections _).one_mem, isUnit_one, fun _ => ⟨1, ⟨1, map_one _⟩, by simpa⟩⟩, zero ..]⟩
    | .row j => ⟨show T + X.w ∈ _ by constructor <;> linarith, show P (T + X.w) (if i = j then X.row.q else 0) by split_ifs; exacts [h.row, zero ..]⟩
    | .lift _ | .gens => ⟨⟨le_rfl, show 0 ≤ u by linarith⟩, zero ..⟩
  refine ⟨size, fun _ => (all _).1, fun r => ?_⟩
  obtain ⟨v, x, y, σ, m, u, near⟩ := (all (S.index r)).2
  exact ⟨v, x, y, σ, m, u, padded_rec (p := fun q => ∃ a : c.R, a ∈ range c.Q.pair.fam ∧ ‖c.Θ ((I.line (S.index r)).deg - v) * ev a * od σ - q‖ ≤ η) ⟨0, ⟨0, map_zero _⟩, by simpa⟩ near⟩

variable (G G' w τ 𝓑 δ m) in
structure Charted (S : Size k l l' 𝓓) (μ : ScaledLengthModel c.M.X) (C : Chart c.R j) : Prop where
  size : X.l' = l'
  has : X.In T τ μ
  free : A.IsShort G c.Y m
  thick (i : Bool) : A.IsThick G c.Y {0, T} m (I.Z i)
  scale (U U' : Submodule Λ I.W) : G' U U' = .ofReal μ.ν * ((j + 1) * G U U')
  mimics : ∀ t ∈ Icc w τ, Mimics c X C A G μ.π T m (.ofReal δ / (j + 1)) t ∧ ∀ a ∈ 𝓑, t + a ≤ τ → Matches c X C A G μ.π T m (.ofReal δ / (j + 1)) 𝓓 a t
  pos : 0 ≤ δ ∧ ∀ a ∈ 𝓑, 0 ≤ a

namespace Charted
variable {I S} {μ : ScaledLengthModel c.M.X} {C : Chart c.R j} (h : I.Charted G G' w τ 𝓑 δ m S μ C) {U U' : Submodule Λ A.V}

theorem im_le (x : consts c.R) : A.im x (A.Γ X.ω) ≤ A.Γ X.ω := Submodule.map_le_iff_le_comap.2 (A.holds x.2 _)

theorem ker_le (i t) : I.ker ⊓ X.top A μ.π t ≤ X.rels A μ.π t ⊔ X.rows A μ.π T (I.Z i) t := le_sup_of_le_right <| le_sup_of_le_left <| by
  rintro _ ⟨m, ξ, -, rfl⟩
  exact ⟨_, I.ker_le i m, by rw [A.act_mul, ← Subring.coe_mul, ← μ.is.isRep.mul (by simpa using μ.𝓡.one_mem) (by simpa using μ.𝓡.one_mem), mul_one]⟩

include h

theorem mem (i r n) : (I.present S).q i r n ∈ μ.𝓡.sec ((I.present S).deg r) := padded_rec (zero_mem _) (by
  dsimp only; cases S.index r
  exacts [h.has.eqs _, fun _ => ite_mem.2 ⟨fun _ => μ.𝓡.one_mem, fun _ => zero_mem _⟩, fun _ => by dsimp only [line]; split_ifs; exacts [h.has.row _, zero_mem _], fun _ => zero_mem _,
    fun _ => zero_mem _]) n

theorem rel_eq (i i' t) : Layer.rel I.const μ.π (I.present S).deg ((I.present S).q i) (coeffs ((I.present S).side i')) t = I.down (X.rels A μ.π t ⊔ X.rows A μ.π T (I.Z i) t) :=
  I.rel_eq S h.size (fun _ _ => left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (μ.is.isRep.add (zero_mem _) (zero_mem _)))) ..

theorem bound {x} (a : U ≤ A.Γ X.ω) (b : U' ≤ A.Γ X.ω) (le : G U U' ≤ x / (j + 1)) : G' (I.down U) (I.down U') ≤ .ofReal μ.ν * x := by grw [h.scale, I.len_le a b, le, ENNReal.mul_div_le]

theorem size_le : G' (⊤ : Submodule Λ I.W) ⊥ ≤ .ofReal μ.ν * ((j + 1) * (m * c.Y.G (c.Y.Γ X.ω) ⊥)) := by
  grw [h.scale, ← h.free.le, ← I.len_le le_rfl bot_le, I.down_top]; simp [Ambient.Values.down]

theorem theta_le (p : 0 ≤ a) (le : U ≤ A.Γ X.ω) : A.im (μ.π t (t + a) (c.Θ a)) U ≤ X.top A μ.π (t + a) := by
  rw [← one_mul (c.Θ a), μ.is.isRep.mul (b := t + a) (by simpa using μ.𝓡.one_mem) (by simpa using h.has.theta a p)]; exact (Submodule.map_mono le).trans ((A.holds (μ.π ..).2 _).le _)

theorem gauge_eq (i) (p : 0 ≤ a) (mt : t + a ∈ Icc w τ) (le : U ≤ X.top A μ.π (t + a)) : inner ((I.present S).side i) G' μ.π a (c.Θ a) t (I.down U) =
    .ofReal μ.ν * ((j + 1) * G (A.im (μ.π t (t + a) (c.Θ a)) (A.Γ X.ω)) (X.rels A μ.π (t + a) ⊔ X.rows A μ.π T (I.Z i) (t + a) ⊔ U)) := by
  have sub := (h.mimics _ mt).1.sub (I.le i)
  refine (congrArg₂ (fun x y => G' x (y ⊔ I.down U)) (I.range_const _) (h.rel_eq i i (t + a))).trans ?_
  rw [← I.down_sup (sub.trans (im_le _)) (le.trans (im_le _)), h.scale, I.len_eq (im_le _) ((sup_le sub le).trans (im_le _))]
  congr 2; refine (G.anti_right le_sup_left).antisymm ((G.anti_right ?_).trans (G.self_inf ..).le)
  grw [h.theta_le p le_rfl, inf_comm, sup_inf_assoc_of_le _ (sup_le sub le), ker_le i]; exact sup_le le_rfl le_sup_left

theorem image_le (i) (ma : a ∈ 𝓑) (p : w ≤ t) (l : t + a ≤ τ) (le : U ≤ X.top A μ.π (t + a)) (st : ∀ x y, A.Holds U' (C.E x y))
    (near : G (A.im (C.E 0 0) U') (A.im (C.L (t + a)) U) ≤ .ofReal δ / (j + 1)) : (j + 1) * G (A.im (μ.π t (t + a) (c.Θ a)) (A.Γ X.ω))
      (X.rels A μ.π (t + a) ⊔ X.rows A μ.π T (I.Z i) (t + a) ⊔ U) ≤ G (A.im (c.Θ a) (A.Γ t)) (I.Z i (t + a) ⊔ U') + 4 * .ofReal δ := by
  have pa := h.pos.2 a ma
  have high := (h.mimics (t + a) ⟨by linarith, l⟩).1
  refine ENNReal.mul_le_of_le_div' ((high.back (h.theta_le pa le_rfl) (sup_le (high.sub (I.le i)) le) (le_sup_of_le_left le_sup_left)
    (near_trans ((G.mono (A.im_mul ..).ge (A.im_mul ..).le).trans ((h.mimics t ⟨p, by linarith⟩).2 a ma l).into) (near_trans (C.corner_le (U := A.im (c.Θ a) (A.Γ t)) (U' := I.Z i (t + a) ⊔ U')
      (fun _ _ => (A.holds (C.const ..).1 t).im ((Layer.scalar_theta _).commute _).symm) (fun x y => ?_) le_rfl) ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup
        ((G.anti_right (Submodule.map_mono (le_sup_of_le_left le_sup_right))).trans (high.rows (h.thick i)).2) ((G.anti_right (Submodule.map_mono le_sup_right)).trans near)))))).trans_eq
          (by simp only [div_eq_mul_inv]; ring))
  rw [sup_eq_iSup]; exact .iSup (Bool.rec (st x y) ((h.thick i).holds (C.const ..).1 _))

theorem finite : G' (⊤ : Submodule Λ I.W) ⊥ ≠ ∞ := ne_top_of_le_ne_top (by have := c.Y.finite X.ω; finiteness) h.size_le

theorem finite' (x t U) : G (A.im x (A.Γ t)) U ≠ ∞ :=
  ne_top_of_le_ne_top (by have := c.Y.finite t; finiteness) ((G.anti_right (by simp)).trans ((G.map_le _ _ ⊥).trans (h.free.le t)))

theorem len_eq (i) {P : Formal c.R (S.K + 1)} (fin : (P.gen ∪ P.rel).Finite) (mem : ∀ x ∈ P.gen ∪ P.rel, ∀ o n, x.q o n ∈ μ.𝓡.sec x.deg) (l : t - P.e ≤ τ) {x}
    (e : G' ((P.presentationModule ((I.present S).side i) μ.π).top t) ((P.presentationModule ((I.present S).side i) μ.π).bot t) = .ofReal μ.ν * x) : P.len ((I.present S).side i) G' t = x.toReal := by
  have := congrArg ENNReal.toReal ((P.gauge_eq (M := (I.present S).side i) h.finite fin.countable μ mem (l.trans h.has.top)).symm.trans e)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal μ.pos.le, ENNReal.toReal_ofReal (mul_nonneg μ.pos.le (by
    rw [P.len_eq (M := (I.present S).side i) h.finite fin.countable μ mem (l.trans h.has.top)]; have := μ.pos; positivity)), mul_right_inj' μ.pos.ne'] at this

theorem len_near (i) (ma : a ∈ 𝓑) (p : w ≤ t) (l : t + a ≤ τ) :
    |(interior c ((I.present S).side i) a).len ((I.present S).side i) G' t - (G (A.im (c.Θ a) (A.Γ t)) (I.Z i (t + a))).toReal| ≤ 4 * δ := by
  have pa := h.pos.2 a ma
  have mt : t + a ∈ Icc w τ := ⟨by linarith, l⟩
  have high := (h.mimics _ mt).1
  have upper := h.image_le (U := ⊥) (U' := ⊥) i ma p l bot_le (by simp [Ambient.Holds]) (by simp)
  have lower := (C.le_corner' (fun _ _ => (A.holds (C.const ..).1 t).im ((Layer.scalar_theta _).commute _).symm) fun _ _ => (h.thick i).holds (C.const ..).1 (t + a)).trans <|
    near_trans ((G.mono (A.im_mul ..).ge (A.im_mul ..).le).trans ((h.mimics t ⟨p, by linarith⟩).2 a ma l).onto) (near_trans (G.map_le _ _ (X.rels A μ.π (t + a) ⊔ X.rows A μ.π T (I.Z i) (t + a)))
      ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup ((G.anti_right bot_le).trans high.rels) (high.rows (h.thick i)).1)))
  rw [h.len_eq i (P := interior c _ a) ((finite_singleton _).union (finite_range _)) (by rintro _ (rfl | ⟨r, rfl⟩) _ n; exacts [h.has.theta a pa, h.mem i r n])
    ((sub_neg_eq_add ..).trans_le l) ((Slow.inner_bot _ G' μ.π a t (θ := c.Θ a) (Layer.scalar_theta _)).trans (.trans (by simp [Ambient.Values.down]) (h.gauge_eq i pa mt bot_le)))]
  simp only [sup_bot_eq] at upper ⊢
  have fin := h.finite' (c.Θ a) t (I.Z i (t + a))
  generalize G (A.im (c.Θ a) _) _ = x, G (A.im _ (A.Γ X.ω)) _ = y at *
  rw [ENNReal.div_le_iff' (by simp) (by simp), mul_add, mul_add, mul_add, ENNReal.mul_div_cancel (by simp) (by simp)] at lower
  generalize (j + 1) * y = y at *
  lift x to ℝ≥0 using fin; lift y to ℝ≥0 using ne_top_of_le_ne_top (by finiteness) upper; obtain ⟨δ, rfl⟩ : ∃ x : ℝ≥0, x = δ := ⟨⟨δ, h.pos.1⟩, rfl⟩
  rw [ENNReal.ofReal_coe_nnreal] at upper lower; norm_cast at upper lower; rify at upper lower
  simp only [ENNReal.coe_toReal, abs_le]; constructor <;> linarith [δ.coe_nonneg]

theorem edge_le (i) (pa : 0 ≤ a') (ma : a ∈ 𝓑) (ma' : a' + a ∈ 𝓑) (p : w + a' ≤ t) (l : t + a ≤ τ) : ((interior c ((I.present S).side i) a).cut a' (c.Θ a')).len ((I.present S).side i) G' t ≤
    (G (A.im (c.Θ a) (A.Γ t)) (I.Z i (t + a) ⊔ A.im (c.Θ (a' + a : ℚ)) (A.Γ (t - a')))).toReal + 4 * δ := by
  have e : t - a' + (a' + a) = t + a := by ring
  have := h.pos.2 a ma; have fin := h.finite' (c.Θ a) t
  have sub := h.theta_le (t := t - a') (h.pos.2 _ ma') le_rfl
  have near := ((h.mimics (t - a') ⟨by linarith, by linarith⟩).2 _ ma' (e.trans_le l)).onto
  rw [e] at sub near; rw [A.im_mul, A.im_mul] at near
  have mul : c.Θ a' * c.Θ a = c.Θ (a' + a : ℚ) := by rw [Rat.cast_add, AddChar.map_add_eq_mul]
  rw [h.len_eq i (P := (interior c _ a).cut a' (c.Θ a')) ((finite_singleton _).union ((finite_range _).union ((finite_singleton _).image _)))
    (by rintro _ (rfl | ⟨r, rfl⟩ | ⟨_, rfl, rfl⟩) _ n; exacts [h.has.theta a this, h.mem i r n, mem_of_eq_of_mem mul (h.has.theta _ (h.pos.2 _ ma'))]) ((sub_neg_eq_add ..).trans_le l)
    ((Slow.inner_cut _ G' μ.π a t (θ := c.Θ a) (θ' := c.Θ a') (Layer.scalar_theta _) (Layer.scalar_theta _) a').trans
      (.trans (congrArg _ (by rw [mul]; exact I.range_const _)) (h.gauge_eq i this ⟨by linarith, l⟩ sub)))]
  exact (ENNReal.toReal_mono (by simp [fin, ENNReal.mul_eq_top]) (h.image_le i ma (by linarith) l sub (fun _ _ => (A.holds (C.const ..).1 _).im ((Layer.scalar_theta _).commute _).symm) near)).trans
      (ENNReal.toReal_add_le.trans (by simp [h.pos.1]))

theorem isInner (i) {K w' τ'} (pa : 0 ≤ a') (ma : a ∈ 𝓑) (ma' : a' + a ∈ 𝓑) (p : w + a' ≤ w') (l : τ' + a ≤ τ) (given : ∀ t ∈ Icc w' τ',
    letI f t := (G (A.im (c.Θ a) (A.Γ t)) (I.Z i (t + a))).toReal
    f t + 4 * δ ≤ 1 ∧ (∀ t' ∈ Icc w' τ', f t + 8 * δ ≤ f t' + K * |(t - t' : ℝ)| + w') ∧
      (G (A.im (c.Θ a) (A.Γ t)) (I.Z i (t + a) ⊔ A.im (c.Θ (a' + a : ℚ)) (A.Γ (t - a')))).toReal + 4 * δ ≤ w') :
    IsInner c ((I.present S).side i) G' K w' τ' a' (interior c ((I.present S).side i) a) :=
  have near {t} (m : t ∈ Icc w' τ') := abs_le.1 (h.len_near (t := t) i ma (by linarith [m.1]) (by linarith [m.2]))
  ⟨fun t m => ⟨by linarith [(near m).2, (given t m).1], fun t' k => by linarith [(near m).2, (near k).1, (given t m).2.1 t' k]⟩,
    fun t m => (h.edge_le i pa ma ma' (p.trans m.1) (by linarith [m.2])).trans (given t m).2.2⟩

theorem rest_le (i) {B} (thick : A.IsThick G c.Y {0} m B) (ma : a ∈ 𝓑) (mt : t ∈ 𝓓) (p : w ≤ t) (l : t + a ≤ τ) :
    (interior c ((I.present S).side i) a).rest ((I.present S).side i) G' (I.down (B X.ω)) μ.π t ≤
      .ofReal μ.ν * (G (A.Γ t) (A.Γ t ⊓ (I.Z i (t + a)).comap (A.act (c.Θ a)) ⊔ B t) + 4 * .ofReal δ) := by
  have pa := h.pos.2 a ma
  obtain ⟨low, fit⟩ := h.mimics t ⟨p, by linarith⟩
  replace fit := fit a ma l
  refine ((Slow.inner_rest ((I.present S).side i) G' μ.π a t (θ := c.Θ a) (Layer.scalar_theta _) _).trans ((congrArg _ (I.down_im (thick.le _) _)).trans
    (h.gauge_eq i pa ⟨by linarith, l⟩ (h.theta_le pa (thick.le _))))).trans_le (mul_le_mul_right (ENNReal.mul_le_of_le_div' ?_) _)
  have top (U) : A.im (μ.π t (t + a) (c.Θ a)) (A.im (μ.π t t 1) U) = A.im (μ.π t (t + a) (c.Θ a)) U := by
    rw [← A.im_mul, ← Subring.coe_mul, ← μ.is.isRep.mul (by simpa using h.has.theta a pa) (by simpa using μ.𝓡.one_mem), mul_one]
  refine (G.mono (top _).ge ((Submodule.map_sup ..).trans_le (sup_le_sup (Submodule.map_le_iff_le_comap.2 inf_le_right) (top _).le))).trans ((G.map_le ..).trans
    ((low.back le_rfl (sup_le inf_le_left (Submodule.map_mono (thick.le _))) (le_sup_of_le_left (le_inf (le_sup_left.trans (low.sub le_rfl)) (fit.rels.trans (Submodule.comap_mono le_sup_left))))
      (ε := .ofReal δ / (j + 1) + (G (A.Γ t) (A.Γ t ⊓ (I.Z i (t + a)).comap (A.act (c.Θ a)) ⊔ B t) / (j + 1) + (.ofReal δ / (j + 1) + .ofReal δ / (j + 1)))) ?_).trans_eq
        (by simp only [div_eq_mul_inv]; ring)))
  rw [← A.im_mul, low.source]
  refine near_trans (low.into ⟨⟨h.free.thick.1, fun _ _ _ _ t m => (h.free.thick.le t m).trans (by gcongr; simp)⟩, le_rfl⟩) (near_trans (C.corner_le (fun _ _ => A.holds (C.const ..).1 _)
    (fun x y => ?_) le_rfl) ((G.mono_left (Submodule.map_sup ..).le).trans (near_sup ((G.anti_right (Submodule.map_mono le_sup_left)).trans (fit.ker mt (h.thick i)).2)
      ((G.anti_right (le_of_eq_of_le (by rw [← A.im_mul, low.source] : _ = A.im (C.L t) (A.im (μ.π t t 1) (B X.ω))) (Submodule.map_mono le_sup_right))).trans (low.onto thick)))))
  rw [sup_eq_iSup]; exact .iSup (Bool.rec (thick.holds (C.const ..).1 _) ((A.holds (C.const ..).1 _).inf (((h.thick i).holds (C.const ..).1 _).comap ((Layer.scalar_theta _).commute _).symm)))

end Charted
end Scheme.Input
end FormsAsCovers.Summit.Robustness
