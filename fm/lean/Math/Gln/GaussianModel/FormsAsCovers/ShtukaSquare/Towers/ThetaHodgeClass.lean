import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Compositum
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Saturation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Theta

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite 𝔸
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late)
open Grand.Volume (Exact vol ofMap)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {g : GL (Fin n) 𝔸} {P Q : Val (Exponent n) → ℝ} {δ : ℝ}
open Hodge (IsTheta)
variable {φ₀ : Test (Fin n) ℝ}

scoped instance instModuleRatTestFinReal : Module ℚ (Test (Fin n) ℝ) := .compHom _ (algebraMap ℚ ℝ)

variable (n) in
def thetas : Set (Test (Fin n) ℝ) := {φ | IsTheta φ ∧ φ 0 = 1 ∧ ∫ x, φ x = 1}

omit [HasField n] [NeZero n] in
theorem convex_thetas : Convex ℚ (thetas n) := fun φ h ψ k a b p q e => by
  change (a : ℝ) • φ + (b : ℝ) • ψ ∈ thetas n
  refine ⟨(h.1.smul (Rat.cast_nonneg.2 p)).add (k.1.smul (Rat.cast_nonneg.2 q)), ?_⟩
  rw [← Test.mirror_apply_zero]; simp [h.2, k.2, Test.mirror_apply_zero, ← Rat.cast_add, e]

structure HodgeModel (𝓔 : Ground L n) (𝓖 : Setting L n) (𝔾 : Subgroup (GL (Fin n) 𝔸)) (V : Submodule ℚ (Test (Fin n) ℝ)) (stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V)
    (A : Set (Op (Sht (matrices L) n))) extends Model 𝓔.k 𝓔.scaling Unit (2 * frank n - 2) (fun g : 𝔾 => OpHom.ofFEmb (Sht.act _ g.1)) fun g (v : V) => ⟨_, stable g v⟩ where
  toric : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (Y : Numbers E (2 * frank n - 2)) (H : Polar Unit (2 * frank n - 2) Y) (x : _), X.tower.IsToric H x
  countable : Countable V
  scalars {a : ℚ} : 0 ≤ a → X.tower.scalars (fun _ => a) = x '' (a • {v : V | v.1 ∈ thetas n})
  unit {ψ : Exponent n} (m : ψ.val ∈ V) : ψ ≠ 0 → (UltraPower.mk late fun i => x (-⟨_, m⟩) * Variety.emb _ X.F (ofMap (𝓖.u ψ i).rep.1)) ∈ sec X.Lim 0
  tame {ψ : Exponent n} (m : ψ.val ∈ V) {t : ℚ} {ε : ℝ} : ψ ≠ 0 → 0 < t → 0 < ε →
    ∀ᶠ i in late, X.tower.IsRatio (fun _ => t) ε (x (-⟨_, m⟩) * Variety.emb _ X.F (ofMap (𝓖.u ψ i).rep.1))
  ratio {a : Op (Sht (matrices L) n)} {ε : ℝ} : a ∈ A → 0 < ε → ∃ t, Pos t ∧ X.tower.IsRatio t ε (Variety.emb _ X.F a)
  made : ∃ (R : _) (𝓢 : (𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R)) (e : 𝓢.D = (2 * frank n - 2 : ℕ))
      (f : V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap →+ Unit → 𝓖.factor.E) (i : V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap →+ V)
      (H : Polar Unit (2 * frank n - 2) (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f)),
    f = (AddMonoidHom.single (fun _ : Unit => 𝓖.factor.E) ()).comp (Submodule.subtype _).toAddMonoidHom ∧ (∀ ψ, (i ψ).1 = ψ.1.val) ∧
      X.tower.IsMade H (x.compAddMonoidHom i) (narrowOf (𝓔.fibre 𝓖) f fun ψ => x (i ψ)) (.range acts.hom)
  saturated {v : V} {a : ℚ} {Φ : Finset V} : 0 < a → v.1 0 = 1 → ∫ x, v.1 x = 1 → (∀ φ ∈ Φ, φ.1 ∈ thetas n) →
    (∀ᶠ c in Blur.Volume.remote n, ∃ φ ∈ Φ, c.1.G φ.1 ≤ c.1.G v.1) → (UltraPower.mk late fun _ => x (a • v)) ∈ X.tower.𝒜 fun _ => a
  remote : ∃ (Y : Numbers (V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap) (2 * frank n - 2)) (H : Polar Unit (2 * frank n - 2) Y)
      (i : V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap →+ V) (o : V), o.1 ∈ thetas n ∧ (∀ ψ, (i ψ).1 = ψ.1.val) ∧ X.tower.IsToric H (x.compAddMonoidHom i) ∧
    (∀ ψ, (o + i ψ).1 ∈ thetas n → ∃ k, ψ ∈ points (H.body k 1)) ∧ ∀ P Q, IsPolytope P → IsPolytope Q → 0 ≤ P → 0 ≤ Q →
    (∀ᶠ c in Blur.Volume.remote n, P ((-c.1.val).comp (Submodule.subtype _).toAddMonoidHom) ≤ Q ((-c.1.val).comp (Submodule.subtype _).toAddMonoidHom)) → vol Y P ≤ vol Y Q

structure Suits (𝓖 : Setting L n) (𝔾 : Subgroup (GL (Fin n) 𝔸)) : Prop where
  sees : 𝓖.SeesLegs
  agrees (g : 𝔾) (ψ : Exponent n) : 𝓖.isUnits.Agrees (g.1 • ψ) fun i => Auto.hom (Sht.act _ g.1).toHom (𝓖.u ψ i).rep

variable (two : 2 ≤ frank n) {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (lin : 𝔾 ≤ linearGL n)
include two lin
theorem exists_suits (S : Finset (FarHeightComposite L n)) {T : Set (FarHeightComposite L n)} (c : T.Countable) :
    ∃ 𝓖 : Setting L n, Suits 𝓖 𝔾 ∧ S ⊆ 𝓖.sights ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  classical
  obtain ⟨𝓗, le, H, μ, small, a, b⟩ := Shtuka.exists_seesLegs L two S
  obtain ⟨S₀, -, h⟩ := Lower.exists_low two μ
  obtain ⟨𝓖, e, k⟩ := h (Finset.subset_union_left (s₂ := 𝓗.sights)) (c.union (Set.countable_range fun p : ↥(S₀ ∪ 𝓗.sights) × 𝔾 => p.1.1.act ⟨p.2, lin p.2.2⟩))
  have sub : 𝓗.sights ⊆ 𝓖.sights := e ▸ Finset.subset_union_right
  exact ⟨𝓖, ⟨⟨H, μ, small, sub a, sub b⟩, fun g ψ => agrees_of_gap fun s m => (Sight.agrees_comp.1 (k _ (.inr ⟨(⟨s, e ▸ m⟩, g), rfl⟩) ψ) :)⟩, le.trans sub, fun s m => k s (.inl m)⟩

set_option maxHeartbeats 800000 in
theorem nonempty_of_volume (det : ∀ g ∈ 𝔾, absDet g = 1) (suits : Suits 𝓖 𝔾) {𝓔 : Ground L n} (fix : ∀ g ∈ 𝔾, 𝓔.Fixes g)
    {R} (𝓢 : (𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R))
    {V : Submodule ℚ (Test (Fin n) ℝ)} [Countable V] (stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V) (origin : φ₀ ∈ thetas n) (mem : φ₀ ∈ V) (p : IsPolytope P)
    (sub : ∀ ψ ∈ points P, ψ.val ∈ V ∧ φ₀ + ψ.val ∈ thetas n) (big : 0 < Ground.volume 𝓢 (Ground.dim_eq 𝓢 suits.sees two) P) {C : ℝ}
    (bound : ∀ Q, IsPolytope Q → (∀ ψ ∈ points Q, φ₀ + ψ.val ∈ thetas n) → Ground.volume 𝓢 (Ground.dim_eq 𝓢 suits.sees two) Q ≤ C)
    {A : Set (Op (Sht (matrices L) n))} (count : A.Countable) : Nonempty (HodgeModel 𝓔 𝓖 𝔾 V stable A) := by
  classical
  have e := Ground.dim_eq 𝓢 suits.sees two
  have : NeZero (2 * frank n - 2) := ⟨by omega⟩
  let _ := Variety.algebraAlong ℚ (Variety.emb (Sht.Ground L n) (Op (Sht (matrices L) n)))
  let E : Submodule ℚ (Exponent n) := V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap
  let i : E →+ V := .mk' (fun ψ => ⟨ψ.1.val, ψ.2⟩) fun _ _ => rfl
  have inj : Function.Injective i := fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  have := inj.countable
  let f : E →+ Unit → 𝓖.factor.E := (AddMonoidHom.single (fun _ : Unit => 𝓖.factor.E) ()).comp E.subtype.toAddMonoidHom
  let S : Set E := {ψ | φ₀ + ψ.1.val ∈ thetas n}
  have vols {Q : Val E → ℝ} (q : IsPolytope Q) : vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) Q = Ground.volume 𝓢 e fun G => Q (G.comp E.subtype.toAddMonoidHom) := Vol.vol_comap _ f q
  have bdd : BddAbove (vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) '' {Q | IsPolytope Q ∧ points Q ⊆ S}) :=
    ⟨C, Set.forall_mem_image.2 fun Q ⟨q, l⟩ => (vols q).trans_le (bound _ (q.comp _) (by rw [Vol.points_comp q]; exact Set.forall_mem_image.2 l))⟩
  have has : Ground.volume 𝓢 e P ∈ vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) '' {Q | IsPolytope Q ∧ points Q ⊆ S} := by
    obtain ⟨π, inv⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
    replace inv {ψ} (m : ψ ∈ points P) : (π ψ).1 = ψ := congrArg Subtype.val (LinearMap.congr_fun inv ⟨ψ, (sub ψ m).1⟩)
    have q := p.comp π.toAddMonoidHom
    refine ⟨_, ⟨q, by rw [Vol.points_comp p]; exact Set.image_subset_iff.2 fun ψ m => show φ₀ + (π ψ).1.val ∈ thetas n from (inv m).symm ▸ (sub ψ m).2⟩,
      (vols q).trans (congrArg _ (funext fun G => ?_))⟩
    obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
    have le {G G' : Val (Exponent n)} (h : ∀ ψ ∈ points P, G ψ = G' ψ) : P G ≤ P G' := let ⟨ψ, m, e⟩ := b G; e.ge.trans ((h ψ (a ψ m)).trans_le (a ψ m G'))
    exact le_antisymm (le fun ψ m => congrArg G (inv m)) (le fun ψ m => congrArg G (inv m).symm)
  obtain ⟨H, -, body⟩ := exists_polar _ (S := S) ((convex_thetas.translate_preimage_right φ₀).linear_preimage (V.subtype ∘ₗ i.toRatLinearMap))
    (show φ₀ + 0 ∈ thetas n by rwa [add_zero]) (big.trans_le (le_csSup bdd has)) (isLUB_csSup ⟨_, has⟩ bdd)
  let τ : 𝔾 →* AddMonoid.End V := ⟨⟨fun g => AddMonoidHom.mk' (fun v => ⟨_, stable g v⟩) fun _ _ => Subtype.ext (smul_add ..),
    AddMonoidHom.ext fun v => Subtype.ext (one_smul _ v.1)⟩, fun g h => AddMonoidHom.ext fun v => Subtype.ext (mul_smul g.1 h.1 v.1)⟩
  have unit (ψ : E) : (𝓔.fibre 𝓖).unit (f ψ) = fun j => ofMap (𝓖.u ψ.1 j).rep.1 := 𝓔.word_eq _
  obtain ⟨M, -, toric, made, scalars, ratio, quot⟩ := exists_model (𝓔.fibre 𝓖) 𝓢 e f (A := fun _ => A) (fun _ => count) (by omega) H (fun g : 𝔾 => OpHom.ofFEmb (Sht.act _ g.1)) τ (fun a => Op.graph_inj.1 (by simp))
    (fun g h a => Op.graph_inj.1 (by simp [Sht.act_act _ (lin g.2) (lin h.2)])) (fun g => 𝓔.act_emb (fix g g.2)) (fun g _ => 𝓔.exists_tinySet (lin g.2) (fix g g.2) two) inj
    (fun g ψ => ⟨⟨g.1 • ψ.1, stable g (i ψ)⟩, rfl, by rw [unit]; simpa only [Volume.ofMap_hom] using! Ground.mono 𝓢 (suits.agrees g ψ.1)⟩)
    (.mk' (fun a => a () • (⟨φ₀, mem⟩ : V)) fun _ _ => add_smul ..) (S := fun a => {v | 0 ≤ a ∧ v ∈ a () • {v : V | v.1 ∈ thetas n}})
    (fun a => Set.ext fun v => ⟨by
      rintro ⟨_, ⟨z, k⟩, rfl⟩
      obtain ⟨ψ, m, rfl⟩ := (body a z _).1 k
      exact ⟨z, ⟨φ₀, mem⟩ + i ψ, m, by simp only [map_rat_smul i, smul_add, AddMonoidHom.mk'_apply]⟩, by
      rintro ⟨z, v, m, rfl⟩
      obtain ⟨ψ, rfl⟩ : ∃ ψ, ⟨φ₀, mem⟩ + i ψ = v := ⟨⟨⟨v.1 - φ₀, by simp [m.2.1, origin.2.1], by simp [MeasureTheory.integral_sub v.1.integrable φ₀.integrable, m.2.2, origin.2.2]⟩,
        V.sub_mem v.2 mem⟩, Subtype.ext (add_sub_cancel φ₀ v.1)⟩
      exact ⟨a () • ψ, ⟨z, (body a z _).2 ⟨ψ, m, rfl⟩⟩, by simp only [map_rat_smul i, smul_add, AddMonoidHom.mk'_apply]⟩⟩)
    (by
      rintro g a _ ⟨z, v, m, rfl⟩
      exact ⟨z, τ g v, show g.1 • v.1 ∈ thetas n from ⟨m.1.act g.1, by simpa using m.2.1, by rw [Test.integral_act, det g g.2, one_smul, m.2.2]⟩, (map_rat_smul (τ g) ..).symm⟩)
  replace quot {ψ} (m : ψ ∈ E) (z : ψ ≠ 0) : M.X.tower.Terms late 0 fun j => {M.x (-i ⟨ψ, m⟩) * Variety.emb _ M.X.F (ofMap (𝓖.u ψ j).rep.1)} := by
    have k := quot ⟨ψ, m⟩
    rwa [show (𝓔.fibre 𝓖).units f ⟨ψ, m⟩ = (𝓔.fibre 𝓖).unit (f ⟨ψ, m⟩) from dite_eq_right (mt (congrArg Subtype.val) z), unit] at k
  refine ⟨M, ⟨E, _, inferInstance, _, H, _, toric⟩, inferInstance, fun z => (scalars _).trans (congrArg _ (Set.ext fun _ => and_iff_right fun _ => z)), fun m z => (quot m z).mk_mem,
    fun m t _ z p q => (quot m z).isRatio (t := fun _ => t) (fun _ => p) q, fun m q => by simpa [Compositum.op, Ground.fibre] using! ratio () _ m _ q,
    ⟨R, 𝓢, e, f, i, H, rfl, fun _ => rfl, made⟩, fun {v a Φ} z zero mass theta le => ?_,
    ⟨_, H, i, ⟨φ₀, mem⟩, origin, fun _ => rfl, toric, fun ψ m => (body 1 zero_le_one _).2 ⟨ψ, m, one_smul ..⟩, fun P Q p q a b l => by
      rw [vols p, vols q]; exact Ground.volume_mono 𝓢 e (p.comp _) (q.comp _) (fun _ => a _) (fun _ => b _) l⟩⟩
  have split {v : V} (a : v.1 0 = 1) (b : ∫ x, v.1 x = 1) : ∃ ψ, ⟨φ₀, mem⟩ + i ψ = v := ⟨⟨⟨v.1 - φ₀, by simp [a, origin.2.1],
    by simp [MeasureTheory.integral_sub v.1.integrable φ₀.integrable, b, origin.2.2]⟩, V.sub_mem v.2 mem⟩, Subtype.ext (add_sub_cancel φ₀ v.1)⟩
  obtain ⟨ψ, rfl⟩ := split zero mass
  have pos : Pos fun _ : Unit => a := fun _ => z
  rw [smul_add, ← map_rat_smul i, M.x.map_add_eq_mul]
  refine toric.mem (ψ := a • ψ) pos (fun k _ m => ?_) fun t q => ?_
  · obtain ⟨χ, j, rfl⟩ := (body _ pos.le _).1 ⟨k, m⟩
    exact (scalars _).ge ⟨_, ⟨pos.le, ⟨φ₀, mem⟩ + i χ, j, rfl⟩, by dsimp only; rw [smul_add, ← map_rat_smul i, M.x.map_add_eq_mul]; rfl⟩
  refine (Φ.eventually_all.2 fun φ m => show ∀ᶠ k in atTop, ∃ χ, ⟨φ₀, mem⟩ + i χ = φ ∧ a • χ ∈ points (H.body k fun _ => a) from ?_).mono fun k all => ?_
  · obtain ⟨χ, rfl⟩ := split (theta φ m).2.1 (theta φ m).2.2
    obtain ⟨j, h⟩ := (body _ pos.le _).2 ⟨χ, theta _ m, rfl⟩
    exact (eventually_ge_atTop j).mono fun k l => ⟨χ, rfl, fun G => (h G).trans (H.body_mono pos.le l G)⟩
  have poly := ((show IsPolytope (Toric.lin (a • ψ)) from isPolytope_iff.2 ⟨{a • ψ}, by simp, by simp⟩).sup (H.isPolytope pos.le k)).add (H.isPolytope q.le k)
  rw [vols poly, vols (H.isPolytope (pos.add q).le k)]
  refine Ground.volume_mono 𝓢 e (poly.comp _) ((H.isPolytope (pos.add q).le k).comp _) (fun _ => add_nonneg (le_sup_of_le_right (H.body_nonneg pos.le k _)) (H.body_nonneg q.le k _))
    (fun _ => H.body_nonneg (pos.add q).le k _) (le.mono fun c ⟨φ, m, l⟩ => ?_)
  obtain ⟨χ, rfl, h⟩ := all φ m
  rw [H.body_add]
  refine add_le_add (sup_le (le_trans ?_ (h _)) le_rfl) le_rfl
  refine (Val.map_rat ((-c.1.val).comp E.subtype.toAddMonoidHom) a ψ).trans_le ((mul_le_mul_of_nonneg_left (neg_le_neg (a := c.1.G χ.1.val) (b := c.1.G ψ.1.val) ?_) (Rat.cast_pos.2 z).le).trans
    (Val.map_rat ((-c.1.val).comp E.subtype.toAddMonoidHom) a χ).ge)
  exact le_of_add_le_add_left ((map_add c.1.G φ₀ _).ge.trans (l.trans (map_add c.1.G φ₀ _).le))

end FormsAsCovers.Blur.True
