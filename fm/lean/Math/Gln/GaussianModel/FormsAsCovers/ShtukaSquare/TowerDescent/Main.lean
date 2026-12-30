import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Division
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.MonomialSums
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LargerTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.AmbientStages

namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology
open QuaternionForms hiding red ulim
open Grand.Volume (vol ofMap single)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {γ : ℕ → V} {Q : Val (Exponent n) → ℝ}

variable (𝓖) in
def IsInterior (γ : ℕ → V) : Prop :=
  ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < vol 𝓖.numbers Q ∧ (∀ ψ ∈ points Q, ψ.val ∈ V) ∧ ∀ᶠ i in late, ∀ ψ ∈ points Q, (γ i).1 + ψ.val ∈ thetas n

variable (𝓖) in
theorem exists_interior : ∃ φ₀ ∈ thetas n, ∃ T : Set (Grand.Test (Fin n) ℝ), T.Countable ∧ ∀ V : Submodule ℚ (Grand.Test (Fin n) ℝ), T ⊆ V →
    ∀ γ : ℕ → V, (∀ i, ∃ φ ∈ thetas n, (γ i).1 = (2⁻¹ : ℚ) • φ₀ + (2⁻¹ : ℚ) • φ) → IsInterior 𝓖 γ := by
  obtain ⟨φ₀, theta, zero, mass, Φ, o, all, big⟩ := Blur.Volume.exists_big 𝓖
  refine ⟨φ₀, ⟨theta, zero, mass⟩, _, Φ.countable_toSet.image Exponent.val, fun V sub γ h => ?_⟩
  have le : ∀ ψ ∈ Φ, ∀ G : Val _, G ψ ≤ Φ.sup' ⟨0, o⟩ G := fun ψ m G => Finset.le_sup' G m
  have top (G : Val _) : ∃ ψ ∈ Φ, G ψ = Φ.sup' ⟨0, o⟩ G := (Finset.exists_mem_eq_sup' _ G).imp fun _ h => ⟨h.1, h.2.symm⟩
  have q := isPolytope_iff.2 ⟨Φ, le, top⟩
  have inside := (Toric.points_eq le top).trans_subset <| convexHull_min (t := {ψ : Exponent n | ψ.val ∈ V ∧ φ₀ + ψ.val ∈ thetas n})
    (fun ψ m => ⟨sub ⟨ψ, m, rfl⟩, show φ₀ + ψ.val ∈ thetas n from ⟨all ψ m, by simp [zero, ψ.apply_zero],
      by simp [MeasureTheory.integral_add φ₀.integrable ψ.val.integrable, mass, ψ.integral_eq]⟩⟩)
    ((V.convex.inter (convex_thetas.translate_preimage_right φ₀)).linear_preimage Exponent.incl.toAddMonoidHom.toRatLinearMap)
  have p : (0 : ℚ) < 2⁻¹ := by simp
  refine ⟨_, q.ratCast_smul p.le, smul_nonneg (Rat.cast_nonneg.2 p.le) fun G => (map_zero G).ge.trans (le 0 o G),
    (mul_pos (by positivity) big).trans_eq (Powers.Vol.vol_smul _ q _).symm, ?_⟩
  rw [Grand.Volume.points_smul p]
  have val (ψ : Exponent n) : ((2⁻¹ : ℚ) • ψ).val = (2⁻¹ : ℚ) • ψ.val := map_rat_smul Exponent.incl.toAddMonoidHom _ ψ
  refine ⟨Set.forall_mem_image.2 fun ψ m => (val ψ).symm ▸ V.smul_mem _ (inside m).1, .of_forall fun i => Set.forall_mem_image.2 fun ψ m => ?_⟩
  obtain ⟨φ, k, e⟩ := h i
  rw [e, val, add_right_comm, ← smul_add]; exact convex_thetas (inside m).2 k p.le p.le (by norm_num)

variable [NeZero (2 * frank n - 2)]

namespace HodgeModel
open HodgeSquare (theta)
variable (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) (gen : Powers.Generates (Op (ground 𝓖).k.lin) A) {a : ℚ}

def Passes (a : ℚ) (b : (Unit → ℚ) × ℕ) (v : V) (s : Op (Sht (matrices L) n)) : Prop := ∀ᶠ i in late,
  excess (Op (ground 𝓖).k.lin) (M.X.tower.κ i) (tens {M.x (a • v) * emb _ M.X.F s} (M.X.tower.pad b.1 i)) (od '' M.X.tower.pad ((fun _ => a) + b.1) i) ≤ 1 / (b.2 + 1)

theorem mem_of_passes {s : ℕ → Op (Sht (matrices L) n)} (h : ∀ b, ∀ᶠ m in late, M.Passes a b (γ m) (s m)) :
    theta M γ a * UltraPower.map late (emb _ M.X.F) (.mk late s) ∈ M.X.tower.𝒜 (real fun _ => a) := by
  rw [UltraPower.map_mk, theta, AddChar.coe_mk, ← map_mul]
  refine M.X.tower.mem_of_rat fun t _ => M.X.tower.mk_im_le fun ε p => ?_
  obtain ⟨k, l⟩ := exists_nat_one_div_lt p
  simp only [approx_add, approx_rat, Pi.mul_apply, show ∀ i, approx (fun _ : Unit => (a : ℝ)) i = fun _ => a from approx_rat _]
  exact (h (t, k)).mono fun m h => h.mono fun i h => h.trans l.le

omit [NeZero (2 * frank n - 2)] in
theorem countable_tower_scalars (a) : (M.X.tower.scalars a).Countable := by
  obtain ⟨_, _, _, _, i, H, -, val, Θ, _, _, B, _, _, -, -, -, -, e, -⟩ := M.made
  have := M.countable
  have := Function.Injective.countable (f := i) fun a b h => Subtype.ext (Exponent.ext (by rw [← val, ← val, h]))
  rw [e]; exact (Set.to_countable _).image _

include gen

set_option maxHeartbeats 600000 in
theorem eventually_passes (mem : ∀ i, (γ i).1 ∈ thetas n) (sub : ∀ ψ ∈ points Q, ψ.val ∈ V) (all : ∀ᶠ i in late, ∀ ψ ∈ points Q, (γ i).1 + ψ.val ∈ thetas n) (p : 0 < a) (b) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ Ψ : Finset (Exponent n), ↑Ψ ⊆ a • points Q → ∀ᶠ m in late, ∀ s, 𝓖.factor.IsSum δ Ψ m s → M.Passes a b (γ m) s := by
  classical
  obtain ⟨P, wide, narrow⟩ := M.wide
  obtain ⟨δ, z, h⟩ := wide.exists_narrow (a := fun _ => a) M.countable_tower_scalars (fun _ => p) b.1 (Nat.one_div_pos_of_nat (n := b.2))
  obtain ⟨η, z, narrow⟩ := narrow δ z
  filter_upwards [Ioc_mem_nhdsGT (half_pos z)] with δ small Ψ le
  filter_upwards [narrow (Ψ.subtype _), all] with m narrow all s ⟨R, ⟨X, T, row, le', o, l⟩, g, span⟩
  refine h _ (narrow R ((((ground 𝓖).fibre 𝓖).tinySet_op (j := ()) z.le ⟨X, T, row, le', o, l.trans small.2⟩).subset fun r m =>
      .inr ⟨r, m, by simp [Powers.Compositum.op, Ground.fibre]⟩))
    ((fun ψ : {ψ : Exponent n // ψ.val ∈ V} => M.x (a • γ m + ⟨_, ψ.2⟩)) '' Ψ.subtype fun ψ : Exponent n => ψ.val ∈ V) (Set.image_subset_iff.2 fun ψ i => ?_) (Set.toFinite _) _
    ((M.scalars p.le).ge ⟨_, ⟨γ m, mem m, rfl⟩, rfl⟩) _ (fun ε p => ⟨_, (M.isRatio gen s p).exists.choose_spec⟩) g ?_
  · obtain ⟨χ, i, e⟩ := le (Finset.mem_subtype.1 i)
    refine (M.scalars p.le).ge ⟨_, ⟨γ m + ⟨_, sub χ i⟩, all χ i, rfl⟩, congrArg _ ((smul_add ..).trans (congrArg _ (Subtype.ext ?_)))⟩
    exact (map_rat_smul Exponent.incl.toAddMonoidHom a χ).symm.trans (congrArg Exponent.val e)
  rw [← map_smul]
  refine Submodule.span_induction (p := fun s _ => M.x (a • γ m) * emb _ M.X.F s ∈ Submodule.span _ _) ?_ (by simp only [map_zero, mul_zero, Submodule.zero_mem])
    (fun _ _ _ _ x y => by rw [map_add, mul_add]; exact Submodule.add_mem _ x y) (fun c s _ k => ?_) span
  · rintro _ ⟨_, ⟨_, ⟨ψ, i, rfl⟩, rfl⟩, _, ⟨r, j, rfl⟩, rfl⟩
    have v : ψ.val ∈ V := by
      obtain ⟨χ, k, rfl⟩ := le i
      exact Set.mem_of_eq_of_mem (map_rat_smul Exponent.incl.toAddMonoidHom a χ) (V.smul_mem a (sub χ k))
    replace i : ⟨ψ, v⟩ ∈ Ψ.subtype (·.val ∈ V) := Finset.mem_subtype.2 i
    refine Submodule.subset_span ⟨_, ⟨_, i, rfl⟩, _, mul_mem_tens ⟨_, i, rfl⟩ ⟨r, j, rfl⟩, ?_⟩
    simp only [map_mul, (M.scalar _).ev_eq, ← mul_assoc, ← M.x.map_add_eq_mul, add_neg_cancel_right, map_ev, map_oddEmbedding]
  obtain ⟨c', e⟩ := (Grand.Volume.const_iff (ground 𝓖).k).1 ((ground 𝓖).const ((Grand.Volume.const_iff (Sht.consts (matrices L) n)).2 ⟨c.unop, rfl⟩))
  refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (MulOpposite.op c') k)
  change _ * emb _ M.X.F (s * emb _ _ c.unop) = _ * emb _ M.X.F c'
  rw [← M.adjoins.tower, e, map_mul, mul_assoc]

set_option maxHeartbeats 400000 in
theorem below_mem (mem : ∀ i, (γ i).1 ∈ thetas n) (q : IsPolytope Q) (z : 0 ≤ Q) (big : 0 < vol 𝓖.numbers Q) (sub : ∀ ψ ∈ points Q, ψ.val ∈ V)
    (all : ∀ᶠ i in late, ∀ ψ ∈ points Q, (γ i).1 + ψ.val ∈ thetas n) (p : 0 < a) {c} (below : (𝓖.isUnits.monos 𝓖.stable).Below (single c) (points ((a : ℝ) • Q))) :
    theta M γ a * UltraPower.map late (emb _ M.X.F) (.mk late c) ∈ M.X.tower.𝒜 (real fun _ => a) := by
  have pass {a} := M.eventually_passes gen (a := a) mem sub all
  have dim : 𝓖.factor.d ≠ 0 := show 2 * frank n ≠ 0 by have := NeZero.ne (2 * frank n - 2); omega
  replace big : 0 < vol 𝓖.numbers ((a : ℝ) • Q) := by rw [Powers.Vol.vol_smul _ q]; exact mul_pos (pow_pos (Rat.cast_pos.2 p) _) big
  refine M.X.tower.mul_mem_sections_of_countable_tests (emb (Op (Sht (matrices L) n)) M.X.F) (θ := fun t => theta M γ t) (fun _ => isScalar_mk (.of_forall fun _ => M.scalar _))
    (P := fun a b m => M.Passes a b (γ m)) (fun _ _ h => M.mem_of_passes h) (u := fun m => ofMap (𝓖.u 0 m).rep.1) (fun m => (Units.isUnit _).map ofMap) fun S fin => ?_
  obtain ⟨δ, δ0 : 0 < δ, h⟩ := (eventually_mem_nhdsWithin.and (fin.eventually_all.2 fun b _ =>
    (pass b.1.2 b.2).and ((pass p b.2).and (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := b.2.2)))))).exists
  obtain ⟨Ψ, le, sum⟩ := 𝓖.factor.exists_sum (c := c) (Q := (a : ℝ) • Q) dim (q.ratCast_smul p.le) (smul_nonneg (Rat.cast_nonneg.2 p.le) z) big below δ0
  filter_upwards [sum, fin.eventually_all.2 fun j l => ((h j l).1 {0} (by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact Set.zero_mem_smul_set fun G => (map_zero G).trans_le (z G))).and
    ((h j l).2.1 Ψ (le.trans (Grand.Volume.points_smul p Q).le))] with m sum k
  obtain ⟨σ, β, unit, one, slight, sum, near⟩ := sum
  exact ⟨σ, β, fun j l => ⟨unit, (k j l).1 _ (one.isSum m), (k j l).1 _ (slight.isSum m), (k j l).2 _ sum, near.trans (h j l).2.2.2⟩⟩

end HodgeModel

namespace HodgeSquare
variable {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M) (mem : ∀ i, (γ i).1 ∈ thetas n)

instance squareConsts : Consts (Op (ground 𝓖).k.lin) (S.square mem).F := S.consts

set_option maxHeartbeats 1600000 in
theorem facts (gen : Powers.Generates (Op (ground 𝓖).k.lin) A) (big : IsInterior 𝓖 γ) : Skoda.Facts (S.square mem) 𝓖 (Op (ground 𝓖).k.lin) := by
  have const (c : ℕ → Op (ground 𝓖).k.lin) : UltraPower.mk late (Place.coeff S.F c) ∈ S.tower.𝒜 0 ⊓ S.pair.poly.toAddSubgroup := Set.mem_of_eq_of_mem (emb_mk c).symm (S.const_mem _)
  have root {k : ℕ} (z : k ≠ 0) : (S.square mem).root k = S.flow ⟨k, by positivity⟩ := dite_eq_right z
  refine ⟨S.serves, NeZero.ne (2 * frank n - 2), fun c => ⟨(map_zero deg).symm ▸ (const c).1, (const c).2⟩, fun z c => ?_, fun {k} z D => ?_,
    fun l => Skoda.hasStages (F := S.F) (S.tower.fg_Γ _) (fun c ξ m => by simpa only [zero_add] using! (const c).1 _ ξ m) l, fun {ι _ g p t ξ} _ m e z => ?_,
    fun {ι _ x D t} _ m => ?_, fun {a} m => ?_, ?_⟩
  · rw [root z]; exact ⟨_, ((S.flow_above _).1.const.choose_spec c).symm⟩
  · have one (t : ℝ) : UltraPower.map late (M.root ⟨k, by positivity⟩) (theta M γ t) = theta M γ ((k : ℝ)⁻¹ * t) := by
      simp only [theta, AddChar.coe_mk, UltraPower.map_mk]
      refine congrArg _ (funext fun i => (M.root_x ..).trans (congrArg _ ((smul_smul ..).trans (congrArg (· • γ i) ((congrFun (approx_smul (k : ℚ)⁻¹ (fun _ => t) i) ()).symm.trans ?_)))))
      congr 1; ext; simp [Rat.smul_def]
    have comm {j : M.X.F →ₒ S.F} {c} (e : ∀ s, S.flow c (j s) = j (M.root c s)) (s) :
        UltraPower.map late (S.flow c) (UltraPower.map late j s) = UltraPower.map late j (UltraPower.map late (M.root c) s) := by
      obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
      simp only [UltraPower.map_mk]; exact congrArg _ (funext fun i => e (s i))
    rw [root z]
    exact (map_mul ..).trans (congrArg₂ (· * ·) ((comm (S.flow_y _) _).trans (congrArg _ (one D.1))) ((comm (S.flow_x _) _).trans (congrArg _ (one D.2))))
  · obtain ⟨b, sample, m, e⟩ := S.tower.kernel_samples (g := g) (p := p) (D := fun _ => deg (t, t)) m e z
    exact ⟨b, fun j => ⟨m j, S.poly_of_sample (sample j)⟩, e⟩
  · exact S.tower.tendsto_len (x := x) (a := deg D + deg (t, t)) (t := fun _ => deg (t, t)) (by rw [add_sub_cancel_right]; exact fun j i => (m j i).1)
  · obtain ⟨c, rfl⟩ := (Grand.Volume.const_iff (ground 𝓖).k).1 ((ground 𝓖).const m)
    have e := ((S.fixed_eq _).trans (M.adjoins.tower c)).symm
    exact ⟨⟨c, (S.isSquare.y_emb c).symm.trans (congrArg S.y e)⟩, c, (S.isSquare.x_emb c).symm.trans (congrArg S.x e)⟩
  obtain ⟨Q, q, z, big, sub, all⟩ := big
  refine ⟨Q, q, z, big, fun t p c below => S.mem_sec₁ mem (Set.mem_of_eq_of_mem ?_ (M.below_mem gen mem q z big sub all p below))⟩
  exact congrArg (theta M γ t * ·) ((congrArg (UltraPower.mk late) (funext fun i => S.fixed_eq (c i))).trans (UltraPower.map_mk ..).symm)

end HodgeSquare
end FormsAsCovers.Blur.True
