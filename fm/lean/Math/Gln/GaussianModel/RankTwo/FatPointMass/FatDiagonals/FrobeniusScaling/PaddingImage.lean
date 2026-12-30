import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.NegligibleLayers

noncomputable section
namespace RankTwoForms.Diagonals.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

theorem absorbed_of_fits {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {B T κ} (f : 𝓕.Fits B T κ)
    (b : 𝓕.Box B 1) (t : 𝓕.Over T) (p : ∀ n, 0 < κ n) (h : ∀ m : ℕ, 𝓕.hullIn (T * B ^ m) κ (m ^ 2) = m ^ 2) : 𝓕.Absorbed T κ := fun ε e => by
  obtain ⟨δ, d0, d⟩ := exists_between (lt_min e one_half_pos)
  rw [lt_min_iff] at d
  obtain ⟨m, f, m0⟩ := ((f δ d0).and (eventually_gt_atTop 0)).exists
  have o := t.mul (b.even.over.pow m)
  have z : (0 : ℝ) < m ^ 2 := by positivity
  have l := hullIn_mono (Λ := 2 * m ^ 2) (Λ' := m ^ 2 / δ) o p (by positivity) ((le_div_iff₀ d0).2 (by nlinarith [d.2]))
  filter_upwards [Stable.box_pow b m ε e, ((tendsto_hullIn (Λ := 2 * m ^ 2) o p (by positivity)).sub (tendsto_hullIn o p z.le)).eventually_le_const
    (u := ε * m ^ 2) (by nlinarith [h m, d.1])] with n ⟨V, v, eq⟩ k
  refine ⟨V, _, by simpa using m0, v, ?_⟩
  rw [← sub_div, div_le_iff₀ (p n), sub_le_iff_le_add'] at k
  rw [eq]
  simpa [mul_assoc, mul_comm (κ n)] using k

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {m : Member} {s Λ : ℝ} {a : Fin 2 → ℝ}

theorem tilt_layer (t : Multiset Member) {ν ν' : ℝ} (p : 0 ≤ ν) (q : 0 ≤ ν') (l : 0 ≤ Λ) (i) :
    (S.height i).tilt ((S.act m).sysMap (layerOf S.const (S.prod t) ν ν')) Λ ≤
      m.scale i * (Member.weight t * (S.prod t).rank / (layerOf S.const (S.prod t) ν ν').rank) := by
  have f : S.Formula (S.prod t).kernel := (S.spanning.alg t).formula
  have c {ν} (p : 0 ≤ ν) := (isMinimiser (S.over_prod t).source p (S.prod t).kernel).mem
  obtain ⟨top, -, b, e⟩ := Height.exactly_sys.1 ((S.prod t).sys_source ▸ S.exactly_prod t i)
  have r : (S.prod t).rank = 1 - rk (S.prod t).kernel := by simp [Sys.rank, top, exc]
  have n {ν} (p : 0 ≤ ν) := (S.height i).neutral (c p)
  have g := S.Formula.inf (S.formula_const (c p)) (Class.sup _ f (S.formula_const (c q)))
  rw [layerOf, SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial, ← Hom.map_inf, Emb.excess_hom_eq, Sys.rank_sys, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((tiltHt_le_ht l (S.bdl_height_emb_of_formula (S.formula_act m g) i)).trans ?_) (exc_nonneg ..)
  rw [S.height_act g, PHom.map_inf _ trivial trivial, PHom.map_sup _ trivial trivial, inf_comm]
  have := m.pos i
  grw [ht_inf_neutral (Bdl.sup b (n q).1) (n p), ht_sup_neutral b (n q), e, ← r]
  have := (S.prod t).rank_nonneg
  grw [Member.degree_le_total, Member.total_le_weight]

abbrev scaled (p : 0 < s) : Varieties (fun _ : ℕ => Ω) (Fin 2) := { S.variety.family with unit _ := s, unit_pos _ := p }

variable (p : 0 < s) (d : ∀ i, m.scale i = s)
include d

theorem exists_box (a0 : ∀ i, 0 ≤ a i) : ∃ V, S.variety.family.Box V a ∧ (scaled S p).Box ((S.act m).sysMap.compLeft ℕ V) a := by
  let u (i) (n : ℕ) : Member := ⟨1, fun j => .real (((if j = i then a i else 0) + 1 / (n + 1)) / (n + 1))⟩
  have h {m : Member} {s} (p : 0 < s) (d : ∀ i, m.scale i = s) := S.box_members (𝓕 := scaled S p) (a := a) (m := (u · · * m)) (fun _ => rfl)
    (fun _ => (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop) fun i j => by
      refine (add_zero (ite (j = i) (a i) 0) ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).const_add _).congr fun n => ?_
      rw [Member.mul_scale, d, Member.scale, Leg.coe_real (by have := a0 i; positivity)]; push_cast; field_simp
  exact ⟨_, h (m := 1) one_pos Member.one_scale, by simpa [MonoidHom.compLeft, Function.comp_def] using h p d⟩

include p in
theorem hull_act {X : Sys Ω} (x : X.Over S.const ⊤) (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    S.hull ((S.act m).sysMap X) (fun i => s * a i) (s ^ 2 * Λ) = s ^ 2 * S.hull X a Λ := by
  obtain ⟨B, b, b'⟩ := exists_box S p d (a := 1) (by simp)
  obtain ⟨V, v, v'⟩ := exists_box S p d fun i => (a0 i).le
  have y := S.variety.modest x
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := fun j : Option ℕ => j.elim V fun j => V * ((fun _ => X) * B ^ j))
    (Option.rec v.even.over fun j => v.even.over.mul (y.over.mul (b.even.over.pow j)))
  have t : S.variety.family.IsPad (L.O * V) L.κ a := L.isPad (j := none) v a0
  have f := y.fits t b fun j => mul_assoc L.O .. ▸ L.absorbed (some j)
  set φ := (S.act m).sysMap.compLeft ℕ
  have o {Z} (z : S.variety.family.Over Z) : (scaled S p).Over (φ Z) := z.mono fun _ => S.over_act.2
  have e (Z κ Λ) : (scaled S p).hullIn (φ Z) κ Λ = S.variety.family.hullIn Z κ Λ := congrArg (limUnder _) (funext fun _ => congrArg (· / _) S.hull_act)
  have r := (o L.box.even.over).rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e =>
    (o L.box.even.over).tilt_le Λ.cast_nonneg <| ((L.small ε e).and L.box.even.over).mono fun n ⟨h, z⟩ => by
      have k := tilt_layer S (m := m) (Λ := Λ * s) (L.s n) (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le (by positivity) i
      rw [← show L.O n = layerOf S.const _ _ _ from L.eq n, d] at k
      exact k.trans (by grw [(div_le_iff₀ z.pos).2 h.2]; simp [mul_comm])
  have box : (scaled S p).Box (φ (L.O * V)) a := by
    simpa using ((r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)).box (i := 0) (by simp)).mul v'
  have fits {Z} (f : S.variety.family.Fits B Z L.κ) : (scaled S p).Fits (φ B) (φ Z) L.κ := by simpa only [Fits, ← map_pow, ← map_mul, e] using f
  have t' : (scaled S p).IsPad (φ (L.O * V)) L.κ a := ⟨a0, L.pos, box, (e ..).trans t.full,
    absorbed_of_fits (fits (f.of_mul b.even.over t.box.even.over y.over L.pos)) b' box.even.over L.pos fun j => by
      rw [← map_pow, ← map_mul, e, t.hullIn_box_pow b]⟩
  have h := (map_mul φ .. ▸ fits f).hullIn_eq_hullAt t' b' (o y.over) (C := y.size.choose) (by simpa [φ] using y.size.choose_spec) l
  rw [← map_mul, e, t.hullIn_eq_hullAt b f y l] at h
  simp only [hullAt, φ] at h
  simp at h
  rw [h, mul_div_cancel₀ _ (by positivity)]
  simp only [mul_comm]

end RankTwoForms.Diagonals.Scale
