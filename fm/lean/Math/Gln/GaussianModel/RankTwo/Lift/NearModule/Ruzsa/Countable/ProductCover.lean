import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.DegreeAdditivity
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.Boxes
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Cover

namespace RankTwoForms.GenericSurface
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Varieties TopologicalSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {z : ℝ}

private theorem small_of_mem {k : SubField Ω} {𝒴 : Submonoid (Sys Ω)} {A} (m : Maass.sys ⊤ A ∈ 𝒴) (y : (Maass.sys ⊤ A).Over k ⊤) :
    Jets.Cover.field k 𝒴 A := by
  obtain ⟨-, -, pos⟩ := Sys.over_sys.1 y
  obtain ⟨S, s, o⟩ := exists_on A
  refine fun ε p => ⟨_, m, y, _, div_pos p pos, S, s, fun Λ N B h le => ?_⟩
  have c : k (Maass.sys N B).source := by simpa using h.const
  have e₁ := Sys.rank_mul_hull c h.nonneg
  have e₂ := Sys.rank_mul_hull (Sys.source_mem_mul y.source c) h.nonneg
  conv_rhs at e₂ => rw [sys_mul (by sites) o h.source h.kernel]
  simp only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_mul, Sys.rank_sys] at e₁ e₂
  rw [mul_comm] at le
  have := exc_nonneg N B
  dsimp only [Jets.Cover.defect]
  grw [pow_unit, pow_unit, ← e₁, ← e₂, le]
  exact le_of_eq (by field_simp; ring)

theorem exists_covering_members : ∃ m : ℕ → Member, ∀ X : Sys Ω, X.Over S.const ⊤ → ∀ ε > 0, ∃ s, Sys.Covers S.const ε (S.prod (.map m s)) X := by
  have : SecondCountableTopology Member := secondCountableTopology_induced ..
  obtain ⟨m, d⟩ := exists_dense_seq Member
  let 𝒴 : Submonoid (Sys Ω) :=
    { carrier := .range fun s => S.prod (.map m s)
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, by simp⟩ }
  have all : ⊤ ≤ Jets.Cover.field S.const 𝒴 := S.generate ▸ SubField.adjoin_le.2 ⟨fun _ _ _ => Jets.Cover.Small.const, fun u =>
    d.induction_on u (((Jets.Cover.field _ 𝒴).closed _).preimage S.continuous_member) fun n => small_of_mem ⟨{n}, by simp [Members.sys]⟩ (S.over_sys _)⟩
  refine ⟨m, fun X x ε e => ?_⟩
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := Jets.Cover.exists_covers S.rich (x.mono le_rfl all) e
  exact ⟨s, h⟩

theorem exists_tendsto_pads (p : 0 < z) : ∃ P : ℕ → Sys Ω × ℝ, Tendsto P (hyperfilter ℕ) (S.variety.pads z) := by
  obtain ⟨m, cover⟩ := S.exists_covering_members
  obtain ⟨B, b⟩ := S.variety.family.exists_box (a := 1) (by simp)
  have w (s) := S.variety.modest (S.over_prod (.map m s))
  obtain ⟨T, κ, t, -, fits⟩ := exists_fits w b fun _ => p
  refine ⟨fun n => (T n, κ n), fun _ h => ?_⟩
  obtain ⟨X, x, h⟩ := S.variety.exists_fits_pads h
  refine h t b fun ε e => ?_
  obtain ⟨s, c⟩ := cover X x (ε ^ 2 / 4) (by positivity)
  refine (fits s _ (half_pos e)).mono fun k few => ?_
  have o {Y} (y : S.variety.family.Modest Y) := (t.box.even.over.mul y.over).mul (b.even.over.pow k)
  suffices _ ≤ S.variety.family.hullIn (T * (fun _ => S.prod (.map m s)) * B ^ k) κ (k ^ 2 / (ε / 2)) + ε / 2 * k ^ 2 from le_trans this (by linarith)
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (o (S.variety.modest x)) t.unit_pos (by positivity))
    ((tendsto_hullIn (o (w s)) t.unit_pos (by positivity)).add_const _) ?_
  filter_upwards [t.box.even.over.mul (b.even.over.pow k)] with n o
  have := t.unit_pos n
  simp only [Pi.mul_apply, mul_right_comm (T n) _ ((B ^ k) n), mul_comm (T n * (B ^ k) n)] at o ⊢
  have le : k ^ 2 / ε * κ n ≤ k ^ 2 / (ε / 2) * κ n := by gcongr; linarith
  rw [div_add' _ _ _ this.ne']
  gcongr
  refine (Sys.hull_mono (by positivity) le).trans ((c _ o _ (by positivity)).trans_eq ?_)
  congr 1; field_simp; ring

theorem exists_pad_list : ∃ P : ℕ → Sys Ω, (∀ n, (P n).Over S.const ⊤) ∧ ∀ z > 0, ∀ t, ∀ ε > 0, ∃ n κ, Descent.IsPad S t z ε (P n) κ := by
  classical
  choose! P late using fun z => S.exists_tendsto_pads (z := z)
  obtain ⟨f, onto⟩ := exists_surjective_nat (ℚ × ℕ)
  refine ⟨fun n => letI X := (P (f n).1 (f n).2).1; if X.Over S.const ⊤ then X else 1, fun n => by dsimp only; split <;> simp [*], fun z p t ε e => ?_⟩
  obtain ⟨δ, d, d1, le⟩ : ∃ δ > 0, δ ≤ 1 ∧ 3 * δ ≤ ε := ⟨min 1 (ε / 3), by positivity, by grind⟩
  have near : ∀ᶠ y in 𝓝 z, 0 < y ∧ |y - z| ≤ δ ∧ ∀ q ∈ t, (1 - (y / z) ^ 2) * S.hull q.1 (fun _ => z) q.2 < δ :=
    (eventually_gt_nhds p).and (.and (Metric.closedBall_mem_nhds z d) ((eventually_all_finset _).2 fun q _ =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [p.ne'])))
  obtain ⟨a, l, sub⟩ := exists_Ioc_subset_of_mem_nhds near (exists_lt z)
  obtain ⟨y, l, lt⟩ := exists_rat_btwn l
  obtain ⟨y0, near, small⟩ := sub ⟨l, lt.le⟩
  obtain ⟨k, h, o, -⟩ := ((late y y0).eventually ((S.variety.pads_isPad t y d).and (S.variety.pads_over y))).exists
  obtain ⟨n, eq⟩ := onto (y, k)
  refine ⟨n, (P y k).2, ?_⟩
  simp only [eq, show (P y k).1.Over S.const ⊤ from o, ite_true]
  refine ⟨h.box.imp fun B b => ⟨(Descent.Rectangles.isBox_shift b.1 (fun _ => near) d1).mono le le, b.2⟩, h.pos, fun q m x l => ?_⟩
  have lower : S.hull .. ≤ S.hull .. := Descent.Image.hull_mono S.variety x y0 lt.le l
  have upper : S.hull q.1 (fun _ => z) q.2 ≤ (z / y) ^ 2 * S.hull q.1 (fun _ => y) q.2 := by
    simpa [sub_div, div_self y0.ne'] using Descent.Image.hull_add_le S.variety x y0 (sub_pos.2 lt) l
  rw [← inv_mul_le_iff₀ (by positivity), ← inv_pow, inv_div] at upper
  have := abs_le.1 (h.hull q m x l)
  simp only [variety_hull, variety_const] at this
  rw [abs_le]; constructor <;> linarith [small q m]

end RankTwoForms.GenericSurface
