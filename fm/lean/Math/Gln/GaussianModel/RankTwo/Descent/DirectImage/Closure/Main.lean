import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.ApproximateIsomorphism
import Gln.GaussianModel.RankTwo.Descent.DirectImage.ModelSpecialisation
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Main
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.CostBound

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Image Surf
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F K : Coeff S} {d : ℝ}

theorem Image.HasCostSectionBound.exists_imitation {σ : F.Hom K} {Q} (h : HasCostSectionBound S K.f d Q) (q : (family S K.f).Over Q)
    (near : ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, ∃ X, Imitable σ X ∧ Sys.Covers K.surf.V.const δ X (Q n) ∧ Sys.Covers K.surf.V.const δ (Q n) X) :
    ∃ Z, (family S F.f).Rational Z ∧ ∑ i, (family S F.f).deg Z i ≤ 2 * d ∧ (family S K.f).Rational (fun n => Fun.sys σ.emb.toPoint (Z n)) ∧
      (family S K.f).Covers (fun n => Fun.sys σ.emb.toPoint (Z n)) Q := by
  choose B T κ o g few using fun m : ℕ => h.exists_grows (z := m + 1) q (by simp)
  obtain ⟨δ, pos, lim, near⟩ := exists_slow_pos near
  have : ∀ᶠ n in hyperfilter ℕ, ∃ Z : Sys (Fun F.k), Z.Over F.surf.V.const F.surf.V.field ∧ Sys.Covers K.surf.V.const (δ n + δ n) (Fun.sys σ.emb.toPoint Z) (Q n) ∧
      ∀ m ∈ Finset.range n, ∀ Λ ∈ Finset.range n, (T m n).Over S.const ⊤ → ((S.toMap K.f).sys (T m n) * Fun.sys σ.emb.toPoint Z).hull K.surf.V.const (Λ * κ m n) / κ m n ≤
        ((S.toMap K.f).sys (T m n) * Q n).hull K.surf.V.const (Λ * κ m n) / κ m n + δ n * (Λ + 1) := by
    filter_upwards [near] with n ⟨X, ⟨Z, z, c, t⟩, a, b⟩
    refine (z.and <| ((c _ (pos n)).mono fun _ c => c.trans a).and ?_).exists.imp' Z fun _ => id
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    intro m _ Λ _ o
    have p := (g m).unit_pos n
    refine ((t _ o _ (by positivity)).div_const _).eventually_le_const ?_
    grw [(b.mul_left ((S.toMap K.f).over_sys o)).hull_le (by positivity), add_div, ← mul_assoc, mul_div_cancel_right₀ _ p.ne']
    linarith [pos n]
  obtain ⟨Z, z⟩ := this.choice
  let E := (S.surf.along σ.emb σ.comm).toChange.family
  have e : E.sys Z = fun n => Fun.sys σ.emb.toPoint (Z n) := funext fun _ => IsChange.toChange_sys ..
  have oZ : (family S F.f).Over Z := z.mono fun _ => And.left
  have up := e ▸ E.over oZ
  obtain ⟨r, deg⟩ := deg_le_of_grows (d := d) up g fun m Λ l => by
    have t := (g m).box.even.over
    have p := (g m).unit_pos
    refine (hullIn_mono (t.mul up) p l (Nat.le_ceil Λ)).trans <| le_trans ?_ (few m ⌈Λ⌉₊ (by positivity))
    refine (le_of_tendsto_of_tendsto (tendsto_hullIn (t.mul up) p (by positivity))
      ((tendsto_hullIn (Λ := ⌈Λ⌉₊) (t.mul q) p (by positivity)).add (lim.mul_const (⌈Λ⌉₊ + 1 : ℝ))) ?_).trans (by simp)
    filter_upwards [z, o m, Nat.hyperfilter_le_atTop (eventually_gt_atTop (max m ⌈Λ⌉₊))] with n z o (l : _ < n)
    exact z.2.2 m (Finset.mem_range.2 (by omega)) _ (Finset.mem_range.2 (by omega)) o
  exact ⟨Z, (E.rational_iff oZ).1 (e ▸ r), by rwa [← e, E.deg oZ] at deg, r, fun ε p => by
    filter_upwards [z, lim.eventually_le_const (half_pos p)] with n z l using z.2.1.mono (by linarith)⟩

theorem DegreeOneModuleWithFarModel.exists_model (h : HasDiagonals S) {v} (W : DegreeOneModuleWithFarModel F v) :
    ∃ X α, W.M.IsModel 1 X ∧ Surf.Nef α ∧ α.1 0 + α.1 1 ≤ 2 ∧ W.K.surf.proj (W.K.surf.V.family.cls X) ≼ W.far.cl α := by
  obtain ⟨X, m, Q, q, cost, c, lin⟩ := Image.exists_model h zero_le_one W.degree ⟨_, W.generates⟩ (supplies_labelled _ W.K.f W.imitation.source)
  obtain ⟨Z, z, deg, r, c'⟩ := cost.exists_imitation (σ := W.far) q fun δ p => by
    filter_upwards [q, Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (u := min δ 1 / 12) (by positivity))] with n q (l : _ ≤ _)
    obtain ⟨R, J, ε, U, N, A, j, good, small, k, oN, oA, e⟩ := lin n
    rw [div_eq_mul_one_div] at small
    obtain ⟨X, i, a, b⟩ := exists_imitable W.imitation j good k oN oA e q.pos (by nlinarith [q.pos]) (min_le_right δ 1)
    exact ⟨X, i, a.mono (min_le_left ..), b.mono (min_le_left ..)⟩
  exact ⟨X, F.surf.proj ((family S F.f).cls Z), m _, nef_proj (.cls Z), by simpa [degree_cls z] using deg,
    ((S.surf.along _ W.far.comm).cl_proj z).symm ▸ proj_mono ((c'.trans c).cls_le r (m W.M).rational)⟩

end RankTwoForms.Descent
