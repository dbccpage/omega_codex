import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLineGenericitySample

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {ε : ℝ}

variable (F) in
def Mild (Y : Rules W) (m : α → Member) (ξ : ℝ) (z : F.Pt) : Prop :=
  ∀ᶠ i in F.𝒰, (∃ γ : IntMat, γ 1 1 ≠ 0 ∧ (z i).2 = intEmb (γ 0 1) / intEmb (γ 1 1)) ∧ ∀ a, Y.ex ((m a).problem (far (F.p i) (z i))) ≤ ξ

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} (E : F.Embeds R f)
  (p : α → Equiv.Perm Site) (m : α → Member)
include E

theorem le_test (e : 0 < ε) : ∃ ξ > 0, ∀ z, Mild F Y.toRules m ξ z → ∀ K, S.const K →
    rk (blockOf S.member p m ⊓ K) ≤ rk (blockOf (F.value Y.toRules z) p m ⊓ f (S.const.toLin K)) + ε := by
  obtain ⟨ξ, o, H⟩ := Limit.far_le Y p m (div_pos e four_pos)
  refine ⟨ξ, o, fun z mild K c => ?_⟩
  obtain ⟨β, _, q, g, N, n, d⟩ := SubField.exists_expr (R.const_eq.le c) (div_pos e four_pos)
  set K' := N.relImage _ with k
  have c' : S.const K' := Class.relImage _ (R.base_le n) (blockOf_mem (fun x : Anchor × Member => S.const_value (e := x.1.sheet) x.1.g x.2) q g)
  let V s w := (R.emb N).relImage (blockOf (fun x : Anchor × Member => Y.member (.ofPoint x.1.g s w x.1.sheet) x.2) q g)
  have v := ultralimit_natural₂ F.𝒰 (fun _ => R.emb N) (fun i => blockOf (fun x : Anchor × Member => Y.member (.ofPoint x.1.g (F.p i).leg 1 x.1.sheet) x.2) q g) Lin.Sub.relImage (by simp)
  have lim : f (S.const.toLin K') = F.limit.lim fun i => V (F.p i).leg 1 := by
    rw [(Far.embeds_iff.1 E).eq_point F.isFar_one.generic c', ← F.limit.point_ultralimit₂, v.2]
    simp [k, S.const_value, R.base_le n, R.atLegs_base _ n, Class.sigma, PartialFieldEmb.map_perm]
  have t : Tendsto (fun P => Limit.test Y p m (V P.s P.w) P) (genericLimit 1) (𝓝 (rk (blockOf S.member p m ⊓ K'))) :=
    (R.moving 1).tendsto_rk <| .inf (.sigma fun a => (Tracks.gen (none, m a)).copy (p a)) fun _ o =>
      ⟨⟨β, fun b => (q b, some (g b).1, (g b).2), N, n⟩, (dist_self _).trans_lt o, .of_forall fun _ => (dist_self _).trans_lt o⟩
  have l : Tendsto (fun i => ((F.p i).leg, 1)) F.𝒰 farLegs := tendsto_comap_iff.2 F.isFar_one.tendsto_ratio
  have : rk (blockOf S.member p m ⊓ K') - ε / 2 ≤ rk (blockOf (F.value Y.toRules z) p m ⊓ f (S.const.toLin K')) := by
    have := v.1
    rw [lim, show blockOf (F.value Y.toRules z) p m = F.limit.lim fun i => blockOf (Y.member (far (F.p i) (z i))) p m by simp [blockOf, Far.value, Far.member]]
    refine F.limit.le_rk_inf_lim ?_
    filter_upwards [mild, l.eventually (H 1), l.eventually (eventually_all.2 fun a => farLegs_ordered (m a)),
      l.eventually (eventually_bind.1 (t.eventually_const_le (sub_lt_self _ (div_pos e four_pos))))] with i ⟨⟨γ, b, e⟩, x⟩ H ord t
    obtain ⟨ζ, H, t⟩ := ((H (V (F.p i).leg 1)).and (eventually_map.1 t)).exists
    have n j : Near 0 ((m j).problem ⟨(far (F.p i) (z i)).B * ofInt γ, (F.p i).leg, 1, 0⟩) ((m j).problem (far (F.p i) (z i))) := by
      simpa [Member.problem, mul_assoc, e] using
        Near.rational (B := (m j).g * (far (F.p i) (z i)).B) (s := (m j).leg 0 * (F.p i).leg) (w := (m j).leg 1 * 1) (by simpa only [Leg.coe_mul] using! ord j) b
    have H := H _ fun j => (Y.ex_eq (n j)).trans_le (x j)
    simp only [Limit.test, blockOf, Rules.member, Y.val_eq (n _), onLine_s, onLine_w] at H t ⊢
    linarith
  have d' : dist (f (S.const.toLin K)) (f (S.const.toLin K')) = dist K K' := by
    rw [f.dist_eq, ← S.const.incl.dist_eq, S.const.incl_toLin c, S.const.incl_toLin c']
  have lip {K : Lin} [Tensor K] (X A B : K.Sub (Σ _ : α, Unit)) : |rk (X ⊓ A) - rk (X ⊓ B)| ≤ dist A B :=
    (abs_rk_sub_le ..).trans (by simpa using dist_inf_inf X A X B)
  linarith [(abs_le.1 (lip (blockOf S.member p m) K K')).2, (abs_le.1 ((lip (blockOf (F.value Y.toRules z) p m) _ _).trans_eq d')).1]

theorem rk_sup_le (e : 0 < ε) : ∃ ξ > 0, ∀ z, Mild F Y.toRules m ξ z → ∀ C, S.const C →
    rk ((Finset.univ.sup fun a => perm (p a) (F.value Y.toRules z (m a))) ⊔ f (S.const.toLin C)) ≤ rk ((Finset.univ.sup fun a => perm (p a) (S.member (m a))) ⊔ C) + ε := by
  let e' := (Equiv.sigmaEquivProd α Unit).symm
  have v {K : Lin} [Tensor K] (A : Member → K.Sub Unit) (C : K.Sub Unit) (r : ∀ m, rk (A m) = 1 / 2) :
      rk (blockOf A p m ⊓ (C.comap (.sumFst α)).reindex e') = Fintype.card α / 2 + rk C - rk ((Finset.univ.sup fun a => perm (p a) (A (m a))) ⊔ C) := by
    rw [show blockOf A p m ⊓ (C.comap (.sumFst α)).reindex e' = (.pi (fun a => perm (p a) (A (m a))) ⊓ C.comap (.sumFst α) : K.Sub _).reindex e' by ext; simp [e'],
      rk_reindex, GaussianFoundations.Reduction.rk_inf_comap, Lin.Sub.map_sumFst_pi]
    simp [exc, r]; ring
  refine (le_test E p m e).imp fun ξ h => ⟨h.1, fun z mild C c => ?_⟩
  obtain ⟨C, rfl⟩ : ∃ X, S.const.incl X = C := ⟨_, S.const.incl_toLin c⟩
  have := h.2 z mild _ (S.const.incl_mem ((C.comap (.sumFst α)).reindex e'))
  rw [S.const.toLin_incl] at this ⊢
  rw [f.map_reindex, f.map_comap, S.const.incl.map_reindex, S.const.incl.map_comap, v _ _ fun _ => S.rk_member, v (F.value _ z) _ (F.rk_member _ _), f.rk_eq, S.const.incl.rk_eq] at this
  linarith

end RankTwoForms.Integers.Dense
