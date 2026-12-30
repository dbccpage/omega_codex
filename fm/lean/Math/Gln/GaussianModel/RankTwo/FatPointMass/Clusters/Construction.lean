import Gln.GaussianModel.RankTwo.FatPointMass.Clusters
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.PointCluster
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Shares
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Torsion
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Finset Equiv ValuedField
variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {α : Type} {p : α → Perm Site} {T : Set Site}

theorem torsionFree (𝓦 : Wide τ ℚ L) : IsAddTorsionFree L.M := ⟨fun n p u v (h : n • u = n • v) => by
  let f : ℚ →+ L.Map Unit Unit := .mk' (fun q => 𝓦.act ((Chart.unit τ).kernel (Adic.asMatrix fun _ => q))) fun a b => 𝓦.act_add (.unit τ) (.const a) (.const b)
  have e : n • f (n : ℚ)⁻¹ = 1 := by rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (mod_cast p)]; exact 𝓦.act_unit
  have k (w : L.M) : f (n : ℚ)⁻¹ (fun _ => n • w) = fun _ => w := (map_nsmul _ n fun _ => w).trans congr($e fun _ => w)
  exact congrFun ((k u).symm.trans (h ▸ k v)) ()⟩

section
variable {K : Lin} [Tensor K] (d : Pairwise fun a b => Disjoint (p a '' T) (p b '' T)) {X : α → K.Sub Unit} (o : ∀ a, On T (X a))
include d o

theorem on_others {s : Finset α} {a} (n : a ∉ s) : On (p a '' T)ᶜ (s.sup fun b => perm (p b) (X b)) :=
  sup_induction (Class.bot _) (fun _ x _ => Class.sup _ x) fun b m => On.compl (On.image (o b) _) (d (ne_of_mem_of_not_mem m n).symm)

theorem rk_copies (r : ∀ a, rk (X a) = 1 / 2) (s : Finset α) : rk (s.sup fun a => perm (p a) (X a)) = 1 - (1 / 2) ^ #s := by
  induction s using cons_induction with
  | empty => simp
  | cons a s n ih => rw [sup_cons, Indep.rk_sup ⟨_, On.image (o a) _, on_others d o n⟩, ih]; simp [r, pow_succ]; ring

end

variable [Sheaves L] [Places L] [Fintype α] (F : Far W)

theorem kernel_value (Y : Rules W) (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m z) :
    kernel p m (F.value Y z) = F.limit.lim fun i => kernel p m (Y.member (far (F.p i) (z i))) := by
  unfold kernel
  induction (univ : Finset α) using cons_induction with
  | empty => simp
  | cons a s n ih =>
    simp only [sup_cons, ih]
    simpa using! (F.limit.lim_sup_pow (X := fun i => perm (p a) (Y.member (far (F.p i) (z i)) (m a)))
      (Q := fun i => s.sup fun a => perm (p a) (Y.member (far (F.p i) (z i)) (m a))) disjoint_compl_right
      (.of_forall fun _ => On.image (Y.on _) _) (.of_forall fun _ => on_others d (fun _ => Y.on _) n)).symm

structure HasRows (Y : Rules W) : Prop where
  random : F.IsRandomRow F.w fun z i => (z i).1
  bezout {α : Type} [Fintype α] {p : α → Perm Site} (m : α → Member) : (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) →
    F.Bezout ⊤ (fun z => kernel p m (F.value Y z)) ((1 / 2) ^ Fintype.card α * ∑ a, (m a).scale 0)

variable {F} {ρ : ℕ} {δ θ t M Λ : ℝ} (c : Cells δ)

section
variable {Y : Rules W} (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m : α → Member)
include d

theorem share_cluster (o : 0 < θ) (J) : letI A z := redMod θ (kernel p m (F.value Y z))
    (F.w fun y => (cluster F c ρ y).share A J) = F.w.share A J := by
  obtain ⟨T⟩ := F.nonempty_atDepth o
  obtain ⟨X, -, -, -, t, -⟩ := Far.AtDepth.exists_pair T (raiseMod_le_ball J) (raiseMod_le_ball J) le_rfl (twist_le _ le_rfl)
  rw [fibMod_raiseMod] at t
  simp only [F.w_apply, cluster_point, Weight.const, Weight.IsMean.mass_eq, one_mul, kernel_value F Y d]; unfold kernel
  exact mean_cluster F c ρ (φ := fun i _ Λ y x => exc (X i) ((T.D i).red (kernel p m (Y.member (far (F.p i) (crossing (F.p i) Λ y x))))))
    (fun _ Λ y x => t.exc (T.tends_red fun i => univ.sup fun a => perm (p a) (Y.member (far (F.p i) (F.point Λ y x i)) (m a))))
    fun _ _ _ _ => (abs_of_nonneg (exc_nonneg ..)).trans_le (excess_le_rk₂ J _)

theorem HasRows.hull_le (h : HasRows F Y) (N) (r : 0 < ρ) (hδ : δ ∈ Set.Ioc 0 1) (o : 0 < θ) (le : θ ≤ t) (sum : ∑ a, (m a).scale 0 ≤ t) (hM : 0 < M)
    (big : 256 * Fintype.card c.ι * ρ * t * M ≤ δ ^ 3 * θ * Λ) : letI A z := redMod θ (kernel p m (F.value Y z))
    F.w.hull Λ N A / Λ ≤ (F.w fun y => (cluster F c ρ y).hull M N A) / M + δ * (1 / 2) ^ Fintype.card α := by
  obtain ⟨pos, one⟩ := hδ
  have := o.trans_le le
  have : Nonempty c.ι := ⟨c.cell default⟩
  have hΛ : 0 < Λ := pos_of_mul_pos_right (big.trans_lt' (by positivity)) (by positivity)
  have r' : (1 : ℝ) ≤ ρ := mod_cast r
  have x : 1 ≤ 64 * ρ * t / (δ ^ 2 * θ) := (one_le_div (by positivity)).2 (by grw [one, le, ← r']; linarith)
  obtain ⟨n, hn, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ _ ≤ (n : ℝ) ∧ (n : ℝ) ≤ _ :=
    ⟨_, Nat.ceil_pos.2 (one_pos.trans_le x), Nat.le_ceil _, Nat.ceil_le_two_mul (x.trans' (by norm_num))⟩
  have rank P : rk (kernel p m (Y.member P)) = 1 - (1 / 2) ^ Fintype.card α := rk_copies d (fun _ => Y.on _) (fun _ => Y.rk_val _) _
  have b := h.bezout m d
  simp only [kernel_value F Y d] at b ⊢
  refine (hull_le_cluster F c ρ N (r := (1 / 2) ^ Fintype.card α) hn hM hΛ (fun z => (excess_mono₃ le_top le_rfl).trans ?_) fun X k =>
    share_le_discs (A := fun i z => kernel p m (Y.member (far (F.p i) z))) (u := δ * θ / (8 * ρ)) (Set.countable_iUnion fun a => Y.countable.image (p a))
      (fun _ _ => sup_induction (Class.bot _) (fun _ x _ => Class.sup _ x) fun a _ => On.mono (On.image (Y.on _) _) (Set.subset_iUnion (p · '' Y.sites) a))
      (fun _ _ => rank _) r (by positivity) (by field_simp; linarith) b h.random hn k).trans (add_le_add le_rfl ?_)
  · rw [← kernel_value F Y d, excess_of_ge₂ le_top, (redMod θ).rk_eq, kernel, rk_copies d (X := fun a => F.value Y z (m a)) (fun _ => F.on_member ..) fun _ => F.rk_member ..]; simp
  refine (add_le_add (?_ : _ ≤ δ * (1 / 2) ^ Fintype.card α / 2) ?_).trans_eq (add_halves _)
  · grw [hi]; field_simp; linarith
  · grw [sum, mul_le_mul_of_nonneg_right le (by positivity : (0 : ℝ) ≤ (1 / 2) ^ Fintype.card α), ← lo]; field_simp; norm_num

end

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) {f : SitedFieldEmbedding S.const.lin F.K}

def make (g : (F.sample R f).IsGeneric F.w) (h : HasRows F Y.toRules) (r : 0 < ρ) (hδ : δ ∈ Set.Ioc 0 1) (u : Member) {C : ℕ}
    (le : 256 * max 1 (u.scale 0) * (Fintype.card c.ι * δ ^ C) ≤ C * δ ^ 3) : Cluster S C ρ δ where
  K := F.K
  torsionFree := (torsionFree_emb f).2 <| (torsionFree_emb S.const.incl).1 <| (torsionFree_emb R.base.incl).2 <|
    (torsionFree_emb (R.emb.after R.base.incl fun _ _ => R.base.incl_mem)).1 (torsionFree W.rat)
  f := _
  Q := (F.sample R f).twist (.act S u)
  w := F.w
  generic := g.twist _
  v := cluster F c ρ
  share _ m _ J d o := share_cluster c (R.sites_eq ▸ d) (m · * u) o J
  bezout _ m θ t M Λ N d o l sum hM big := by
    have := o.trans_le l; have := hδ.1
    refine h.hull_le (t := t * max 1 (u.scale 0)) c (R.sites_eq ▸ d) (m · * u) N r hδ o (l.trans (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
      (le_of_eq_of_le (by simp [sum_mul]) (mul_le_mul sum (le_max_right ..) (u.pos 0).le (by positivity))) hM (le_of_mul_le_mul_left ?_ (pow_pos this C))
    linarith [mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ ρ * t * M), mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ δ ^ 3)]

end RankTwoForms.Mass.Discs
