import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Weight
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StandardLatticePatch
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.DeepTube

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Grand.Limit Tests Tests.Global
open FormsAsCovers.Graph hiding IsLabel
variable {P Λ : Type} [PseudoMetricSpace Λ] {d k : ℕ} [Meets d P]

theorem exists_cons {m : ℕ} (e : d = m + 1) (z : P → ℝ) (H : Fin m → P → ℝ) :
    ∃ K : Fin d → P → ℝ, (∀ Q : (P → ℝ) → Prop, Q z → (∀ i, Q (H i)) → ∀ i, Q (K i)) ∧ ∏ i, cl (K i) = cl z * ∏ i, cl (H i) := by
  subst e; exact ⟨Fin.cons z H, fun _ a b => Fin.cases a b, Fin.prod_univ_succ _⟩

abbrev generic {m : ℕ} (e : d = m + 1) {z : P → ℝ} (h : IsPoly z) : Meets m P :=
  { ‹Meets d P› with
    deg := deg ∘ₗ .mulLeft ℝ (cl z)
    graded u n := by simpa [Fin.prod_univ_succ] using Meets.graded (Fin.cons z u : _ → P → ℝ) (by omega)
    nonneg a b c := by simpa [mul_left_comm] using ((Made.prod c).cons h.convex).nonneg a b
    bound := by
      obtain ⟨C, l⟩ := Meets.bound P
      obtain ⟨M, pos, le⟩ := h.convex.isDivisor.le_weak
      refine ⟨M * C, fun D H a b c f => (inv_mul_le_iff₀ pos).1 ?_⟩
      obtain ⟨K, all, eq⟩ := exists_cons e (fun p => M⁻¹ * z p) H
      simpa [eq, cl_mul, mul_left_comm] using l D K a (all _ (Divisors.smul_mem (by positivity) h.convex) b) c
        (all (fun u => ∀ p, |u p| ≤ weak p) (fun p => by rw [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]; exact le p) f)
    small {D H} a b c f := by
      obtain ⟨K, all, eq⟩ := exists_cons e z H
      simpa [eq, mul_left_comm] using Meets.small a b c (all _ h f) }

variable {S C : Set P} {u v e : S → ℝ} {U V E : P → ℝ}

theorem under_majorant (a : IsDivisor U) : U ∈ under majorant := ⟨a, a.exists_le.imp fun _ => And.right⟩

theorem deg_congr (a : IsDivisor U) (b : IsDivisor V) (h : ∀ᶠ p in almost P, U p = V p) (x) : deg (cl U * x) = deg (cl V * x) :=
  congr($((global P).congr (under_majorant a) (under_majorant b) h) x)

theorem deg_congr_pow (a : IsDivisor U) (b : IsDivisor V) (c : IsDivisor E) (h : ∀ᶠ p in almost P, U p = 0 ∨ V p = E p) :
    deg (cl U * (-cl V) ^ d) = deg (cl U * (-cl E) ^ d) := by
  obtain ⟨x, e⟩ := sub_dvd_pow_sub_pow (-cl V) (-cl E) d
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, e, neg_sub_neg, ← cl_sub]
  exact deg_apart a (c.sub b) (h.mono fun p => .imp_right fun e => by simp [e]) x

def Extends (u : S → ℝ) (U : P → ℝ) : Prop := IsDivisor U ∧ ∀ᶠ p in almost P, (∀ m, U p = u ⟨p, m⟩) ∧ (p ∉ S → U p = 0)

def Inside (l : Filter P) (e : S → ℝ) : Prop := ∃ E : P → ℝ, IsDivisor E ∧ (∀ p : S, E p = e p) ∧ ∀ᶠ p in l, p ∉ S → E p = 0

theorem Inside.below {l} (h : Inside l e) (a : u ∈ (space S).Div) (b : Below u e) : Inside l u := by
  obtain ⟨⟨E, dE, eq, zero⟩, ⟨U, (dU : IsDivisor U), on⟩, c, c0, l⟩ := And.intro h (And.intro (Flat.mem_div_iff.1 a) b)
  exact ⟨fun p => max (min (U p) (c * E p)) (-(c * E p)), by fun_prop, fun p => by simp [eq, ← on, abs_le.1 (l p)],
    zero.mono fun p h m => by simp [h m]⟩

theorem Inside.exists : Inside (almost P) u → ∃ U, Extends u U | ⟨U, a, b, c⟩ => ⟨U, a, c.mono fun p h => ⟨fun m => b ⟨p, m⟩, h⟩⟩

def volume (u e : S → ℝ) : ℝ :=
  deg (cl (Classical.epsilon (Extends u)) * (-cl (Classical.epsilon fun E : P → ℝ => IsDivisor E ∧ ∀ p : S, e p = E p)) ^ d)

theorem Extends.volume_eq (h : Extends u U) (a : e ∈ (space S).Div) (b : IsDivisor E) (eq : ∀ p, u p ≠ 0 → e p = E p) :
    volume u e = deg (cl U * (-cl E) ^ d) := by
  have k := Classical.epsilon_spec ⟨U, h⟩
  have l := Classical.epsilon_spec (p := fun E : P → ℝ => IsDivisor E ∧ ∀ p : S, e p = E p) (Flat.mem_div_iff.1 a)
  rw [volume, deg_congr k.1 h.1 (by filter_upwards [k.2, h.2] with p a b; by_cases m : p ∈ S <;> simp [a.1, b.1, a.2, b.2, m])]
  refine deg_congr_pow h.1 l.1 b (h.2.mono fun p h => or_iff_not_imp_left.2 fun n => ?_)
  have m := not_imp_comm.1 h.2 n
  exact (l.2 ⟨p, m⟩).symm.trans (eq _ (h.1 m ▸ n))

theorem volume_sum {ι : Type*} (s : Finset ι) {u : ι → S → ℝ} (h : ∀ i, Inside (almost P) (u i)) (c : ι → ℝ) (a : e ∈ (space S).Div) :
    volume (∑ i ∈ s, c i • u i) e = ∑ i ∈ s, c i * volume (u i) e := by
  choose U h using fun i => (h i).exists
  obtain ⟨E, b, eq⟩ := Flat.mem_div_iff.1 a
  have : Extends (∑ i ∈ s, c i • u i) (∑ i ∈ s, c i • U i) := ⟨(IsDivisor.sum (s := s) fun i => (h i).1.const_mul (c i)).congr (by simp),
    (s.eventually_all.2 fun i _ => (h i).2).mono fun p h => by
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact ⟨fun m => Finset.sum_congr rfl fun i k => by rw [(h i k).1 m], fun m => Finset.sum_eq_zero fun i k => by simp [(h i k).2 m]⟩⟩
  simp [this.volume_eq a b fun p _ => eq p, (h _).volume_eq a b fun p _ => eq p, Finset.sum_mul]

theorem volume_linear (h : Inside (almost P) u) (k : Inside (almost P) v) (r s : ℝ) (a : e ∈ (space S).Div) : volume (r • u + s • v) e = r * volume u e + s * volume v e := by
  simpa using volume_sum .univ (u := ![u, v]) (Fin.forall_fin_two.2 ⟨h, k⟩) ![r, s] a

variable (π : Patch (space S) k Λ) {C : Set S}

structure IsTent (C : Set S) : Prop where
  inside : Inside (almost P) π.e
  concave (x) : ∃ V ∈ 𝓝 x, (space S).ConvexOn {p ∈ C | 0 < π.e p ∧ π.label p ∈ V} (-π.e)

theorem weigh_e (w) : weigh π.label w π.e ∈ (space S).Div ∧ Below (weigh π.label w π.e) π.e :=
  have self := Below.of_le π.isLabel.nonneg le_rfl
  ⟨π.isLabel.weigh_div w π.isLabel.div self, π.weigh_below w self self⟩

namespace IsTent
variable {π} (h : IsTent π C)
include h

theorem weigh (w) : Inside (almost P) (weigh π.label w π.e) := h.inside.below (weigh_e π w).1 (weigh_e π w).2

theorem volume_nonneg (a : u ∈ (space S).Div) (b : Below u π.e) (pos : 0 ≤ u) (on : ∀ p, u p ≠ 0 → p ∈ C) : 0 ≤ volume u π.e := by
  choose V mem cv using h.concave
  choose φ one φ0 using fun x => Weight.exists_bump x (mem x)
  obtain ⟨K, cpt, lab⟩ := π.isLabel.compact
  obtain ⟨s, -, cov⟩ := cpt.elim_nhds_subcover (fun x => φ x ⁻¹' Set.Ioi 1) fun x _ => (isOpen_Ioi.preimage (φ x).continuous).mem_nhds (one x)
  obtain ⟨c, c0, l⟩ := id b
  have nn (x) : 0 ≤ c • Tests.weigh π.label (φ x) π.e := fun p => mul_nonneg c0 (mul_nonneg (φ0 x _).1 (π.isLabel.nonneg p))
  obtain ⟨G, g, sum⟩ := Space.exists_parts s (fun x => (space S).Div.smul_mem c (weigh_e π (φ x)).1) nn a pos fun p => by
    rw [Finset.sum_apply]
    obtain e | e := (show 0 ≤ π.e p from π.isLabel.nonneg p).eq_or_lt'
    · exact (le_of_abs_le (l p)).trans (by simp [Tests.weigh, e])
    obtain ⟨x, m, o⟩ := Set.mem_iUnion₂.1 (cov (lab p e))
    exact ((le_of_abs_le (l p)).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left e.le (le_of_lt o)) c0)).trans (Finset.single_le_sum (fun x _ => nn x p) m)
  have ins (x) := h.inside.below (g x).1 ((Below.of_le (g x).2.1 ((g x).2.2.trans inf_le_left)).trans b)
  have := volume_sum s ins (fun _ => 1) π.isLabel.div
  simp only [one_smul, one_mul, sum] at this
  refine this ▸ Finset.sum_nonneg fun x _ => ?_
  obtain ⟨⟨U, ext⟩, _, ⟨H, c, rfl⟩, eq⟩ := And.intro (ins x).exists (cv x)
  rw [ext.volume_eq π.isLabel.div c.isDivisor.neg fun p n => ?_, cl_neg, neg_neg]
  · exact (Made.pow c d).almost_nonneg ext.1 (ext.2.mono fun p h => (em _).elim (fun m => h.1 m ▸ (g x).2.1 _) fun m => (h.2 m).ge)
  obtain ⟨q, r⟩ := lt_min_iff.1 ((((g x).2.1 p).lt_of_ne' n).trans_le ((g x).2.2 p))
  obtain ⟨r, e⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul r.ne')
  exact neg_eq_iff_eq_neg.1 (eq ⟨on p q.ne', (π.isLabel.nonneg p).lt_of_ne' e, (φ0 x _).2 r⟩)

theorem volume_mono {w w' : Weight Λ} (c : ℝ) (le : ∀ p, 0 < π.e p → c * w (π.label p) ≤ w' (π.label p) ∧ (c * w (π.label p) ≠ w' (π.label p) → p ∈ C)) :
    c * volume (Tests.weigh π.label w π.e) π.e ≤ volume (Tests.weigh π.label w' π.e) π.e := by
  have e := volume_linear (h.weigh w') (h.weigh w) 1 (-c) π.isLabel.div
  rw [show (1 : ℝ) • Tests.weigh π.label w' π.e + -c • Tests.weigh π.label w π.e = Tests.weigh π.label (w' - c • w) π.e by ext; simp [Tests.weigh]; ring] at e
  linarith [h.volume_nonneg (weigh_e π (w' - c • w)).1 (weigh_e π _).2 (fun p => (show 0 ≤ π.e p from π.isLabel.nonneg p).eq_or_lt'.elim
    (fun e => by simp [Tests.weigh, e]) fun e => mul_nonneg (sub_nonneg.2 (le p e).1) e.le) fun p n =>
      (le p ((π.isLabel.nonneg p).lt_of_ne' (right_ne_zero_of_mul n))).2 (sub_ne_zero.1 (left_ne_zero_of_mul n)).symm]

theorem almost_zero {w : Weight Λ} {x} (pos : 0 < w x) (on : ∀ p, 0 < π.e p → 0 ≤ w (π.label p) ∧ (w (π.label p) ≠ 0 → p ∈ C))
    (aff : ∃ V ∈ 𝓝 x, IsAffine (Subtype.val '' {p | 0 < π.e p ∧ π.label p ∈ V})) (vol : volume (Tests.weigh π.label w π.e) π.e ≤ 0) :
    ∃ V ∈ 𝓝 x, ∀ᶠ p in almost P, ∀ m, π.label ⟨p, m⟩ ∈ V → π.e ⟨p, m⟩ ≤ 0 := by
  obtain ⟨⟨V, v, aff⟩, V', v', _, ⟨K, cK, rfl⟩, eK⟩ := And.intro aff (h.concave x)
  obtain ⟨r, r0, sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem v v') (w.continuous.continuousAt.eventually_const_lt (half_lt_self pos)))
  obtain ⟨D, dD, D0, eq, zero⟩ : ∃ D : P → ℝ, IsDivisor D ∧ 0 ≤ D ∧ (∀ p : S, D p = π.e p) ∧ ∀ᶠ p in almost P, p ∉ S → D p = 0 :=
    let ⟨E, a, b, c⟩ := h.inside
    ⟨_, a.abs, fun _ => abs_nonneg _, fun p => by simpa [b] using π.isLabel.nonneg p, by simpa using c⟩
  obtain ⟨g, eg⟩ : ∃ g : P → Λ, ∀ p : S, g p = π.label p := ⟨_, Subtype.val_injective.extend_apply π.label fun _ => x⟩
  let T : Local (almost P ⊓ 𝓟 S) D := ⟨(global P).B, fun ⟨a, _, l⟩ h n => n.almost_nonneg a (by
      filter_upwards [eventually_inf_principal.1 h, zero] with p h z
      exact (em _).elim h fun m => (abs_nonpos_iff.1 (by simpa only [z m, mul_zero] using l p)).ge), fun _ _ _ => le_rfl,
    fun a b => (global P).symm (under_majorant a.1) (under_majorant b.1), fun a => (global P).apart (under_majorant a.1)⟩
  have lab : Graph.IsLabel (Sᶜ.indicator 1) D g := fun U c a l => by
    obtain ⟨H, k⟩ := π.isLabel.weighs (u := (U ·)) (Flat.mem_div_iff.2 ⟨U, a, fun _ => rfl⟩) ⟨|c|, abs_nonneg _, fun p =>
      (l p).trans (by rw [max_eq_left (b := 0) (D0 p), ← eq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (D0 p))⟩
    obtain ⟨H, c, rfl⟩ := k.convex
    refine ⟨H, c, fun f _ lip b => (k (.mk f lip.locallyLipschitz) b).1.imp fun v h => ⟨h.1, fun p z => ?_⟩⟩
    have m : p ∈ S := by simpa using z
    exact eg ⟨p, m⟩ ▸ (congrFun h.2 ⟨p, m⟩).symm
  obtain ⟨W⟩ := lab.times (l := almost P ⊓ 𝓟 S) (C := 1) D0 (by simp) (by simp +contextual [eventually_inf_principal])
  obtain ⟨f, wf, ball⟩ : ∃ f : Λ → ℝ, IsWeight f ∧ ∀ y, 0 < f y ↔ y ∈ Metric.ball x r := ⟨_, ((Lip.const r).sub (.dist x)).isWeight_cutoffFunction, by simp [cutoffFunction]⟩
  let f' : Weight Λ := .mk f wf.1.choose_spec.locallyLipschitz
  have mD : D ∈ under D := ⟨dD, 1, fun p => by simp [abs_of_nonneg (D0 p)]⟩
  have ext : Extends (Tests.weigh π.label f' π.e) (W.mul f D) := ⟨(W.mem ..).1, by
    filter_upwards [eventually_inf_principal.1 (W.eq wf.signed mD), zero] with p h z
    exact ⟨fun m => by simp [h m, Tests.weigh, f', ← eq, ← eg], fun m => abs_nonpos_iff.1 (by simpa only [z m, mul_zero] using (W.mem f D).2.choose_spec p)⟩⟩
  have nn : 0 ≤ Tests.weigh π.label f' π.e := fun p => mul_nonneg (wf.2 _).1 (π.isLabel.nonneg p)
  have core {p} (e : 0 < π.e p) (l : 0 < f (π.label p)) : p ∈ C := (on p e).2 ((half_pos pos).trans (sub ((ball _).1 l)).2).ne'
  have vol' : (T.weigh W wf).B D ((-cl D) ^ d) = 0 := by
    refine (ext.volume_eq π.isLabel.div dD fun p _ => (eq p).symm).symm.trans (le_antisymm ?_ (h.volume_nonneg (weigh_e π _).1 (weigh_e π _).2 nn fun p n =>
      core ((π.isLabel.nonneg p).lt_of_ne' (right_ne_zero_of_mul n)) ((wf.2 _).1.lt_of_ne' (left_ne_zero_of_mul n))))
    refine nonpos_of_mul_nonpos_right ((h.volume_mono (w := f') (w x / 2) fun p e => ?_).trans vol) (half_pos pos)
    obtain z | l := (wf.2 (π.label p)).1.eq_or_lt'
    · simpa [f', z, eq_comm] using on p e
    exact ⟨(mul_le_of_le_one_right (half_pos pos).le (wf.2 _).2).trans (le_of_lt (sub ((ball _).1 l)).2), fun _ => core e l⟩
  refine ⟨_, Metric.ball_mem_nhds x r0, ((almost_nonpos (u := W.mul f D) fun H q ε e0 => ?_).and ext.2).mono fun p k m b =>
    nonpos_of_mul_nonpos_right ((k.2.1 m).symm.trans_le k.1) ((ball _).2 b)⟩
  refine ⟨_, ext.1.abs, fun _ => abs_nonneg _, fun _ => le_abs_self _, le_trans ?_ e0.le⟩
  rw [deg_congr ext.1.abs ext.1 (ext.2.mono fun p h => abs_of_nonneg ((em _).elim (fun m => h.1 m ▸ nn _) fun m => (h.2 m).ge))]
  choose U flat big using fun i => aff.poly (q i)
  refine (prod_le_pow ((T.weigh W wf).B D) (fun x => Local.nonneg _ mD (.of_forall D0)) fun i => (q i).convex).trans ?_
  refine Local.rees _ mD D0 cK (.sum fun i _ => (q i).convex) (.sum (s := .univ) fun i _ => flat i) ?_ (by rwa [Fintype.card_fin])
  refine eventually_inf_principal.2 (eventually_inf_principal.2 (.of_forall fun p m (l : 0 < f _) e => ?_))
  rw [eg ⟨p, m⟩] at l; rw [eq ⟨p, m⟩] at e ⊢
  have s := (sub ((ball _).1 l)).1
  exact ⟨⟨_, ⟨e, s.1⟩, rfl⟩, neg_eq_iff_eq_neg.1 (eK ⟨core e l, e, s.2⟩), Finset.sum_le_sum fun i _ => big i p ⟨_, ⟨e, s.1⟩, rfl⟩⟩

end IsTent
end FormsAsCovers.Near.Cross
