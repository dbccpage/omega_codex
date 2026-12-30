import Gln.GaussianModel.SteinbergForms.Local.IdentityPrinciple
import Gln.GaussianModel.SteinbergForms.Local.TubeConfigurations

noncomputable section

namespace SteinbergForms.Theta.Test
open GaussianFoundations Maass
variable {k K : Lin} [Tensor K] {ι A : Type} (T : Test k ι A)

abbrev lower (η : ℝ) : Test k ι A := { T with order a := T.order a - η }

theorem lower_config (η) (x : ι → Family K A) : (T.lower η).config x = T.config (Local.lower η x) := rfl

end SteinbergForms.Theta.Test

namespace SteinbergForms.Local.Sections
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  {𝒮 : Sections σ A toH mat} {k K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : Test k ι A} {g : ι → H} {M M' : 𝒮.Model Unit T g}
  {B : ι → GL (Fin n) ℚ_[ℓ]} {r : ι → ℝ} {α : Fin n → ℚ_[ℓ]} {η η' s : ℝ}

variable (𝒮) in
theorem exists_far_level (g w) (b : GL (Fin n) ℚ_[ℓ]) (o) {r} (p : 0 < r) :
    ∃ M : 𝒮.Reader (A × ℝ) Unit g w, (∀ i j, ‖b⁻¹.1 i j‖ ≤ ℓ ^ M.level) ∧ ∀ D, M.Good () id (farTube b.1 o r) (max 2 r) D := by
  obtain ⟨k, l⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (b⁻¹.1 i j)).exists
  choose R a H using fun j : A × ℝ => 𝒮.far g w k j.1 b o j.2 p l
  have t := steady_far (Y := (univ : Set Unit)) (C := max 2 r) b o p (by simp) (by simp)
  refine ⟨⟨k, R, fun _ => a⟩, l, fun D => ⟨fun j => H j _ (by simp) D, t.anti () trivial, t.bdd () trivial, fun s _ x m y e => ?_⟩⟩
  simpa only [farTube, axial, image_act, mem_preimage, mem_ofPred, act_apply, Leaf.Roots.sum_apply, Leaf.Roots.smul_apply, mul_one, apply_eq_of_coordAt e (l ..)] using m

theorem Adapted.shift {o o' B E E'} (h : Adapted α o B E) (h' : Adapted α o' B E') {r} (l : 1 ≤ r) :
    ∀ᶠ C in atTop, ∀ D, Shift C D (farTube E.1 o r) (farTube E'.1 o' r) := by
  obtain ⟨⟨⟨k, m, rfl⟩, _, z, e⟩, ⟨k', m', rfl⟩, _, z', e'⟩ := And.intro h h'
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually ((dirTube_finer z e l).and ((dirTube_finer z' e' l).and (eventually_ge_atTop 0)))] with C ⟨a, b, p⟩ D s i
  rw [dirTube_mul m] at a; rw [dirTube_mul m'] at b
  simpa only [add_assoc, id, add_halves] using (a _ (add_nonneg i.1 p)).2.trans (b s i.1).1

variable (M B r α) in
structure Model.IsFar : Prop where
  big (l) : 1 ≤ r l
  good : ∃ (o : Fin n) (E : ι → GL (Fin n) ℚ_[ℓ]), (∀ l, Adapted α o (B l) (E l)) ∧ ∀ᶠ C in atTop, ∀ D, M.Good () (fun l => farTube (E l).1 o (r l)) C D

namespace Model.IsFar
variable [Finite ι] (h : M.IsFar B r α)
include h

variable (K) in
theorem below (h' : M'.IsFar B r α) (a : -1 ≤ η) (l : η < η') (b : η' ≤ 1) : (config K (M.mats () η)).Below (config K (M'.mats () η')) 0 := fun Y =>
  le_of_forall_pos_le_add fun ε p => by
    obtain ⟨⟨o, E, A, G⟩, o', E', A', G'⟩ := And.intro h.good h'.good
    obtain ⟨C, G, G', S⟩ := (G.and (G'.and (eventually_all.2 fun l => (A' l).shift (A l) (h.big l)))).exists
    obtain ⟨V, m, N⟩ := 𝒮.compare K T p
    linarith [le_of_tendsto_of_tendsto (tendsto_test (M'.mats () η') Y) ((tendsto_test (M.mats () η) Y).add_const ε)
      ((N C).mono fun θ N => N a l b le_rfl (G _) (G' _) (fun l => (S l _).covers m) Y)]

variable (z : α ≠ 0) (Y : Fin T.m → K.Sub Unit)
include z

theorem exists_tubes : ∃ U C, 𝒮.farRank T Y g B r α = 𝒮.rank T Y g U ∧ 0 ≤ C ∧ (∀ l, 𝒮.Readable (U l) C) ∧ ∀ D, M.Good () U C D := by
  obtain ⟨o, E, A, G⟩ := h.good
  obtain ⟨C, G, l, p⟩ := (G.and ((eventually_all.2 fun l => eventually_ge_atTop (max 2 (r l))).and (eventually_ge_atTop 0))).exists
  exact ⟨_, C, 𝒮.farRank_eq T Y g h.big z A, p, fun j => (𝒮.readable_far _ o (one_pos.trans_le (h.big j))).mono (l j), G⟩

theorem le_count (m : η ∈ Ioc 0 1) : 1 - 𝒮.farRank T Y g B r α ≤ (config K (M.mats () η)).count Y := sub_le_comm.1 <| le_of_forall_pos_le_add fun ε q => by
  obtain ⟨U, C, e, p, R, G⟩ := h.exists_tubes z Y
  obtain ⟨V, v, N⟩ := 𝒮.test_le_rank K T q
  exact e ▸ le_of_tendsto (tendsto_test _ _) ((N C).mono fun θ N => N η m _ le_rfl R (G _) (fun l => (Shift.refl (R l).anti p).covers v) Y)

theorem exists_count_le (l : 1 - 𝒮.farRank T Y g B r α < s) : ∃ e > 0, ∀ η ∈ Icc (-1 : ℝ) e, (config K (M.mats () η)).count Y ≤ s := by
  obtain ⟨U, C, e, p, R, G⟩ := h.exists_tubes z Y
  refine (le_test R (e ▸ sub_lt_comm.1 l)).imp fun _ => .imp_right fun lo η m => sub_le_sub_iff_left 1 |>.1 ?_
  obtain ⟨D, lo⟩ := lo C
  exact (lo η m _ (le_max_left D 1) (G D) fun l => .refl (R l).anti p).trans (test_le_count _ _ (by positivity))

theorem count_le (m : η ∈ Icc (-1) 0) : (config K (M.mats () η)).count Y ≤ 1 - 𝒮.farRank T Y g B r α := le_of_forall_gt_imp_ge_of_dense fun _ l =>
  let ⟨_, p, k⟩ := h.exists_count_le z Y l; k η ⟨m.1, m.2.trans p.le⟩

theorem tendsto : Tendsto (fun η => (config K (M.mats () η)).count Y) (𝓝[>] 0) (𝓝 (1 - 𝒮.farRank T Y g B r α)) :=
  tendsto_order.2 ⟨fun _ l => mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ m => l.trans_le (h.le_count z Y m), fun _ l =>
    let ⟨_, a, b⟩ := exists_between l; let ⟨_, p, k⟩ := h.exists_count_le z Y a
    mem_of_superset (Ioc_mem_nhdsGT p) fun η m => (k η ⟨by linarith [m.1], m.2⟩).trans_lt b⟩

end Model.IsFar
end SteinbergForms.Local.Sections
