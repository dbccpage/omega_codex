import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.PointCountLinearity

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Cycles
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {c : 𝓕.Chow}

omit [∀ n, Complete (Ω n)] in
theorem _root_.Maass.Cycles.volume_unique {v w : ℝ} (a : 𝓕.HasVolume X v) (b : 𝓕.HasVolume X w) : v = w := by
  obtain ⟨Λ, l, p, q⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop v).and (eventually_ge_atTop w))).exists
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨_, a, b⟩ := ((a Λ l _ (half_pos e)).and (b Λ l _ (half_pos e))).exists
  obtain ⟨_, a, b⟩ := (a.and b).exists
  simp only [min_eq_left, p, q, Real.dist_eq, abs_le] at a b ⊢
  constructor <;> linarith

variable [Nonempty ι]

variable (𝓕) in
theorem _root_.Maass.Cycles.inter_spec [DecidableEq ι] :
    𝓕.IsInter 𝓕.inter ∧ ∃ P, IsPoints P ∧ ∀ L, (∀ α ∈ L, Nef α) → 𝓕.inter (monomial L) = P L := by
  obtain ⟨P, p⟩ := exists_isPoints 𝓕
  obtain ⟨f, e⟩ := exists_form P (fun x n => (p.mono .zero x n x.nonneg).trans' (by simpa using (p.add .zero .zero n).le)) p.add
  have v {ξ : 𝓕.Cl} (x : Nef ξ) : 𝓕.volume ξ = f (ξ ^ Fintype.card ι * 1) / (Fintype.card ι)! := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_volume x 𝓕.nef_rulings) ((tendsto_line f ξ 𝓕.rulings 1 _).div_const _)
      (eventually_nhdsWithin_of_forall fun t (q : 0 < t) => ?_)
    dsimp only
    rw [← p.ample x q, ← e _ fun _ m => Multiset.eq_of_mem_replicate m ▸ x.add (𝓕.nef_rulings.smul q.le)]
    simp [monomial]
  have i : 𝓕.IsInter f := by
    refine ⟨fun x => by simpa [v] using hasVolume x, fun s ξ h => ?_⟩
    suffices ∀ L : Multiset 𝓕.Cl, (∀ α ∈ L, Nef α) → s.card + L.card ≠ Fintype.card ι → f (monomial L * ∏ a ∈ s, (ξ a : 𝓕.Chow)) = 0 by
      simpa [monomial, h] using this 0
    clear h
    induction s using Finset.cons_induction with
    | empty => simp +contextual [e, p.other]
    | cons a s _ ih =>
      intro L n h
      obtain ⟨α, β, x, y, q⟩ := (ξ a).exists_sub
      have {α} (x : Nef α) := ih (α ::ₘ L) (by simpa [x]) (by simp at h ⊢; omega)
      simp only [monomial, Multiset.map_cons, Multiset.prod_cons, mul_assoc] at this
      rw [Finset.prod_cons, mul_left_comm, q, Cl.coe_sub, sub_mul, map_sub, this x, this y, sub_zero]
  have j : 𝓕.IsInter 𝓕.inter := by unfold inter; exact Classical.epsilon_spec ⟨f, i⟩
  refine ⟨j, P, p, fun L n => .trans ?_ (e L n)⟩
  induction monomial L using pow_induction with
  | pow ξ o m =>
    obtain ⟨X, x, rfl⟩ := o.exists_cls
    obtain rfl | h := eq_or_ne m (Fintype.card ι)
    · exact (div_left_inj' (by positivity)).1 (volume_unique (j.volume x) (i.volume x))
    · simpa using (j.other (.range m) (fun _ => 𝓕.cls X) (by simpa)).trans (i.other (.range m) (fun _ => 𝓕.cls X) (by simpa)).symm
  | add _ _ a b => simp [a, b]
  | smul _ _ a => simp [a]

theorem isInter (𝓕 : Varieties Ω ι) : 𝓕.IsInter 𝓕.inter := by classical exact (inter_spec 𝓕).1

theorem _root_.Maass.Cycles.inter_other (L : Multiset 𝓕.Cl) (h : L.card ≠ Fintype.card ι) : 𝓕.inter (L.map Cl.toChow).prod = 0 := by
  classical
  rw [← L.map_univ]
  exact 𝓕.isInter.other _ _ (by simpa)

theorem volume_eq_vol (h : Nef ξ) : 𝓕.volume ξ = 𝓕.vol ξ := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  exact volume_unique (hasVolume x) (𝓕.isInter.volume x)

theorem inter_mul_nonneg (h : 0 ≤ ξ) (m : Moving c) : 0 ≤ 𝓕.inter (ξ * c) := by
  classical
  obtain ⟨-, P, p, e⟩ := inter_spec 𝓕
  refine moving_nonneg m (𝓕.inter ∘ₗ .mulLeft ℝ ξ) fun L n => ?_
  obtain ⟨α, β, a, b, rfl⟩ := ξ.exists_sub
  have := p.mono b a n (sub_nonneg.1 h)
  rw [← e _ (by simpa [b]), ← e _ (by simpa [a])] at this
  simpa [monomial, sub_mul] using this

theorem Moving.inter_nonneg (m : Moving c) : 0 ≤ 𝓕.inter c := by
  refine moving_nonneg m _ fun L n => ?_
  induction L using Multiset.induction with
  | empty => exact (inter_other 0 Fintype.card_ne_zero.symm).ge
  | cons ξ L =>
    rw [Multiset.forall_mem_cons] at n
    simpa [monomial] using inter_mul_nonneg n.1.nonneg
      ((L.map Cl.toChow).prod_induction Moving (fun _ _ => .mul) .one (Multiset.forall_mem_map_iff.2 fun α m => .of (n.2 α m)))

theorem inter_up (c : 𝓕.Chow) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).inter (𝓕.upChow k c) = 𝓕.inter c := by
  induction c using pow_induction with
  | pow ξ x m =>
    filter_upwards [volume_up x, x.up] with k v n
    obtain rfl | h := eq_or_ne m (Fintype.card ι)
    · simpa [volume_eq_vol, x, n, vol, Nat.factorial_ne_zero] using v
    · simpa using (inter_other (.replicate m (𝓕.up k ξ)) (by simpa)).trans (inter_other (.replicate m ξ) (by simpa)).symm
  | add _ _ a b => filter_upwards [a, b] with k a b; simp [a, b]
  | smul _ _ a => filter_upwards [a] with k a; simp [a]

variable {α : Type} {s : Finset α} {x y : α → 𝓕.Cl}

theorem inter_mul_mono (l : ξ ≤ η) (m : Moving c) : 𝓕.inter (ξ * c) ≤ 𝓕.inter (η * c) := by
  simpa [sub_mul] using inter_mul_nonneg (sub_nonneg.2 l) m

theorem inter_prod_mul_mono (h : ∀ j ∈ s, Nef (x j)) (h' : ∀ j ∈ s, Nef (y j)) (l : ∀ j ∈ s, x j ≤ y j) (m : Moving c) :
    𝓕.inter ((∏ j ∈ s, (x j : 𝓕.Chow)) * c) ≤ 𝓕.inter ((∏ j ∈ s, (y j : 𝓕.Chow)) * c) := by
  induction s using Finset.cons_induction generalizing c with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.forall_mem_cons, Finset.prod_cons, mul_assoc] at h h' l ⊢
    refine (inter_mul_mono l.1 ((Moving.prod fun j k => .of (h.2 j k)).mul m)).trans ?_
    simpa only [mul_left_comm] using ih h.2 h'.2 l.2 ((Moving.of h'.1).mul m)

theorem inter_prod_mono (h : ∀ j ∈ s, Nef (x j)) (h' : ∀ j ∈ s, Nef (y j)) (l : ∀ j ∈ s, x j ≤ y j) :
    𝓕.inter (∏ j ∈ s, (x j : 𝓕.Chow)) ≤ 𝓕.inter (∏ j ∈ s, (y j : 𝓕.Chow)) := by simpa using inter_prod_mul_mono h h' l .one

theorem inter_pow_mul_mono (h : Nef ξ) (h' : Nef η) (l : ξ ≤ η) (e : ℕ) (m : Moving c) :
    𝓕.inter ((ξ : 𝓕.Chow) ^ e * c) ≤ 𝓕.inter ((η : 𝓕.Chow) ^ e * c) := by
  simpa using inter_prod_mul_mono (s := .range e) (fun _ _ => h) (fun _ _ => h') (fun _ _ => l) m

theorem Nef.vol_nonneg (h : Nef ξ) : 0 ≤ 𝓕.vol ξ := volume_eq_vol h ▸ volume_nonneg h

theorem Nef.vol_mono (h : Nef ξ) (h' : Nef η) (l : ξ ≤ η) : 𝓕.vol ξ ≤ 𝓕.vol η := volume_eq_vol h ▸ volume_eq_vol h' ▸ volume_mono h h' l

theorem degree_mono (i) (l : ξ ≤ η) : 𝓕.degree i ξ ≤ 𝓕.degree i η := by
  classical
  simpa only [degree_apply] using inter_mul_mono l (.prod fun _ _ => .of (𝓕.nef_ruling _))

theorem Nef.degree_nonneg (h : Nef ξ) (i) : 0 ≤ 𝓕.degree i ξ := by simpa using degree_mono i h.nonneg

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem vol_smul (t : ℝ) (ξ : 𝓕.Cl) : 𝓕.vol (t • ξ) = t ^ Fintype.card ι * 𝓕.vol ξ := by simp [vol, smul_pow, mul_div_assoc]

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem vol_add (ξ η : 𝓕.Cl) : 𝓕.vol (ξ + η) =
    ∑ m ∈ .range (Fintype.card ι + 1), 𝓕.inter ((ξ : 𝓕.Chow) ^ m * (η : 𝓕.Chow) ^ (Fintype.card ι - m)) / (m ! * (Fintype.card ι - m)!) := by
  rw [vol, Cl.coe_add, add_pow, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m l => ?_
  rw [← nsmul_eq_mul', map_nsmul, nsmul_eq_mul, Nat.cast_choose _ (Finset.mem_range_succ_iff.1 l)]
  field_simp

end
end Maass.Varieties
