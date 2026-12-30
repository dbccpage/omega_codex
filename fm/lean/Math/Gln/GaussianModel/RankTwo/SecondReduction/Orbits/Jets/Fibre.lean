import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Moduli

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' α : Type} [Finite κ] [Finite κ'] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a b m t ε : ℝ} {f : τ → Qbar[X]} {A B : α → K.Sub Unit} {D D' : α →₀ ℝ}

theorem mass_eq_sum {s : Finset α} (h : D.support ⊆ s) : mass D = ∑ k ∈ s, D k := sum_subset h (by simp)

theorem mass_nonneg (z : 0 ≤ D) : 0 ≤ mass D := sum_nonneg fun k _ => z k

@[simp] theorem mass_add (D D' : α →₀ ℝ) : mass (D + D') = mass D + mass D' := Finsupp.sum_add_index' (h := fun _ x => x) (fun _ => rfl) fun _ _ _ => rfl

theorem mass_mono (l : D ≤ D') : mass D ≤ mass D' := by linarith [mass_add D (D' - D) ▸ congrArg mass (add_sub_cancel D D'), mass_nonneg (sub_nonneg.2 l)]

theorem le_mass (z : 0 ≤ D) (k) : D k ≤ mass D := by
  classical exact mass_eq_sum (subset_insert k _) ▸ single_le_sum (fun k _ => z k) (mem_insert_self ..)

theorem le_card_ceil (a : ℝ) : a ≤ Nat.card (Fin ⌈a⌉₊) := by simpa using Nat.le_ceil a

variable [PolyClosed R] [Q.Linear]

theorem Ordinary.rk_cond {Y : K.Sub Unit} (q : IsMonic R Q f t) (l : t ≤ Nat.card κ) (o : On 𝒜.sitesᶜ Y) :
    rk (𝒜.cond κ f Y) = Nat.card κ - t * (1 - rk Y) := by
  have : (𝒜.rem κ f).range = 𝒜.polys κ t := le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.rem_mem_polys q x))
    fun x h => Lin.Map.mem_image.2 ⟨x, trivial, 𝒜.rem_of_mem q h⟩
  rw [Acts.cond, Lin.Map.rk_preimage, this, excess_eq_rank_sub_rank_inf₂, rk_inf_pow ⟨_, 𝒜.on_polys, o⟩, 𝒜.rk_polys q.nonneg l]; ring

theorem Ordinary.on_deep : On 𝒜.sites (𝒜.res.deep κ a) := (𝒜.on_res_oper (.jet .zero _)).preimage (Class.bot _)

namespace Row
variable (x : Row α 𝒜)

omit [Q.Linear] in
theorem pt_mem (k) : (fun i => C (x.pt k i)) ∈ powerSeqs R := fun _ s => by simpa using Planes.IsPoly.const (x.powers k s)

theorem sub_pow (j k) : R fun i => (x.pt j i - x.pt k i) ^ Q i := by
  simpa only [Pi.sub_apply, ← C_sub, ← C_pow, coeff_C_zero] using (sub_mem (x.pt_mem j) (x.pt_mem k) (Width.Linear.short (Q := Q))).coeffs fun _ => 0

theorem isMonic_root (k) (z : 0 ≤ ε) : IsMonic R Q (x.root k ε) ε := isMonic_pow (x.pt_mem k) (Q.ratio_len z)

def equation (D : α →₀ ℝ) (i : τ) : Qbar[X] := ∏ k ∈ D.support, x.root k (D k) i

theorem isMonic_equation (z : 0 ≤ D) : IsMonic R Q (x.equation D) (mass D) := .prod fun k _ => x.isMonic_root k (z k)

theorem vanishes (z : 0 ≤ D) : Vanishes 𝒜.res (x.equation D) (mass D) := .prod fun k _ => vanishes_pow _ (x.pt_mem k) (fun _ => x.small k) (z k)

omit [PolyClosed R] [Q.Linear] in
theorem mem_relations {y} : y ∈ x.relations κ A D ↔ ∀ k ∈ D.support, 𝒜.rem κ (x.root k (D k)) y ∈ (A k).pow κ := by
  simp only [relations, Acts.cond, Lin.Sub.mem_finsetInf, Lin.Map.mem_preimage]

omit [PolyClosed R] [Q.Linear] in
theorem relations_mono (l : A ≤ B) : x.relations κ A D ≤ x.relations κ B D := fun _ h =>
  x.mem_relations.2 fun k m => Lin.Sub.mem_pow.2 fun i => l k (Lin.Sub.mem_pow.1 (x.mem_relations.1 h k m) i)

theorem relations_anti (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D) (l : D ≤ D') : x.relations κ A D' ≤ x.relations κ A D := fun y h =>
  x.mem_relations.2 fun k m => by
    rw [← 𝒜.rem_rem (x.isMonic_root k (z k)) (x.isMonic_root k (z.trans l k)) (.of_forall fun i => pow_dvd_pow _ (Q.len_mono (l k) i))]
    exact 𝒜.oper_mem (x.isMonic_root k (z k)).rem (𝒜.stable (o k))
      (x.mem_relations.1 h k (Finsupp.mem_support_iff.2 (((z k).lt_of_ne' (Finsupp.mem_support_iff.1 m)).trans_le (l k)).ne'))

theorem on_relations {S} (o : ∀ k, On S (A k)) (z : 0 ≤ D) : On (𝒜.sites ∪ S) (x.relations κ A D) :=
  Class.finsetInf _ fun k _ => Class.HasMap.preimage (On.inl (𝒜.on_oper (x.isMonic_root k (z k)).rem)) (Class.pow _ (On.inr (o k)))

theorem rk_relations (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) :
    rk (x.relations κ A D) = Nat.card κ - ∑ k ∈ D.support, D k * (1 - rk (A k)) := by
  have q k := x.isMonic_root k (z k)
  unfold relations; unfold mass at l
  generalize D.support = s at l
  induction s using cons_induction with
  | empty => simp
  | cons j s n ih =>
    rw [sum_cons] at l
    have q' := IsMonic.prod (s := s) fun k _ => q k
    have c := (Coprime.prod (s := s) (f := x.root j (D j)) (fun k _ => (q k).poly) fun k m => coprime_pow 𝒜.toActs (x.pt_mem j) (x.pt_mem k)
      ⟨x.sub_pow j k, (Lin.Map.injective_iff_surjective _ rfl).1 (x.apart (ne_of_mem_of_not_mem m n).symm)⟩ ..).ker_sup_ker (q j) q' l
    have e : 𝒜.cond κ (x.root j (D j)) (A j) ⊔ (s.inf fun k => 𝒜.cond κ (x.root k (D k)) (A k)) = ⊤ := by
      refine top_unique (c.ge.trans (sup_le_sup (Lin.Map.preimage_mono _ bot_le) (Finset.le_inf fun k m y h => ?_)))
      rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h
      rw [Acts.cond, Lin.Map.mem_preimage, ← 𝒜.rem_rem (q k) q' (.of_forall fun i => dvd_prod_of_mem (fun k => x.root k (D k) i) m), h]; simp
    have := e ▸ rk_sup_add_inf (𝒜.cond κ (x.root j (D j)) (A j)) (s.inf fun k => 𝒜.cond κ (x.root k (D k)) (A k))
    rw [rk_top, ih (by linarith [(q j).nonneg]), 𝒜.rk_cond (q j) (by linarith [q'.nonneg]) (o j)] at this
    rw [inf_cons, sum_cons]; linarith

section
variable (z : 0 ≤ D) (l : mass D ≤ Nat.card κ)
include z l

theorem deep_le_red : 𝒜.res.deep κ (mass D) ≤ ValuedField.red (x.relations κ A D) := by
  have q := x.isMonic_equation z
  have e : ValuedField.red (𝒜.rem κ (x.equation D)).ker = 𝒜.res.deep κ (mass D) := by
    refine eq_of_le_of_rk_le ?_ ?_
    · simpa [← (x.vanishes z).ker_rem q l] using! red_le_preimage (𝒜.red_oper (κ := κ) (κ' := κ) q.rem) (Z := ⊥) le_rfl
    · rw [𝒜.res.rk_deep q.nonneg, min_eq_left l, ← 𝒜.rk_multiples q l le_rfl, Spec.rk_eq]; exact rk_mono inf_le_right
  refine e ▸ Lax.mono _ fun y h => x.mem_relations.2 fun k m => ?_
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h
  rw [← 𝒜.rem_rem (x.isMonic_root k (z k)) q (.of_forall fun i => dvd_prod_of_mem (fun k => x.root k (D k) i) m), h]; simp

variable (o : ∀ k, On 𝒜.sitesᶜ (A k))
include o

theorem times_mem_red (p : IsPoly R f) {y} (h : y ∈ ValuedField.red (x.relations κ' A D)) : 𝒜.res.times κ' κ f y ∈ ValuedField.red (x.relations κ A D) := by
  have q := x.isMonic_equation z
  rw [← sub_add_cancel (𝒜.res.times κ' κ f y)]
  refine add_mem (x.deep_le_red z l ((x.vanishes z).sub_mem q (.mul p) y)) (𝒜.oper_mem_red (q.rem.comp (.mul p)) (fun y h => x.mem_relations.2 fun k m => ?_) h)
  have r := x.isMonic_root k (z k)
  convert 𝒜.oper_mem (κ' := κ) (r.rem.comp (.mul p)) (𝒜.stable (o k)) (x.mem_relations.1 h k m) using 1
  rw [rem_oper_rem _ (.mul p) r q (fun i => dvd_prod_of_mem (fun k => x.root k (D k) i) m) l, 𝒜.oper_rem (r.rem.comp (.mul p)) r]
  exact DFunLike.congr_fun (𝒜.oper_congr (r.rem.comp (.mul p)) (.of_forall fun i p => modByMonic_eq_of_dvd_sub (r.1 i)
    (mul_sub (f i) .. ▸ (dvd_sub_comm.1 (dvd_modByMonic_sub ..)).mul_left _))) y

theorem isIdeal_red : 𝒜.res.IsIdeal (ValuedField.red (x.relations κ A D)) := fun _ p _ => x.times_mem_red z l o p

theorem window_eq (ha : 0 ≤ a) (hm : 0 ≤ m) (l' : m ≤ Nat.card κ') : x.window κ' A D a m = 𝒜.res.window κ' (ValuedField.red (x.relations κ A D)) a m := by
  have h {μ ν : Type} [Finite μ] [Finite ν] (l : mass D ≤ Nat.card μ) (n : mass D ≤ Nat.card ν) :
      𝒜.res.window κ' (ValuedField.red (x.relations μ A D)) a m ≤ 𝒜.res.window κ' (ValuedField.red (x.relations ν A D)) a m := fun _ w => by
    simpa [Acts.times] using 𝒜.res.times_mem_window (fun _ p _ => x.times_mem_red z n o p) ((𝒜.res.deep_anti l).trans (x.deep_le_red z n)) ha le_rfl hm l' .one w
  exact (h (le_card_ceil _) l).antisymm (h l (le_card_ceil _))

theorem count_eq (ha : 0 ≤ a) : x.count A D a = 𝒜.res.count (ValuedField.red (x.relations κ A D)) a := by
  simpa [window, count, 𝒜.res.rk_window _ le_rfl ha (le_card_ceil a)] using congrArg rk (x.window_eq z l o le_rfl ha (le_card_ceil a))

end

variable (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D)
include o z

theorem isIdeal_fibre : 𝒜.res.IsIdeal (x.fibre A D) := x.isIdeal_red z (le_card_ceil _) o

theorem count_of_mass_le (l : mass D ≤ a) : x.count A D a = ∑ k ∈ D.support, D k * (1 - rk (A k)) := by
  rw [count, Acts.count_eq, fibre, sup_of_le_left ((𝒜.res.deep_anti l).trans (x.deep_le_red z (le_card_ceil _))), Spec.rk_eq,
    x.rk_relations o z (le_card_ceil _), sub_sub_cancel]

theorem window_anti (l : D ≤ D') (ha : 0 ≤ a) (hm : 0 ≤ m) (l' : m ≤ Nat.card κ) : x.window κ A D' a m ≤ x.window κ A D a m := by
  rw [x.window_eq z ((mass_mono l).trans (le_card_ceil _)) o ha hm l']; exact 𝒜.res.window_mono (Lax.mono _ (x.relations_anti o z l))

theorem count_mono (l : D ≤ D') (ha : 0 ≤ a) : x.count A D a ≤ x.count A D' a := by
  rw [x.count_eq z ((mass_mono l).trans (le_card_ceil _)) o ha]; exact 𝒜.res.count_mono (Lax.mono _ (x.relations_anti o z l)) le_rfl

theorem excess_relations_le (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (l : mass D ≤ Nat.card κ) :
    exc (x.relations κ A D) (x.relations κ B D) ≤ ∑ k ∈ D.support, D k * exc (A k) (B k) := by
  refine (excess_mono₃ le_rfl (x.relations_mono (inf_le_right (a := A)))).trans_eq ?_
  rw [excess_of_ge₂ (x.relations_mono inf_le_left), x.rk_relations o z l, x.rk_relations (A := A ⊓ B) (fun k => Class.inf _ (o k) (o' k)) z l,
    sub_sub_sub_cancel_left, ← sum_sub_distrib]
  simp [excess_eq_rank_sub_rank_inf₂, ← mul_sub]

theorem count_le_add (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (h : ∀ k ∈ D.support, exc (A k) (B k) ≤ ε) (a) : x.count B D a ≤ x.count A D a + mass D * ε := by
  refine (𝒜.res.count_le_add _ (x.fibre A D) a).trans (add_le_add_right ((Spec.excess_spec_le ..).trans ((x.excess_relations_le o z o' (le_card_ceil _)).trans ?_)) _)
  rw [mass, sum_mul]; exact sum_le_sum fun k m => mul_le_mul_of_nonneg_left (h k m) (z k)

end Row
end RankTwoForms.Integers.Orbits
