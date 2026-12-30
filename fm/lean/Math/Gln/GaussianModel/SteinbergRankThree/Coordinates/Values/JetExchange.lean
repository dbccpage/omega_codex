import Gln.GaussianModel.MaassForms.AdicConstants.Calculus

noncomputable section

namespace SteinbergRankThree.Coordinates.Values
open Filter GaussianFoundations Maass Maass.Adic Matrix
open scoped Kronecker

variable {σ : Scale} {F : Type} [NontriviallyNormedField F]

section
variable {ι κ ι' κ' ι'' κ'' α β : Type} [Fintype α] [Fintype β] (E : Matrix ι' α F) (J : Matrix β κ F) (V : α × β → Matrix κ' ι F)

def swapMat : Matrix (ι' × κ') (ι × κ) F := .of fun a b => ∑ t, E a.1 t.1 * J t.2 b.2 * V t a.2 b.1

theorem mul_swapMat [Fintype ι'] [Fintype κ'] (A : Matrix ι'' ι' F) (B : Matrix κ'' κ' F) :
    A ⊗ₖ B * swapMat E J V = swapMat (A * E) J fun t => B * V t := by
  ext a b
  simp only [swapMat, mul_apply, of_apply, kroneckerMap_apply]
  conv_lhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem swapMat_mulVec [Fintype ι] [Fintype κ] (x : ι × κ → F) :
    swapMat E J V *ᵥ x = fun a => ∑ s : (α × β) × κ, E a.1 s.1.1 * J s.1.2 s.2 * (V s.1 *ᵥ fun u => x (u, s.2)) a.2 := by
  ext a
  simp only [swapMat, mulVec, dotProduct, of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type (α₂ := κ)]
  exact Finset.sum_congr rfl fun t _ => by simp only [Fintype.sum_prod_type_right, mul_assoc]

end

variable {ι κ α β γ : σ → Type}

theorem null_mul {x y : ∀ i, γ i → F} (h : Moderate x) (k : Null y) : Null fun i a => x i a * y i a :=
  let ⟨C, h⟩ := h; k.mono C (h.mono fun i h r _ l a => by grw [norm_mul, h, l])

theorem moderate_mul {x y : ∀ i, γ i → F} (h : Moderate x) (k : Moderate y) : Moderate fun i a => x i a * y i a :=
  let ⟨C, h⟩ := h; k.mono C (h.mono fun i h r _ l a => by grw [norm_mul, h, l])

variable [IsUltrametricDist F] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

theorem null_sum_seq {y : ∀ i, α i → γ i → F} (h : ∀ t : ∀ i, α i, Null fun i => y i (t i)) : Null fun i a => ∑ t, y i t a := fun C => by
  have : ∀ᶠ i in σ.𝒰, ∀ t a, ‖y i t a‖ ≤ Real.exp (C * σ.N i) := by
    by_contra n
    obtain ⟨t, k⟩ := skolem.1 ((σ.𝒰.eventually_not.2 n).mono fun _ => not_forall.1)
    exact σ.𝒰.eventually_not.1 k (h t C)
  exact this.mono fun i h a => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => h t a

theorem moderate_sum_seq {y : ∀ i, α i → γ i → F} (h : ∀ t : ∀ i, α i, Moderate fun i => y i (t i)) : Moderate fun i a => ∑ t, y i t a := by
  obtain ⟨C, l⟩ : ∃ C : ℕ, ∀ᶠ i in σ.𝒰, ∀ t a, ‖y i t a‖ ≤ Real.exp (C * σ.N i) := by
    by_contra n
    obtain ⟨c, slow, k⟩ := σ.exists_slow fun C => σ.𝒰.eventually_not.2 (not_exists.1 n C)
    obtain ⟨t, k⟩ := skolem.1 (k.mono fun _ => not_forall.1)
    obtain ⟨C, l⟩ := h t
    refine σ.𝒰.eventually_not.1 k ?_
    filter_upwards [l, (tendsto_natCast_atTop_atTop.comp slow).eventually_ge_atTop C] with i l (g : C ≤ c i) a
    grw [l, g]
  exact ⟨C, l.mono fun i h a => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => h t a⟩

variable [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
  [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)] {K : Lin} [Tensor K] [Complete K] (𝒜 : Adic σ F K) (R : Chart ι) (R' : Chart κ)

theorem exists_swap (d : Disjoint R.sites R'.sites) {J : ∀ i, Matrix (α i) (ι i) F} {J' : ∀ i, Matrix (β i) (κ i) F} {E : ∀ i, Matrix (ι i) (α i) F}
    {V : ∀ i, α i × β i → Matrix (κ i) (ι i) F} (bJ : Bounded J) (bJ' : Bounded J') (bE : Bounded E) (bV : ∀ t : ∀ i, α i × β i, Bounded fun i => V i (t i))
    (hE : ∀ᶠ i in σ.𝒰, J i * E i = 1) (hV : ∀ᶠ i in σ.𝒰, ∀ t q u, (J' i * V i t) q u = if q = t.2 then J i t.1 u else 0) :
    ∀ x ∈ 𝒜.top R ⊓ 𝒜.top R', ∃ y ∈ 𝒜.top R', x - y ∈ 𝒜.ker R (Kills J) ⊔ 𝒜.ker R' (Kills J') ∧
      ∀ P Q, IsCond P → IsCond Q → (∀ (t : ∀ i, α i × β i) x, Moderate x → P x → Q fun i => V i (t i) *ᵥ x i) →
        ∀ Y, On (↑R.sites ∪ ↑R'.sites)ᶜ Y → x ∈ 𝒜.ker R P ⊔ Y → y ∈ 𝒜.ker R' Q ⊔ Y := by
  classical
  let T i := swapMat (E i) (J' i) (V i)
  have mE := bounded_iff.1 bE
  have mJ := bounded_iff.1 bJ'
  have bT : Bounded T := bounded_iff.2 <| moderate_sum_seq fun t => moderate_mul
    (moderate_mul (mE.comp fun i (p : (ι i × κ i) × ι i × κ i) => (p.1.1, (t i).1)) (mJ.comp fun i (p : (ι i × κ i) × ι i × κ i) => ((t i).2, p.2.2)))
    ((bounded_iff.1 (bV t)).comp fun i (p : (ι i × κ i) × ι i × κ i) => (p.1.2, p.2.1))
  intro x hx
  refine ⟨𝒜.op (R.tens R' d) T x, inf_le_right (a := 𝒜.top R) (𝒜.top_tens R R' d ▸ 𝒜.op_mem_top ..), ?_, ?_⟩
  · have b := Bounded.one.sub bT
    have t := (𝒜.top_tens R R' d).ge hx
    have := 𝒜.op_mem_ker (R.tens R' d) (P := fun _ => True) b (isCond_kills (bJ.kronecker bJ')) (fun x _ _ => Null.zero.congr ?_)
      ((𝒜.ker_eq_top _ fun _ _ => trivial).ge t)
    · rw [𝒜.ker_kronecker R R' d bJ bJ', 𝒜.op_sub _ .one bT] at this
      refine sup_le_sup (inf_le_left (b := 𝒜.top R')) (inf_le_right (a := 𝒜.top R)) ?_
      simpa [𝒜.op_one _ t] using this
    filter_upwards [hE, hV] with i e v
    have : J i ⊗ₖ J' i * T i = J i ⊗ₖ J' i := by
      rw [mul_swapMat, e]; ext a b; simp [swapMat, v, one_apply, Fintype.sum_prod_type, mul_comm]
    simp [Matrix.mul_sub, this]
  rintro P Q ⟨a, ba, ea⟩ ⟨b, bb, eb⟩ pres Y o m
  rw [𝒜.ker_congr R ea] at m
  rw [𝒜.ker_congr R' eb, ← 𝒜.op_one R' (inf_le_right (a := 𝒜.top R) hx)]
  obtain ⟨k, hk, y, hy, rfl⟩ := Lin.Sub.mem_sup.1 m
  refine Lin.Sub.mem_sup.2 ⟨𝒜.op (R.tens R' d) T (𝒜.op R' (fun _ => 1) k), inf_le_right (a := 𝒜.top R) ?_, _,
    𝒜.op_mem (R.tens R' d) T (by simpa using o) (𝒜.op_mem R' (fun _ => 1) (On.mono o (by simp)) hy), by simp⟩
  rw [← 𝒜.ker_right R R' d bb]
  refine 𝒜.op_mem_ker _ bT (isCond_kills (Bounded.one.kronecker bb)) (fun x m n => ?_) ((𝒜.ker_left R R' d ba).ge
    (Lin.Sub.mem_inf.2 ⟨𝒜.op_mem R' _ (On.mono (𝒜.on_ker R _) (Finset.disjoint_coe.2 d).subset_compl_right) hk, 𝒜.op_mem_top ..⟩))
  simp only [Kills, mulVec_mulVec, T, mul_swapMat, Matrix.one_mul, ↓mulVec_mulVec, swapMat_mulVec]
  refine null_sum_seq fun s => null_mul (moderate_mul (mE.comp fun i (p : ι i × κ i) => (p.1, (s i).1.1))
    (mJ.comp fun i (_ : ι i × κ i) => ((s i).1.2, (s i).2))) ?_
  have m' := m.comp fun i u => (u, (s i).2)
  have := (eb _ ((bV fun i => (s i).1).moderate m')).1 (pres _ _ m' ((ea _ m').2 ((Null.comp n fun i u => (u, (s i).2)).congr ?_)))
  · simpa using Null.comp this fun i (p : ι i × κ i) => p.2
  exact .of_forall fun i => funext fun u => by simp [kronecker_mulVec_apply, dotProduct, one_apply]

end SteinbergRankThree.Coordinates.Values
