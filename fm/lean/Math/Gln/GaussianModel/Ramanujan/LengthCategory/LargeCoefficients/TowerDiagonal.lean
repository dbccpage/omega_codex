import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.CoefficientRing

noncomputable section
namespace RamanujanBound.Enlarge
open CategoryTheory Limits Filter Topology
open scoped ENNReal Classical

theorem exists_seq {σ : ℕ → Type} (s₀ : σ 0) {r : ∀ n, σ n → σ (n + 1) → Prop} (h : ∀ n s, ∃ s', r n s s') :
    ∃ s : ∀ n, σ n, ∀ n, r n (s n) (s (n + 1)) := by
  choose q h using h
  exact ⟨fun n => Nat.rec s₀ q n, fun n => h n _⟩

variable {K : Type} [Field K] {B : Type*} [Category.{0} B] [Abelian B]

theorem finite_tower {X : ℕ → B} {Y : B} (t : ∀ n, X (n + 1) ⟶ X n) (T : ∀ n, X n ⟶ Y) (w : ∀ n, t n ≫ T n = T (n + 1)) (j : ℕ) :
    ∃ g : ∀ n, X j ⟶ X n, g j = 𝟙 _ ∧ ∀ n < j, g (n + 1) ≫ t n = g n ∧ g n ≫ T n = T j := by
  induction j with
  | zero => exact ⟨Function.update 0 0 (𝟙 _), by simp⟩
  | succ j ih =>
    obtain ⟨g, a, b⟩ := ih
    refine ⟨Function.update (fun n => t j ≫ g n) (j + 1) (𝟙 _), by simp, fun n h => ?_⟩
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · simp [a, w]
    · simp [h.ne, l.ne, b n l, w]

variable [Linear K B] [ELength B] {ι : Type} {P : ι → B} {a b c : ℕ → ι} {M N : Type} [AddCommGroup M] [Module (Alg K P) M] [AddCommGroup N]
  [Module (Alg K P) N]

theorem limCor_comp_le (f : Maps P a b) (g : Maps P b c) : limCor (fun i => f i ≫ g i) ≤ limCor f + limCor g :=
  le_of_tendsto_of_tendsto' (tendsto_cor _) ((tendsto_cor f).add (tendsto_cor g)) fun _ => cor_comp_le ..

variable (K) in
theorem diagonal {a : ℕ → ℕ → ι} (t : ∀ n, Maps P (a (n + 1)) (a n)) (T : ∀ n, Maps P (a n) b) (w : ∀ n i, t n i ≫ T n i = T (n + 1) i) {C : ℝ≥0∞}
    (l : ∀ n, limCor (T n) < C) :
    ∃ (c : ℕ → ι) (G : Maps P c b) (g : ℕ → Alg K P), limCor G ≤ C ∧ (∀ n, g (n + 1) * ρ K (t n) = g n) ∧ ∀ n, g n * ρ K (T n) = ρ K G := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, ∀ n, ∀ᶠ i in 𝒰, n < j i ∧ cor (T (j i) i) ≤ C := ⟨fun i => Nat.findGreatest (fun j => cor (T j i) ≤ C) i, fun n => by
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop n), (tendsto_cor _).eventually_le_const (l (n + 1))] with i a b
    exact ⟨Nat.le_findGreatest a b, Nat.findGreatest_spec (P := fun j => cor (T j i) ≤ C) a b⟩⟩
  choose g _ h using fun i => finite_tower (X := fun n => P (a n i)) (t · i) (T · i) (w · i) (j i)
  refine ⟨fun i => a (j i) i, fun i => T (j i) i, fun n => ρ K (a := fun i => a (j i) i) (b := a n) fun i => g i n,
    le_of_tendsto (tendsto_cor _) ((hj 0).mono fun _ => And.right), fun n => ?_, fun n => ?_⟩ <;> rw [ρ_mul]
  · exact ρ_congr K ((hj n).mono fun i e => (h i n e.1).1)
  · exact ρ_congr K ((hj n).mono fun i e => (h i n e.1).2)

theorem exists_killer {x : M} {C δ : ℝ≥0∞} (l : order K P b x ≤ C) (fin : C ≠ ⊤) (p : 0 < δ) : ∃ k : Killer K P b x, limCor k.f ≤ C + δ :=
  (iInf_lt_iff.1 (l.trans_lt (ENNReal.lt_add_right fin p.ne'))).imp fun _ => le_of_lt

theorem order_add_le (h : Closed P) (φ : M →ₗ[Alg K P] N) (x : M) (f : Maps P a b) (z : ρ K f • φ x = 0) :
    order K P a (ρ K f • x) + order K P b (φ x) ≤ order K P b x := by
  refine le_iInf fun ⟨c, k, hk⟩ => ?_
  choose d q hq using fun i => h (a i) (c i) _ (𝟙 _) inferInstance
  choose t u v w l using fun i => h.pullback (k i) (f i) (cokernel.π (biprod.desc (f i) (k i)))
    (by rw [← biprod.inr_desc_assoc (f i) (k i), cokernel.condition, comp_zero]) (by rw [← biprod.inl_desc_assoc (f i) (k i), cokernel.condition, comp_zero])
  refine (add_le_add (order_le v ?_) (order_le (fun i => q i ≫ biprod.desc (f i) (k i)) ?_)).trans
    (le_of_tendsto_of_tendsto' ((tendsto_cor _).add (tendsto_cor _)) (tendsto_cor k) fun i =>
      le_trans (add_le_add le_rfl ((cor_comp_le ..).trans (by rw [hq, zero_add]; rfl))) (l i))
  · rw [smul_smul, ρ_mul, ← funext w, ← ρ_mul, mul_smul, hk, smul_zero]
  · simp only [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc]
    rw [ρ_add, ← ρ_mul, ← ρ_mul, add_smul, mul_smul, mul_smul, z, ← map_smul, hk]; simp

theorem total_le_iSup_quot (h : Closed P) (N : ℕ → Submodule (Alg K P) M) (anti : Antitone N) (bot : ⨅ n, N n = ⊥) :
    total K P M ≤ ⨆ n, total K P (M ⧸ N n) := by
  refine iSup_le (Prod.forall.2 fun b x => ENNReal.le_of_forall_pos_le_add fun ε hε fin => ?_)
  obtain ⟨δ, p, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have le (n : ℕ) : order K P b ((N n).mkQ x) ≤ ⨆ n, total K P (M ⧸ N n) := le_iSup_of_le n (le_total ..)
  let σ (n : ℕ) := {k : Killer K P b ((N n).mkQ x) // limCor k.f ≤ order K P b ((N n).mkQ x) + ∑ k ∈ .range (n + 1), δ k}
  have step (n : ℕ) (s : σ n) : ∃ (s' : σ (n + 1)) (t : Maps P s'.1.a s.1.a), ∀ i, t i ≫ s.1.f i = s'.1.f i := by
    have o : _ + order K P b ((N n).mkQ x) ≤ _ := order_add_le h (Submodule.factor (anti n.le_succ)) ((N (n + 1)).mkQ x) s.1.f s.1.kills
    obtain ⟨k, l⟩ := exists_killer le_rfl ((le_self_add.trans (o.trans (le _))).trans_lt fin).ne (p (n + 1))
    refine ⟨⟨⟨k.a, fun i => k.f i ≫ s.1.f i, by rw [← ρ_mul, mul_smul, k.kills]⟩, ?_⟩, k.f, fun _ => rfl⟩
    refine ((limCor_comp_le ..).trans (add_le_add l s.2)).trans ?_
    rw [add_add_add_comm, Finset.sum_range_succ_comm δ (n + 1)]; exact add_le_add o le_rfl
  obtain ⟨k, l⟩ := exists_killer le_rfl ((le 0).trans_lt fin).ne (p 0)
  obtain ⟨s, hs⟩ := exists_seq (σ := σ) ⟨k, by simpa using l⟩ step
  choose t w using hs
  obtain ⟨c, G, g, l, -, e⟩ := diagonal K t (fun n => (s n).1.f) w fun n =>
    ((s n).2.trans (add_le_add (le n) (ENNReal.sum_le_tsum _))).trans_lt (ENNReal.add_lt_add_left fin.ne hδ)
  refine (order_le G (bot.le (Submodule.mem_iInf _ |>.2 fun n => (N n).ker_mkQ.le ?_))).trans l
  rw [LinearMap.mem_ker, map_smul, ← e n, mul_smul, (s n).1.kills, smul_zero]

theorem total_limOne_le (M : ℕ → ModuleCat.{0} (Alg K P)) (f : ∀ n, M (n + 1) →ₗ[Alg K P] M n) (A : Submodule (Alg K P) (∀ n, M n))
    (hA : ∀ x : ∀ n, M n, (fun n => x n - f n (x (n + 1))) ∈ A) : total K P ((∀ n, M n) ⧸ A) ≤ ∑' n, total K P (M n ⧸ (f n).range) := by
  refine iSup_le (Prod.forall.2 fun b y => ENNReal.le_of_forall_pos_le_add fun ε hε fin => ?_)
  obtain ⟨y, rfl⟩ := A.mkQ_surjective y
  obtain ⟨δ, p, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  let σ (n : ℕ) := M n × Σ a, {T : Maps P a b // limCor T ≤ ∑ k ∈ .range n, (total K P (M k ⧸ (f k).range) + δ k)}
  have step (n : ℕ) (s : σ n) : ∃ (s' : σ (n + 1)) (t : Maps P s'.2.1 s.2.1),
      (∀ i, t i ≫ s.2.2.1 i = s'.2.2.1 i) ∧ f n s'.1 = ρ K t • (s.1 - ρ K s.2.2.1 • y n) := by
    obtain ⟨z, a, T, hT⟩ := s
    obtain ⟨k, l⟩ := exists_killer (le_total a ((f n).range.mkQ (z - ρ K T • y n))) (ENNReal.ne_top_of_tsum_ne_top fin.ne n) (p n)
    obtain ⟨z', e⟩ : ρ K k.f • (z - ρ K T • y n) ∈ (f n).range := (Submodule.Quotient.mk_eq_zero _).1 k.kills
    exact ⟨⟨z', k.a, fun i => k.f i ≫ T i, by rw [Finset.sum_range_succ_comm]; exact (limCor_comp_le ..).trans (add_le_add l hT)⟩, k.f, fun _ => rfl, e⟩
  obtain ⟨s, hs⟩ := exists_seq (σ := σ) ⟨0, b, fun _ => 𝟙 _, le_of_tendsto' (tendsto_cor _) (by simp)⟩ step
  choose t w z using hs
  obtain ⟨c, G, g, l, e₁, e₂⟩ := diagonal K t (fun n => (s n).2.2.1) w fun n =>
    (((s n).2.2.2.trans (ENNReal.sum_le_tsum _)).trans ENNReal.tsum_add.le).trans_lt (ENNReal.add_lt_add_left fin.ne hδ)
  refine (order_le G ((Submodule.Quotient.mk_eq_zero A (x := ρ K G • y)).2 ?_)).trans l
  convert hA fun n => g n • (s n).1 using 2 with n
  simp only [map_smul, z, smul_smul, e₁]; simp [smul_sub, smul_smul, e₂]

variable (K) in
abbrev Closed.bigLength [Nonempty ι] (h : Closed P) : BigLength (Alg K P) where
  elen M := total K P M
  elength_zero z := nonpos_iff_eq_zero.1 (iSup_le fun _ =>
    (order_le (fun _ => 𝟙 _) ((ModuleCat.subsingleton_of_isZero z).elim ..)).trans (le_of_tendsto' (tendsto_cor _) (by simp)))
  elength_add S s := le_antisymm (total_le_add ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 s.exact))
    (add_le_total h S.moduleCat_zero_apply s.moduleCat_injective_f s.moduleCat_surjective_g)
  elength_le_iSup_fg M := iSup_le fun ⟨b, x⟩ => le_iSup₂_of_le _ (Submodule.fg_span_singleton x)
    ((le_total b (⟨x, Submodule.mem_span_singleton_self x⟩ : Alg K P ∙ x)).trans' (le_iInf fun k => by exact order_le k.f (congrArg Subtype.val k.kills)))
  elength_pi_le := total_pi_le h
  elength_le_iSup_quot _ := total_le_iSup_quot h
  elength_limOne_le M f := total_limOne_le M f _ fun x => ⟨x, rfl⟩

end RamanujanBound.Enlarge
