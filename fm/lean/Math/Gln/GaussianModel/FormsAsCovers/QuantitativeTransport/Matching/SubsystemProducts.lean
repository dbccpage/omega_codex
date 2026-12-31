import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Interpolation

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Finset
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Transport (exists_perm_into odd_large)

variable {k F K κ : Type} [OpField k] [OpField F] [OpField K] [Consts k F] [Fintype κ] {A B : Set Site}

theorem exists_ev {s : K} (h : Lies (.range even) s) : ∃ t, ev t = s := by
  obtain ⟨T, sub, c, l⟩ := h.exists_countable
  obtain ⟨T, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 sub
  obtain ⟨g, e⟩ := Site.exists_extend (Set.countable_of_injective_of_countable_image even.injective.injOn c) even.injective.injOn
  exact ⟨g⁻¹ • s, (QuaternionForms.move_eq even ((l.image g⁻¹).mono (by rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; simpa [← e t m])) e).trans (by simp)⟩

theorem even_large : ¬(Set.range even).Countable := fun c => odd_large <| by
  rw [← Set.image_univ]
  exact (Set.countable_of_injective_of_countable_image even.injective.injOn (Set.image_univ ▸ c)).image odd

theorem exists_into {α : Type} [MulAction Laurent.Sym α] [Nominal α] (x : α) (c : A.Countable) (big : ¬B.Countable) :
    ∃ g : Laurent.Sym, (∀ s ∈ A, g s = s) ∧ ∃ Y, Lies Y x ∧ ∀ C, g '' (Y ∩ C) ⊆ A ∩ C ∪ B \ A := by
  obtain ⟨Y, cY, l⟩ := exists_lies x
  obtain ⟨g, fix, sub⟩ := exists_perm_into c cY big
  refine ⟨g, fix, Y, l, fun C => Set.image_subset_iff.2 fun s m => ?_⟩
  by_cases h : s ∈ A
  exacts [.inl ((fix s h).symm ▸ ⟨h, m.2⟩), .inr (sub ⟨s, ⟨m.1, h⟩, rfl⟩)]

theorem odd_apart (h : B ⊆ .range odd) : Disjoint B (even '' A) := disjoint_halves.symm.mono h (Set.image_subset_range ..)

namespace Action
variable {S : Sections k F} {j : k →ₒ K} (M : Action S j) {α : Wild F K} {s : F} {n J i : ℕ} {ε δ ω r : ℝ}

theorem one_mem (S : Sections k F) (n) : 1 ∈ S.sec n := by simpa using S.const n 1

theorem mul_const (m : s ∈ S.sec n) (a) : M.π n (s * emb k F a) = M.π n s * ev (j a) := M.const a ▸ M.mul m (S.const 0 a)

theorem sum {s : κ → F} (m : ∀ a, s a ∈ S.sec n) : M.π n (∑ a, s a) = ∑ a, M.π n (s a) := by
  simpa [-map_sum] using map_sum (AddMonoidHom.mk' (fun s : S.sec n => M.π n s) fun s t => M.add s.2 t.2) (fun a => ⟨s a, m a⟩) univ

theorem commute_ev {g : K} (h : Lies M.T g) (c : K) : Commute g (ev c) := ((h.mono M.subset).apart (lies_ev c) disjoint_halves.symm).commute

def HasSmall (δ ε : ℝ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃n : ℕ⦄ ⦃s : κ → F⦄, (∀ a, s a ∈ S.sec 4) → ∀ (A : Matrix (Fin n) κ k) ⦃y : F⦄, ‖y‖ ≤ δ →
  (∀ c : κ → k, (∀ v, ∑ a, A v a * c a = 0) → y ∣ ∑ a, s a * emb k F (c a)) →
    ∃ z : K, ‖z‖ ≤ ε ∧ ∀ x : κ → K, (∀ v, ∑ a, ev (j (A v a)) * x a = 0) → z ∣ ∑ a, M.π 4 (s a) * x a

variable {M} (h : M.Steady α J ω)
include h

theorem Steady.le_sum {s : κ → F} {i : κ → ℕ} {c : κ → K} {c₀ : K} (l : n ≤ 4) (m : ∀ a, s a ∈ S.sec n ∧ i a ≤ J)
    (u : IsUnit (∑ a, α.f (s a * S.ξ ^ i a) * α.c (c a) + α.c c₀)) : 1 - ω - ‖c₀‖ ≤ ‖∑ a, M.π n (s a) * (M.x ^ i a * M.y ^ (J - i a)) * ev (c a)‖ := by
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' l
  have up a : s a ∈ S.sec 4 := by simpa [e] using S.mul (one_mem S d) (m a).1
  have eq a : M.π 4 (s a) = M.π d 1 * M.π n (s a) := by simpa [e] using M.mul (one_mem S d) (m a).1
  have := h (Option κ) (·.elim 1 s) (·.elim 0 i) (·.elim c₀ c) (Option.rec ⟨one_mem S 4, J.zero_le⟩ fun a => ⟨up a, (m a).2⟩)
    (by simpa [Fintype.sum_option, add_comm] using u)
  simp only [Fintype.sum_option, Option.elim, eq, mul_assoc (M.π d 1), ← mul_sum] at this
  linarith [this.trans (norm_add_le_of_le (rank_mul_le_right ..) (rank_mul_le_right ..)), norm_hom ev c₀]

theorem Steady.le_norm [Serves k F] (l : n ≤ 4) (m : s ∈ S.sec n) (le : i ≤ J) : ‖s‖ - ω ≤ ‖M.π n s * M.y ^ i‖ := by
  obtain ⟨c, small, u⟩ := exists_isUnit_add (K := k) s
  have := h.le_sum (κ := Unit) (s := fun _ => s + emb k F c) (i := 0) (c := 1) (c₀ := 0) l (fun _ => ⟨add_mem m (S.const ..), J.zero_le⟩)
    (by simpa using u.map α.f)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have e := M.mul_const (one_mem S n) c
  simp only [one_mul] at e
  simp only [Fintype.sum_unique, Pi.zero_apply, pow_zero, one_mul, Nat.sub_zero, Pi.one_apply, map_one, mul_one, M.add m (S.const ..), e, add_mul, pow_add,
    ← mul_assoc, norm_zero] at this
  linarith [this.trans (norm_add_le_of_le (rank_mul_le_left ..) (((rank_mul_le_left ..).trans (rank_mul_le_left ..)).trans (rank_mul_le_right ..))),
    norm_hom ev (j c), j.rank_map c]

theorem Steady.exists_small [Serves k F] (den : S.HasDenominators ε δ) {s : κ → F} (m : ∀ a, s a ∈ S.sec 4) (A : Matrix (Fin n) κ k) {y : F} (l : ‖y‖ ≤ δ)
    (ker : ∀ c : κ → k, (∀ v, ∑ a, A v a * c a = 0) → y ∣ ∑ a, s a * emb k F (c a)) :
    ∃ z : K, ‖z‖ ≤ 2 * ε + ω ∧ ∀ x : κ → K, (∀ v, ∑ a, ev (j (A v a)) * x a = 0) → z ∣ ∑ a, M.π 4 (s a) * x a := by
  classical
  obtain ⟨C, zero, span⟩ : ∃ C : Matrix κ κ k, A * C = 0 ∧ ∀ x : κ → K, (∀ v, ∑ a, ev (j (A v a)) * x a = 0) → ∀ a, ∑ b, ev (j (C a b)) * x b = x a := by
    obtain ⟨B, e, -⟩ := QuaternionForms.Mx.regular A
    refine ⟨1 - B * A, by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e], fun x z a => ?_⟩
    simp only [Matrix.sub_apply, map_sub, sub_mul, sum_sub_distrib, Matrix.mul_apply, map_sum, map_mul, sum_mul, mul_assoc]
    rw [sum_comm]; simp [← mul_sum, z, Matrix.one_apply, apply_ite]
  have mem b a : s a * emb k F (C a b) ∈ S.sec 4 := S.mul (m a) (S.const 0 _)
  obtain ⟨σ, mσ, big, b, mb, c, small, main⟩ := den (univ.image fun b => ∑ a, s a * emb k F (C a b)) y l <|
    forall_mem_image.2 fun b _ => ⟨sum_mem fun a _ => mem b a, ker _ fun v => congrFun₂ zero v b⟩
  obtain ⟨τ, -, near⟩ := exists_near_inverse (M.π 4 σ)
  obtain ⟨z, p, q, le⟩ := exists_gcd (τ * (M.π 4 b * ev (j c))) (1 - τ * M.π 4 σ)
  refine ⟨z, ?_, fun x e => ?_⟩
  · have := h.le_norm le_rfl mσ J.zero_le
    rw [pow_zero, mul_one] at this
    linarith [(rank_mul_le_right τ _).trans (rank_mul_le_right (M.π 4 b) (ev (j c))), norm_hom ev (j c), j.rank_map c]
  simp +singlePass only [← span x e]
  simp only [mul_sum, ← mul_assoc, ← M.mul_const (m _)]
  rw [sum_comm]
  refine dvd_sum fun i _ => ?_
  obtain ⟨a, ma, eq⟩ := main _ (mem_image_of_mem _ (mem_univ i))
  replace eq := congrArg (M.π (4 + 4)) eq
  rw [M.mul mσ (sum_mem fun a _ => mem i a), M.mul (m := 4) (S.mul mb (S.const 0 c)) ma, M.mul_const mb] at eq
  rw [← sum_mul, ← M.sum (mem i)]
  generalize M.π 4 (∑ a, s a * emb k F (C a i)) = w at eq
  rw [show w = τ * (M.π 4 b * ev (j c)) * M.π 4 a + (1 - τ * M.π 4 σ) * w by rw [mul_assoc τ, ← eq]; noncomm_ring]
  exact (dvd_add ((Dvd.intro _ p).mul_right _) ((Dvd.intro _ q).mul_right _)).mul_right _

theorem Steady.generates (cM : M.T.Countable) {s : κ → F} {i : κ → ℕ} (m : ∀ a, s a ∈ S.sec 1 ∧ i a ≤ J) (cA : A.Countable) (o : Lies A s) (n : ℕ)
    (low : ∀ B : Fin n → κ → K, ∃ (c : κ → K) (c₀ : K), (∀ v, ∑ a, B v a * c a = 0) ∧ ‖c₀‖ ≤ ε ∧ IsUnit (∑ a, α.f (s a * S.ξ ^ i a) * α.c (c a) + α.c c₀)) :
    ∃ (γ : K) (c : κ → K), Lies (.range odd) γ ∧ Lies (Set.range odd ∪ even '' A) c ∧ ‖γ‖ ≤ (n + 1 : ℝ)⁻¹ ∧
      letI σ := ∑ a, M.π 1 (s a) * (M.x ^ i a * M.y ^ (J - i a)) * (γ * c a); 1 - ω - ε ≤ ‖σ‖ ∧ ∀ g, M.IsEnd g → Commute g σ := by
  obtain ⟨u, e⟩ : ∃ u : κ → K, ∀ a, M.π 1 (s a) * (M.x ^ i a * M.y ^ (J - i a)) = u a := ⟨_, fun _ => rfl⟩
  have lies a : Lies (M.T ∪ even '' A) (u a) := e a ▸ (lying K _).mul_mem (M.lies (m a).1 (o.apply a))
    (Lies.mono ((lying K M.T).mul_mem (pow_mem M.lies_x _) (pow_mem M.lies_y _)) Set.subset_union_left)
  have cU := cM.union (cA.image even)
  obtain ⟨γ, c, off, small, big, com⟩ := exists_generator (r := 1 - ω - ε) (cA.image even) cM (odd_apart M.subset).symm lies n fun B l => by
    obtain ⟨g, fix, Y, k, sub⟩ := exists_into B cU even_large
    choose C eq using fun v a => exists_ev (((((k.inter l).apply v).apply a).image g).mono ((sub _).trans (by grind)))
    obtain ⟨c, c₀, zero, small, unit⟩ := low C
    refine ⟨fun a => g⁻¹ • ev (c a), lies_pi.2 fun a => ((lies_ev _).image _).mono ?_, fun v => ?_, ?_⟩
    · rintro _ ⟨t, m, rfl⟩ n
      exact Set.disjoint_left.1 disjoint_halves m (M.subset (by have := fix _ (.inl n); rw [← this] at n; simpa using n))
    · simpa [eq, smul_sum] using congrArg (g⁻¹ • ev ·) (zero v)
    have := h.le_sum (by simp) m unit
    simp only [e] at this
    refine le_trans (by linarith) (this.trans_eq ?_)
    rw [show ∑ a, u a * ev (c a) = g • ∑ a, u a * g⁻¹ • ev (c a) by simp [smul_sum, (lies _).fixed fix]]; simp
  obtain ⟨g, fix, Y, k, sub⟩ := exists_into (γ, c) cU odd_large
  rw [lies_prod] at k
  have eq : ∑ a, u a * (g • γ * (g • c) a) = g • ∑ a, u a * (γ * c a) := by simp [smul_sum, (lies _).fixed fix]
  have T := M.subset
  refine ⟨g • γ, g • c, ((k.1.inter off).image g).mono ((sub _).trans (by grind)), ((k.2.inter k.2).image g).mono ((sub _).trans (by grind)), by simpa, ?_⟩
  simp only [e, eq]
  refine ⟨by simpa using big, fun f k => ?_⟩
  rw [← k.lies.fixed fun t m => fix t (.inl m)]
  exact (com f k.lies fun a => e a ▸ (k.π (m a).1).mul_right ((k.x.pow_right _).mul_right (k.y.pow_right _))).map (MulSemiringAction.toRingHom _ _ g)

end Action
end FormsAsCovers.Rate.Match
