import Gln.GaussianModel.RankTwo.Square.Reciprocity.CongruentSubspaces
import Gln.GaussianModel.RankTwo.Square.Interpolation.MarkedPolynomials

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι α : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor)

theorem rk_marked_le_jets [Q.Division] {s : Finset α} {φ ψ w} {B : α → L.Sub ι} (p : Profile ψ) (q : 0 < mass ψ) (z : 0 ≤ w) (l : w + mass ψ ≤ F.width)
    (h : ∀ a ∈ s, Profile (φ a) ∧ φ a ⊓ ψ = 0 ∧ On F.sitesᶜ (B a)) : rk (F.marked s φ B w) ≤ F.jets ψ (F.marked s φ B w) ⊥ := by
  have key (k : ℕ) : F.width * rk (F.marked s φ B w) ≤ F.width * rk (F.marked s φ B (w - k * mass ψ)) + k * mass ψ * F.jets ψ (F.marked s φ B w) ⊥ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : w - k * mass ψ ≤ w := sub_le_self _ (by positivity)
      have h₁ := F.rk_inf_K q.ne' (F.marked s φ B (w - k * mass ψ)) ⊥
      rw [bot_sup_eq, Division.out F p (by linarith) h, sub_sub, ← add_one_mul] at h₁
      have h₂ := F.jets_mono p (U := F.marked s φ B (w - k * mass ψ)) (V := F.marked s φ B w) (A := ⊥) (by unfold Factor.marked; gcongr) le_rfl
      push_cast; nlinarith
  have k := key ⌈w / mass ψ⌉₊
  rw [show F.marked s φ B (w - _) = ⊥ by simp [Factor.marked, F.T_of_nonpos (sub_nonpos.2 ((div_le_iff₀ q).1 (Nat.le_ceil _)))], rk_bot] at k
  have := F.jets_nonneg p (F.marked s φ B w) ⊥
  refine le_of_mul_le_mul_left (k.trans ?_) F.width_pos
  grw [(Nat.ceil_lt_add_one (by positivity)).le, add_one_mul, div_mul_cancel₀ _ q.ne', l]; simp

theorem frequently_le_add {f : Posn → ℝ} (p : ∀ t, 0 ≤ f t) {ε} (e : 0 < ε) : ∃ᶠ t in Posn.atBot, ∀ s : Posn, s.1 ≤ t.1 → f t ≤ f s + ε := fun h => by
  obtain ⟨T, h⟩ := Posn.eventually_atBot.1 h
  have : Nonempty {t : Posn // t.1 ≤ T} := ⟨(T, 0), le_rfl⟩
  obtain ⟨t, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ t : {t : Posn // t.1 ≤ T}, f t) e)
  exact h t t.2 fun s k => by grw [l, ciInf_le ⟨0, forall_mem_range.2 fun _ => p _⟩ (⟨s, k.trans t.2⟩ : {t : Posn // t.1 ≤ T})]

theorem eventually_forall_left {P : Posn → Prop} (h : ∀ᶠ t in Posn.atBot, P t) : ∀ᶠ t in Posn.atBot, ∀ s : Posn, s.1 ≤ t.1 → P s :=
  Posn.eventually_atBot.2 ((Posn.eventually_atBot.1 h).imp fun _ h _ l s k => h s (k.trans l))

namespace Random
variable [Q.Crossings] (R : Random Q)

def cost (N : PrimePlace L → L.Sub ι) (X : L.Sub ι) : ℝ := R.Λ * ht X + R.w fun x => Q.reductionRankModulo x R.δ (N x) X

theorem cost_subadditive_inf {N M} {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) : R.cost (fun x => N x ⊓ M x) (X ⊓ Y) ≤ R.cost N X + R.cost M Y := by
  have := R.mono fun x _ => (Q.reductionRankModulo_inf_le x R.δ (N x ⊓ M x) X Y).trans <| add_le_add_left
    (add_le_add (Q.reductionRankModulo_mono x _ inf_le_left le_rfl) (Q.reductionRankModulo_mono x _ inf_le_right le_rfl)) _
  expand_mean at this
  unfold cost; linarith [R.liouville x y]

theorem cost_marked_le_sum_corank_add_ht {s : Finset α} {φ w} {B : α → L.Sub ι} (N : PrimePlace L → α → L.Sub ι) (o' : ∀ x a, On F.sitesᶜ (N x a))
    (o : ∀ a, On F.sitesᶜ (B a)) (b : ∀ a, Bdl (B a)) (k : ∀ a, Bdl (F.K (φ a))) :
    R.cost (fun x => F.marked s φ (N x) w) (F.marked s φ B w) ≤ ∑ a ∈ s, ((1 - rk (F.K (φ a))) * R.cost (N · a) (B a) + R.Λ * Nat.card ι * ht (F.K (φ a))) := by
  have t := F.bundle_T w
  induction s using Finset.cons_induction with
  | empty => simp [Factor.marked, cost, ht_pow]
  | cons a s n ih =>
    simp only [Factor.marked, Finset.inf_cons, Finset.sum_cons, inf_left_comm ((F.T w).pow ι)] at ih ⊢
    grw [R.cost_subadditive_inf (by in_class) (by in_class), ih]; gcongr
    simp only [cost, Q.reductionRankModulo_sup_pow _ _ (o' _ a) (o a) (F.on_K _), ht_sup_pow (b a) (k a) (F.indep_K (o a) _), Weight.const_mul]
    linarith [mul_nonneg R.nonneg (mul_nonneg (rk_nonneg (B a)) (ht_nonneg (k a)))]

structure Entry (T : Set Site) (r c : ℝ) (A : Posn → L.Sub Unit) : Prop extends Q.IsFn₂ A where
  on (t) : On T (A t)
  disjoint : Disjoint T F.sites
  rk_eq (t) : rk (A t) = r
  bdl (t) : Bdl (A t)
  first : ∀ᶠ t in Posn.atBot, R.cost (fun x => Θ.tr x.1.frob (A (t - x.1.frob))) (A t) ≤ c / F.width
  second : ∀ᶠ t in Posn.atTop, ht (A t) ≤ c ^ 2 / 12 * F.width * exp t.1

variable {F R} {T : Set Site} {r c : ℝ} {A : Posn → L.Sub Unit}

theorem Entry.off (a : R.Entry F T r c A) (t) : On F.sitesᶜ (A t) := On.mono (a.on t) a.disjoint.subset_compl_right

theorem Entry.exists_sections [HasCopies L] [Q.Division] (a : R.Entry F T r c A) (e : c ∈ Ioc 0 1) {ψ} (p : Profile ψ) (q : 0 < mass ψ) (l : mass ψ ≤ c * F.width) :
    ∃ (U : L.Sub Unit) (V : PrimePlace L → L.Sub Unit), Θ.field U ∧ On (F.sites ∪ T) U ∧ Bdl U ∧ F.Follows c U A ∧ (∀ x, Θ.field (V x) ∧ F.Follows c (V x) A) ∧
      r - 2 * c ≤ F.jets ψ U ⊥ ∧ R.Λ * ht U + R.w (fun x => Q.reductionRankModulo x R.δ U (Θ.tr x.1.frob (V x))) ≤ 4 * c / F.width := by
  have v := F.width_pos; have c0 := e.1
  obtain ⟨n, ℓ, h, long, pos, total, follows⟩ := a.exists_marks (P' := ⊤) F a.off e.1 e.2
    (a.second.mono fun t l => ⟨_, trivial, a.bdl t, by simp; positivity, l⟩).frequently
  let U t := F.marked (.range n) (fun j => strip (t + rowAt ℓ j) ℓ h) (fun j => A (t + rowAt ℓ j)) ((1 - c) * F.width)
  have mem t : Θ.field (U t) := F.marked_mem le_rfl fun _ _ => a.mem _
  have shifts (t s) : strip (t + s) ℓ h = shift t (strip s ℓ h) := by simp [add_comm]
  have bdl s : Bdl (F.K (strip s ℓ h)) := F.bundle_K (Q.tame_strip pos.le)
  have h₁ : ∀ᶠ t in Posn.atBot, F.Follows c (U t) A :=
    (follows.filter_mono Posn.atBot_le_cocompact).mono fun t k => k _ (fun _ _ => ⟨a.off _, by simp; positivity⟩) _ (by nlinarith)
  have h₂ : Tendsto (fun t => ∑ j ∈ .range n, R.Λ * ht (F.K (strip (t + rowAt ℓ j) ℓ h))) Posn.atBot (𝓝 0) := by
    simp only [shifts, ← F.tr_K (profile_strip pos.le), Θ.ht_tr _ (F.K_mem _) (bdl _)]
    simpa using tendsto_finsetSum (.range n) fun j _ => ((tendsto_exp_atBot.comp Posn.tendsto_fst_atBot).mul_const (ht (F.K (strip (rowAt ℓ j) ℓ h)))).const_mul R.Λ
  have h₃ := (Finset.range n).eventually_all.2 fun j _ => ((Posn.tendsto_add_atBot (rowAt ℓ j)).eventually a.first).and
    (((profile_strip (ξ := rowAt ℓ j) (ℓ := ℓ) pos.le).eventually_disjoint p).filter_mono Posn.atBot_le_cocompact)
  obtain ⟨t, least, h₁, h₂, h₃⟩ := ((frequently_le_add (fun t => rk_nonneg (U t)) (div_pos c0 v)).and_eventually
    ((eventually_forall_left h₁).and ((h₂.eventually_le_const (div_pos c0 v)).and h₃))).exists
  have left (x : PrimePlace L) : (t - x.1.frob).1 ≤ t.1 := sub_le_self _ (log_prime_pos _).le
  refine ⟨U t, fun x => U (t - x.1.frob), mem t, F.on_marked subset_union_left fun _ _ => On.mono (a.on _) subset_union_right,
    Bdl.inf (Bdl.pow (F.bundle_T _)) (Bdl.finsetInf fun _ _ => Bdl.sup (a.bdl _) (Bdl.pow (bdl _))), h₁ t le_rfl, fun x => ⟨mem _, h₁ _ (left x)⟩, ?_, ?_⟩
  · refine le_trans (le_of_mul_le_mul_left ?_ v) (rk_marked_le_jets F p q (by nlinarith [e.2]) (by linarith) fun j m => ⟨by profile, shifts .. ▸ (h₃ j m).2, a.off _⟩)
    grw [← F.le_rk_marks (r := r) long.le pos.le _ (fun _ _ => ⟨a.off _, (a.rk_eq _).ge⟩) ⟨by nlinarith [e.2], by nlinarith⟩, total]
    have : 0 ≤ r := a.rk_eq 0 ▸ rk_nonneg _
    simp; linarith [show 0 ≤ c * F.width * r by positivity]
  have tr (x : PrimePlace L) : Θ.tr x.1.frob (U (t - x.1.frob)) =
      F.marked (.range n) (fun j => strip (t + rowAt ℓ j) ℓ h) (fun j => Θ.tr x.1.frob (A (t + rowAt ℓ j - x.1.frob))) ((1 - c) * F.width) := by
    have := a.mem; have := F.K_mem; have := F.T_mem
    simp (disch := (intros; in_class)) only [U, Factor.marked, PHom.map_inf, PHom.map_finsetInf, PHom.map_sup, PHom.map_pow]
    simp [F.tr_K (profile_strip pos.le), sub_add_eq_add_sub]
  have h₄ : R.cost (fun x => Θ.tr x.1.frob (U (t - x.1.frob))) (U t) ≤ 3 * (c / F.width) := by
    simp only [tr]
    grw [R.cost_marked_le_sum_corank_add_ht F _ (fun _ _ => Θ.on_tr _ (a.mem _) (a.off _)) (fun _ => a.off _) (fun _ => a.bdl _) fun _ => bdl _, Finset.sum_add_distrib,
      Finset.sum_le_sum (g := fun _ => ℓ * h / F.width * (c / F.width)) fun j m => (mul_le_mul_of_nonneg_left (h₃ j m).1 (sub_nonneg.2 (rk_le_one (F.K (strip (t + rowAt ℓ j) ℓ h))))).trans <| by
        gcongr; rw [le_div_iff₀' v, ← mass_strip (ξ := t + rowAt ℓ j) long.le]; exact F.width_mul_corank_kernel_le (by profile)]
    simp only [Nat.card_unique, Nat.cast_one, mul_one]; grw [h₂]; simp; field_simp; nlinarith [e.2]
  have h₅ := R.mono (f := fun x => Q.reductionRankModulo x R.δ (U t) (Θ.tr x.1.frob (U (t - x.1.frob))))
    (g := fun x => Q.reductionRankModulo x R.δ (Θ.tr x.1.frob (U (t - x.1.frob))) (U t) + c / F.width) fun x r => by
      rw [Q.reductionRankModulo_swap _ (U t) r.pos R.pos, (Θ.tr _).rk_eq (mem _)]; linarith [least _ (left x)]
  expand_mean at h₅
  rw [cost] at h₄; rw [mul_div_assoc]; linarith

end Random
end RankTwoForms.Square.Mirror
