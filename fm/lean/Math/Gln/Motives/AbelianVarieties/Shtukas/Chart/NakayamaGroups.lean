import Gln.Motives.AbelianVarieties.Shtukas.Chart.Ramp
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Chart
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags QuotientAddGroup

structure Forms (R X Y κ : Type) [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R Y] where
  D : AddSubgroup X
  φ : κ → X →+ Y
  π : R
  E : ℕ → Submodule R Y
  m : ℕ
  anti : Antitone E
  step {i y} : y ∈ E i → π • y ∈ E (i + 1)
  last : E m = ⊥
  onto (y : κ → Y) : (∀ j, y j ∈ E 0) → ∃ x ∈ D, ∀ j, φ j x = y j

namespace Forms
variable {R X Y κ : Type} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R Y] (P : Forms R X Y κ)

def sub (f : κ → ℕ) : AddSubgroup X := P.D ⊓ ⨅ j, (P.E (f j)).toAddSubgroup.comap (P.φ j)

theorem mem_sub {f : κ → ℕ} {x : X} : x ∈ P.sub f ↔ x ∈ P.D ∧ ∀ j, P.φ j x ∈ P.E (f j) := by
  simp [sub, AddSubgroup.mem_iInf]

abbrev chain (i : ℕ) : AddSubgroup X := P.sub fun _ => i

theorem chain_anti : Antitone P.chain := fun _ _ le _ h =>
  P.mem_sub.2 <| (P.mem_sub.1 h).imp_right fun k j => P.anti le (k j)

variable [Fintype κ]

def form (j : κ) (c : κ → R) : X →+ Y := P.φ j + P.π • ∑ l, c l • P.φ l

theorem form_apply (j c x) : P.form j c x = P.φ j x + P.π • ∑ l, c l • P.φ l x := by simp [form]

theorem form_sub (j c) {i x} (h : x ∈ P.chain i) : P.form j c x - P.φ j x ∈ P.E (i + 1) := by
  rw [form_apply, add_sub_cancel_left]
  exact P.step (sum_mem fun l _ => Submodule.smul_mem _ _ ((P.mem_sub.1 h).2 l))

theorem form_onto (j c) {k z} (h : z ∈ P.E k) : ∃ y ∈ P.chain k, P.form j c y = z := by
  have (s : ℕ) : ∃ y ∈ P.chain k, P.form j c y - z ∈ P.E (k + s) := by
    induction s with
    | zero => exact ⟨0, zero_mem _, by simpa⟩
    | succ s ih =>
      obtain ⟨y, hy, e⟩ := ih
      obtain ⟨x, hx, v⟩ := P.onto (fun _ => P.form j c y - z) fun _ => P.anti (Nat.zero_le _) e
      have mem : x ∈ P.chain (k + s) := P.mem_sub.2 ⟨hx, fun l => v l ▸ e⟩
      refine ⟨y - x, sub_mem hy (P.chain_anti (by omega) mem), ?_⟩
      have := neg_mem (P.form_sub j c mem)
      rw [v, neg_sub] at this
      rwa [map_sub, sub_right_comm]
  obtain ⟨y, hy, e⟩ := this P.m
  have := P.anti (Nat.le_add_left _ _) e
  rw [P.last] at this
  exact ⟨y, hy, sub_eq_zero.1 this⟩

theorem graded (j c i) : P.chain (i + 1) ⊔ P.chain i ⊓ (P.chain 0 ⊓ (P.form j c).ker) =
    P.chain i ⊓ (P.E (i + 1)).toAddSubgroup.comap (P.φ j) := by
  refine le_antisymm (sup_le (fun x h => ⟨P.chain_anti i.le_succ h, (P.mem_sub.1 h).2 j⟩) ?_) ?_
  · rintro x ⟨h, -, (k : _ = _)⟩
    exact ⟨h, by simpa [k] using P.form_sub j c h⟩
  · rintro x ⟨h, (k : _ ∈ P.E _)⟩
    obtain ⟨y, hy, e⟩ := P.form_onto j c (add_mem (P.form_sub j c h) k)
    have := (P.chain i).sub_mem h (P.chain_anti i.le_succ hy)
    exact AddSubgroup.mem_sup.2 ⟨y, hy, x - y, ⟨this, P.chain_anti i.zero_le this, by simp [e]⟩, by simp⟩

theorem ker_zero [DecidableEq κ] (j : κ) : P.chain 0 ⊓ (P.form j 0).ker = P.sub (Pi.single j P.m) := by
  ext x
  simp only [AddSubgroup.mem_inf, mem_sub, AddMonoidHom.mem_ker, form_apply, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, smul_zero, add_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ l => ?_, fun h => ⟨fun l => P.anti (Nat.zero_le _) (h l), ?_⟩⟩
  · by_cases e : l = j
    · simp [e, b]
    · simp [e, a]
  · simpa [P.last] using h j

variable [Finite X] (S : System)

theorem add_ramp_add_quot_ker_form [DecidableEq κ] {y : S.Flag X} (hy : S.OnChain (Set.range P.chain) y) (j c) :
    ((y + S.quotientFlagSum P.chain (P.m + 1)) + S.quot (P.chain 0 ⊓ (P.form j c).ker)) =
      ((y + S.quotientFlagSum P.chain (P.m + 1)) + S.quot (P.sub (Pi.single j P.m))) := by
  have le (c) : P.chain P.m ≤ P.chain 0 ⊓ (P.form j c).ker := fun x h => ⟨P.chain_anti (Nat.zero_le _) h, by
    have : ∀ l, P.φ l x = 0 := fun l => by simpa [P.last] using (P.mem_sub.1 h).2 l
    simp [form_apply, this]⟩
  rw [← ker_zero]
  refine S.add_ramp_add_quot_congr P.chain_anti.isChain_range hy (fun i _ => ⟨i, rfl⟩) P.chain_anti ?_ ?_ fun i _ => ?_
  · rw [sup_inf_self, sup_inf_self]
  · rw [inf_of_le_left (le c), inf_of_le_left (le 0)]
  · rw [graded, graded]

theorem exists_chart [Finite Y] [DecidableEq κ] : ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X) (v : (κ → ℕ) → ι → ℝ),
    IsChart q ∧ (∀ f, S.quot (P.sub f) = S.chart q (v f)) ∧
      ∑ j, (v (Pi.single j P.m) - v fun _ => 0) = v (fun _ => P.m) - v fun _ => 0 := by
  classical
  let A (i) : AddSubgroup (P.E 0) := ((P.E i).comap (P.E 0).subtype).toAddSubgroup
  have anti : Antitone A := fun _ _ le _ h => P.anti le h
  obtain ⟨ι, _, r, hr, k⟩ := exists_chart_of_chains anti.isChain_range anti.isChain_range
  choose s hs using fun i => k _ (.inl ⟨i, rfl⟩)
  obtain ⟨inj, surj⟩ := isChart_iff.1 hr
  choose t tD tφ using fun y : κ → P.E 0 => P.onto (fun j => y j) fun j => (y j).2
  have tC (y) : t y ∈ P.chain 0 := P.mem_sub.2 ⟨tD y, fun j => tφ y j ▸ (y j).2⟩
  let o (x : X) : X := (x : X ⧸ P.chain 0).out
  have oC (x) : -o x + x ∈ P.chain 0 := QuotientAddGroup.eq.1 (Quotient.out_eq _)
  have oe {x y} (h : -x + y ∈ P.chain 0) : o x = o y := congrArg Quotient.out (QuotientAddGroup.eq.2 h)
  let ψ (x : X) (j) : P.E 0 := ⟨P.φ j (-o x + x), (P.mem_sub.1 (oC x)).2 j⟩
  let q : Option (Option (κ × ι)) → Setoid X
    | none => leftRel (P.chain 0)
    | some none => Setoid.ker fun x => -o x + x - t (ψ x)
    | some (some a) => (r a.2).comap fun x => ψ x a.1
  have chart : IsChart q := by
    refine isChart_iff.2 ⟨fun x y h => ?_, fun a => ?_⟩
    · have a := oe (leftRel_apply.1 (h none))
      have b : ψ x = ψ y := funext fun j => inj _ _ fun a => h (some (some (j, a)))
      have c : -o x + x - t (ψ x) = -o y + y - t (ψ y) := h (some none)
      simpa [a, b] using c
    · choose y hy using fun j => surj fun b => ψ (a (some (some (j, b)))) j
      set u := -o (a (some none)) + a (some none) - t (ψ (a (some none))) with hu
      have uC : u + t y ∈ P.chain 0 := add_mem (sub_mem (oC _) (tC _)) (tC y)
      have uφ (j) : P.φ j u = 0 := by rw [hu, map_sub, tφ]; exact sub_self _
      have e : -(o (a none) + (u + t y)) + a none ∈ P.chain 0 := by
        convert sub_mem (oC (a none)) uC using 1; abel
      have e' : ψ (o (a none) + (u + t y)) = y := funext fun j => Subtype.ext <| by
        simp only [ψ, oe e, neg_add_cancel_left, map_add, uφ, tφ, zero_add]
      refine ⟨o (a none) + (u + t y), ?_⟩
      rintro (_ | _ | ⟨j, b⟩)
      · exact leftRel_apply.2 e
      · change -o _ + _ - t (ψ _) = u
        rw [e', oe e]; abel
      · change r b (ψ _ j) _
        rw [e']; exact hy j b
  let T (f : κ → ℕ) : Set (Option (Option (κ × ι))) := {a | a.elim True fun a => a.elim False fun a => a.2 ∈ s (f a.1)}
  refine ⟨_, inferInstance, q, fun f => (T f).indicator 1, chart, fun f => ?_, ?_⟩
  · rw [← S.read_joint chart, Spaces.quot]
    congr 1
    ext x y
    have key (h : -x + y ∈ P.chain 0) (j) : (∀ b ∈ s (f j), r b (ψ x j) (ψ y j)) ↔ P.φ j (-x + y) ∈ P.E (f j) := by
      rw [← joint_apply, ← hs, leftRel_apply]
      change -P.φ j _ + P.φ j _ ∈ P.E _ ↔ _
      rw [oe h, ← map_neg, ← map_add, show -(-o y + x) + (-o y + y) = -x + y by abel]
    rw [leftRel_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have c : -x + y ∈ P.chain 0 := P.mem_sub.2 <| (P.mem_sub.1 h).imp_right fun k j => P.anti (Nat.zero_le _) (k j)
      rintro (_ | _ | ⟨j, b⟩) mem
      exacts [leftRel_apply.2 c, False.elim mem, (key c j).2 ((P.mem_sub.1 h).2 j) b mem]
    · have c := leftRel_apply.1 (h none trivial)
      exact P.mem_sub.2 ⟨(P.mem_sub.1 c).1, fun j => (key c j).1 fun b mem => h (some (some (j, b))) mem⟩
  · ext a
    rcases a with _ | _ | ⟨j, b⟩
    · simp [T, Set.indicator]
    · simp [T, Set.indicator]
    · rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [T, Set.indicator]; congr
      · intro l _ ne; simp [T, Set.indicator, ne.symm, sub_eq_zero]; congr
      · simp

theorem le_sum [Finite Y] [DecidableEq κ] {ρ : S.Flag X} (hρ : S.OnChain (Set.range P.chain) ρ) (M : S.Flag X) :
    GaussianFoundations.Flag.pair M (S.quot (P.chain 0)) + GaussianFoundations.Flag.pair M (S.whole X (-1)) ≤ ‖M‖ * dist (S.quot ⊥) (S.quot (P.chain P.m)) +
      ∑ j, (GaussianFoundations.Flag.pair M (ρ + S.quot (P.chain 0)) - GaussianFoundations.Flag.pair M (ρ + S.quot (P.sub (Pi.single j P.m)))) := by
  obtain ⟨ι, _, q, v, h, e, sum⟩ := P.exists_chart S
  obtain ⟨r, rfl⟩ := hρ ι q h (by rintro _ ⟨i, rfl⟩; exact ⟨_, (e _).symm⟩)
  have add (a b) : GaussianFoundations.Flag.pair M (S.chart q a) + GaussianFoundations.Flag.pair M (S.chart q b) ≤ GaussianFoundations.Flag.pair M (S.chart q (a + b)) := by
    simpa only [GaussianFoundations.Flag.pair_comm M, S.chart_add_chart₂ h] using GaussianFoundations.Flag.le_pair_add_left (S.chart q a) (S.chart q b) M
  have many (s : Finset κ) (a : κ → ι → ℝ) : ∑ j ∈ s, GaussianFoundations.Flag.pair M (S.chart q (a j)) ≤ GaussianFoundations.Flag.pair M (S.chart q (∑ j ∈ s, a j)) := by
    induction s using Finset.induction with
    | empty => simp [S.chart_zero h]
    | insert j s n ih => rw [Finset.sum_insert n, Finset.sum_insert n]; linarith [add (a j) (∑ j ∈ s, a j)]
  simp only [e, S.chart_add_chart₂ h, S.quot_bot, S.whole_eq_chart h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have a := many .univ fun j => r + v (Pi.single j P.m)
  have b := add (∑ j, (r + v (Pi.single j P.m))) (v (fun _ => 0) - v fun _ => P.m)
  rw [show ∑ j, (r + v (Pi.single j P.m)) + (v (fun _ => 0) - v fun _ => P.m) = (Fintype.card κ : ℝ) • (r + v fun _ => 0) by
    ext k
    have := congrFun sum k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Pi.smul_apply, smul_eq_mul] at this ⊢
    simp only [nsmul_eq_mul] at this ⊢
    linarith, ← S.dil_chart h _ (Nat.cast_nonneg _), GaussianFoundations.Flag.pair_smul_right _ _ (Nat.cast_nonneg _)] at b
  have c := add (v fun _ => 0) fun _ => -1
  have d := (abs_le.1 (abs_pair_sub_right M (S.chart q (v (fun _ => 0) + fun _ => -1))
    (S.chart q (v (fun _ => 0) - v fun _ => P.m)))).2
  rw [show dist (S.chart q (v (fun _ => 0) + fun _ => -1)) (S.chart q (v (fun _ => 0) - v fun _ => P.m)) =
      dist (S.chart q fun _ => 1) (S.chart q (v fun _ => P.m)) by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, S.dist_chart_sq h, S.dist_chart_sq h]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring] at d
  linarith

omit [Finite X] in
theorem card_chain : Nat.card (P.chain 0) = Nat.card (P.chain P.m) * Nat.card (P.E 0) ^ Fintype.card κ := by
  let f : P.chain 0 →+ κ → P.E 0 := .mk' (fun x j => ⟨P.φ j x, (P.mem_sub.1 x.2).2 j⟩) fun x y => by ext; simp
  have s : Function.Surjective f := fun y => by
    obtain ⟨x, a, b⟩ := P.onto (fun j => y j) fun j => (y j).2
    exact ⟨⟨x, P.mem_sub.2 ⟨a, fun j => b j ▸ (y j).2⟩⟩, funext fun j => Subtype.ext (b j)⟩
  have k : f.ker = (P.chain P.m).addSubgroupOf (P.chain 0) := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, mem_sub, P.last, funext_iff, (P.mem_sub.1 x.2).1]
  rw [← f.ker.card_mul_index, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 s, AddSubgroup.card_top, Nat.card_fun, k,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (P.chain_anti P.m.zero_le)).toEquiv, Nat.card_eq_fintype_card (α := κ)]

theorem dist_le {A B : AddSubgroup X} {η : ℝ} (pos : 0 ≤ η) (h : A.relIndex B ≤ Real.exp (η ^ 2)) :
    dist (S.quot (A ⊓ B)) (S.quot B) ≤ η := by
  have a : (0 : ℝ) < A.relIndex B := Nat.cast_pos.2 (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  rw [← sq_le_sq₀ dist_nonneg pos, S.dist_quot_sq, inf_of_le_left inf_le_right, sup_of_le_right inf_le_right,
    ← AddSubgroup.relIndex_mul_index (inf_le_right : A ⊓ B ≤ B), AddSubgroup.inf_relIndex_right, Nat.cast_mul,
    Real.log_mul a.ne' (Nat.cast_ne_zero.2 B.index_ne_zero_of_finite), add_sub_cancel_right]
  exact (Real.log_le_iff_le_exp a).2 h

theorem main [Finite Y] (M : S.Flag X) {N : ℕ} (hN : 0 < N) {η : ℝ} (pos : 0 ≤ η)
    (card : (Nat.card P.D : ℝ) ≤ Real.exp (η ^ 2) * Nat.card (P.E 0) ^ Fintype.card κ) : ∃ z : κ → S.Flag X,
    (∀ j, ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), IsChart q ∧ z j ∈ Set.range (S.chart q)) ∧
    (∀ j, ‖z j‖ ≤ (N + P.m + 2) * √(Real.log (Nat.card X))) ∧
    ∀ δ : ℝ, (∀ j, ∃ (T : System) (f : S.Hom T) (c : κ → R), GaussianFoundations.Flag.pair (f.flag M) (f.flag (z j)) - GaussianFoundations.Flag.pair M (z j) +
        (GaussianFoundations.Flag.pair M (S.quot P.D) - GaussianFoundations.Flag.pair (f.flag M) (f.flag (S.quot (P.D ⊓ (P.form j c).ker)))) ≤ δ) →
      GaussianFoundations.Flag.pair M (S.quot P.D) + GaussianFoundations.Flag.pair M (S.whole X (-1)) ≤ 2 * (‖M‖ * η) +
        Fintype.card κ * (δ + 2 * (‖M‖ * η) + 2 * (‖M‖ * ((P.m + 1) * √(Real.log (Nat.card X)))) / N) := by
  classical
  set σ := √(Real.log (Nat.card X))
  have top : P.chain 0 ≤ P.D := inf_le_left
  have prod : (Nat.card (P.chain P.m) : ℝ) * (P.chain 0).relIndex P.D ≤ Real.exp (η ^ 2) := by
    have := AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le top
    simp only [AddSubgroup.relIndex_bot_left] at this
    rw [← this, card_chain] at card
    push_cast at card
    rw [mul_right_comm] at card
    exact le_of_mul_le_mul_right card (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)
  have ne : (P.chain 0).relIndex P.D ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have near (T : System) {B} (h : B ≤ P.D) : dist (T.quot (P.chain 0 ⊓ B)) (T.quot B) ≤ η :=
    dist_le T pos <| (Nat.cast_le.2 (AddSubgroup.relIndex_le_of_le_right h ne)).trans <|
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 Nat.card_pos)).trans prod
  have small : dist (S.quot ⊥) (S.quot (P.chain P.m)) ≤ η := by
    have := dist_le S (A := ⊥) (B := P.chain P.m) pos <| by
      rw [AddSubgroup.relIndex_bot_left]
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero ne))).trans prod
    rwa [bot_inf_eq] at this
  set Λ := S.quot (P.chain 0)
  set ρ₀ := S.quotientFlagSum P.chain (P.m + 1)
  have sρ : ‖ρ₀‖ ≤ (P.m + 1) * σ := by exact_mod_cast S.norm_ramp_le P.chain (P.m + 1)
  let g (c : ℕ) := GaussianFoundations.Flag.pair M (((c : ℝ) • Λ) + ρ₀) - c * GaussianFoundations.Flag.pair M Λ
  have bdd (c) : |g c| ≤ ‖M‖ * ((P.m + 1) * σ) := by
    have := abs_pair_sub_right M (((c : ℝ) • Λ) + ρ₀) ((c : ℝ) • Λ)
    rw [GaussianFoundations.Flag.pair_smul_right _ _ (Nat.cast_nonneg c), dist_add_left_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left sρ (GaussianFoundations.Flag.norm_nonneg M))
  obtain ⟨k, lt, flat⟩ : ∃ k ∈ Finset.range N, g (k + 1) - g k ≤ 2 * (‖M‖ * ((P.m + 1) * σ)) / N := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hN⟩ ?_
    rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    linarith [(abs_le.1 (bdd N)).2, (abs_le.1 (bdd 0)).1]
  have hy : S.OnChain (Set.range P.chain) ((k : ℝ) • Λ) := (System.OnChain.quot (Set.mem_range_self 0)).smul _
  have hρ : S.OnChain (Set.range P.chain) (((k : ℝ) • Λ) + ρ₀) := hy.add (.onChain_quotientFlagSum fun i _ => ⟨i, rfl⟩)
  have next : ((((k + 1 : ℕ) : ℝ) • Λ) + ρ₀) = ((((k : ℝ) • Λ) + ρ₀) + Λ) := by
    have := AbelianMotives.Flags.add_right_comm_of_rotates (rotates_dil Λ ρ₀ k 1)
    rwa [← GaussianFoundations.Flag.add_smul _ (Nat.cast_nonneg k) zero_le_one, GaussianFoundations.Flag.one_smul, ← Nat.cast_succ, eq_comm] at this
  simp only [g, next] at flat
  set ρ := (((k : ℝ) • Λ) + ρ₀)
  have ch (B : AddSubgroup X) : ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X), IsChart q ∧ ρ ∈ Set.range (S.chart q) ∧
      S.quot B ∈ Set.range (S.chart q) := by
    obtain ⟨ι, _, q, h, -, e⟩ := S.exists_chart_quot P.chain_anti.isChain_range (Set.subsingleton_singleton (a := B)).isChain
    exact ⟨ι, inferInstance, q, h, hρ ι q h fun D m => e D (.inl m), e B (.inr rfl)⟩
  refine ⟨fun j => (ρ + S.quot (P.sub (Pi.single j P.m))), fun j => ?_, fun j => ?_, fun δ hδ => ?_⟩
  · obtain ⟨ι, _, q, h, a, b⟩ := ch (P.sub (Pi.single j P.m))
    exact ⟨ι, inferInstance, q, h, (S.coneFlat_chart h).add_mem_cone₂ a b⟩
  · have a := GaussianFoundations.Flag.norm_add_le ((k : ℝ) • Λ) ρ₀
    rw [GaussianFoundations.Flag.norm_smul _ (Nat.cast_nonneg k)] at a
    have b : k * ‖Λ‖ ≤ N * σ :=
      mul_le_mul (Nat.cast_le.2 (Finset.mem_range.1 lt).le) (S.size_quot_le _) (GaussianFoundations.Flag.norm_nonneg _) (Nat.cast_nonneg _)
    linarith [GaussianFoundations.Flag.norm_add_le ρ (S.quot (P.sub (Pi.single j P.m))), S.size_quot_le (P.sub (Pi.single j P.m))]
  have close : |GaussianFoundations.Flag.pair M Λ - GaussianFoundations.Flag.pair M (S.quot P.D)| ≤ ‖M‖ * η := by
    have := near S le_rfl
    rw [inf_of_le_left top] at this
    exact (abs_pair_sub_right _ _ _).trans (mul_le_mul_of_nonneg_left this (GaussianFoundations.Flag.norm_nonneg M))
  rw [abs_le] at close
  have each (j) (_ : j ∈ Finset.univ) : GaussianFoundations.Flag.pair M (ρ + Λ) - GaussianFoundations.Flag.pair M (ρ + S.quot (P.sub (Pi.single j P.m))) ≤
      δ + 2 * (‖M‖ * η) + 2 * (‖M‖ * ((P.m + 1) * σ)) / N := by
    obtain ⟨T, f, c, le⟩ := hδ j
    obtain ⟨ι, _, q, h, a, b⟩ := ch (P.chain 0 ⊓ (P.form j c).ker)
    have super := GaussianFoundations.Flag.le_pair_add_left (f.flag ρ) (f.flag (S.quot (P.chain 0 ⊓ (P.form j c).ker))) (f.flag M)
    rw [← f.flag_add_of_mem_range_chart h a b, P.add_ramp_add_quot_ker_form S hy] at super
    simp only [GaussianFoundations.Flag.pair_comm _ (f.flag M), f.flag_quot] at super le
    have d := near T (inf_le_left (b := (P.form j c).ker))
    rw [← inf_assoc, inf_of_le_left top] at d
    have d' := (abs_le.1 ((abs_pair_sub_right (f.flag M) _ _).trans (mul_le_mul_of_nonneg_left d (GaussianFoundations.Flag.norm_nonneg _)))).1
    rw [f.size_flag] at d'
    push_cast at flat
    linarith [f.le_pair_flag M ρ]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  linarith [P.le_sum S hρ M, mul_le_mul_of_nonneg_left small (GaussianFoundations.Flag.norm_nonneg M)]

end Forms
end ShtukaTheory.Chart
