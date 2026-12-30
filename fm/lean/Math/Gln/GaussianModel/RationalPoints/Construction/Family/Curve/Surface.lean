import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction.Curve
open Filter Lin.Sub Finset
variable {k : Type} [Field k] [Ground k] {ι β Ω : Type} [Finite ι] [Finite β] {w : β → Ω → k} {m n : ℕ}

structure Net (w : β → Ω → k) (m n : ℕ) (C : Bool → ℕ → M k → Ω) : Prop where
  pos : 0 < m
  card : Nat.card β = m * n ^ 2
  system (b i) : ∃ U, IsSystem U (m * n) ∧ ∀ j, (fun s => w j (C b i s)) ∈ U
  disjoint {b i j s s'} : C b i s = C b j s' → i = j
  meet (b i j) : ∃ T : Finset (M k), T.card = m ∧ ∀ s ∈ T, ∃ s', C b i s = C (!b) j s'

variable {C : Bool → ℕ → M k → Ω}

omit [Ground k] in
theorem evalAt_comp (γ : M k → Ω) (s) : evalAt ι (fun j s => w j (γ s)) s = evalAt ι w (γ s) := by simp only [evalAt]

omit [Finite β] in
theorem Net.nodes (h : Net w m n C) (b i j) : ∃ T : Finset (M k), T.card = m * j ∧ ∀ s ∈ T, ∃ l < j, ∃ s', C b i s = C (!b) l s' := by
  classical
  choose T c e using h.meet b i
  refine ⟨(range j).biUnion T, ?_, fun s m => (mem_biUnion.1 m).imp fun l m => ⟨mem_range.1 m.1, e l s m.2⟩⟩
  rw [card_biUnion fun l _ l' _ n => disjoint_left.2 fun s m m' => (e l s m).elim fun _ a => (e l' s m').elim fun _ b => n (h.disjoint (a.symm.trans b))]
  simp [c, mul_comm]

private def cost (n : ℕ) (x K : ℝ) (j : ℕ) : ℝ := (n - j : ℕ) * x + if j = n then K else 0

private theorem cost_sum_range_add_succ_eq_sq_mul_add (n : ℕ) (x K : ℝ) {J : ℕ} (l : n < J) : ∑ i ∈ range J, (cost n x K i + cost n x K (i + 1)) = n ^ 2 * x + if n = 0 then K else 2 * K := by
  let f (i : ℕ) : ℝ := ((n - i : ℕ) : ℝ) ^ 2 * x + if i < n then 2 * K else if i = n then K else 0
  rw [sum_congr rfl (g := fun i => f i - f (i + 1)) fun i _ => ?_, sum_range_sub']
  · simp only [f, Nat.sub_eq_zero_of_le l.le, l.not_gt, l.ne']; rcases n with _ | n <;> simp
  · simp only [f, cost]
    rcases le_or_gt n i with l | l
    · rw [Nat.sub_eq_zero_of_le l, Nat.sub_eq_zero_of_le (by omega)]; split_ifs <;> first | omega | (push_cast; ring)
    · rw [show n - i = n - (i + 1) + 1 by omega]; split_ifs <;> first | omega | (push_cast; ring)

variable [Uncountable k] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {F : Ω → L.Sub ι} {r : ℝ}

def onCurves (w : β → Ω → k) (C : Bool → ℕ → M k → Ω) (F : Ω → L.Sub ι) (b : Bool) (j : ℕ) : L.Sub (β × ι) :=
  (range j).inf fun i => sections (fun j s => w j (C b i s)) fun s => F (C b i s)

theorem Net.mem (h : Net w m n C) (t : ∀ b i, Tame .univ fun s => F (C b i s)) {b i j x} (o : x ∈ onCurves w C F b j) (l : i < j) (s) :
    act (evalAt ι w (C b i s)) x ∈ F (C b i s) :=
  (t b i).sections_le (let ⟨U, h⟩ := h.system b i; ⟨U, _, h⟩) (u := s) trivial (mem_finsetInf.1 o i (mem_range.2 l))

omit [Uncountable k] in
private theorem rk_le_sum (N : L.Sub (β × ι)) {c : Bool → ℕ → ℝ} (J : ℕ)
    (h : ∀ b i j, exc (N ⊓ onCurves w C F (!b) j) (sections (fun j s => w j (C b i s)) fun s => F (C b i s)) ≤ c b j) :
    rk N ≤ rk (N ⊓ (onCurves w C F false J ⊓ onCurves w C F true J)) + ∑ i ∈ range J, (c false i + c true (i + 1)) := by
  induction J with
  | zero => simp [onCurves]
  | succ J ih =>
    have e b : onCurves w C F b (J + 1) = onCurves w C F b J ⊓ sections (fun j s => w j (C b J s)) fun s => F (C b J s) := by
      simp [onCurves, range_add_one, inf_comm]
    have a := (excess_mono₃ (a := N ⊓ (onCurves w C F false J ⊓ onCurves w C F true J)) (inf_le_inf_left _ inf_le_right) le_rfl).trans (h false J J)
    have b := (excess_mono₃ (a := N ⊓ (onCurves w C F false (J + 1) ⊓ onCurves w C F true J)) (inf_le_inf_left _ inf_le_left) le_rfl).trans (h true J (J + 1))
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc] at a b
    rw [inf_right_comm, ← e] at a; rw [inf_assoc, ← e] at b; rw [sum_range_succ]; linarith

omit [Uncountable k] [Complete L] in
private theorem cost_rk_cut_le_mul_add_errorTerm {d j} {w' : Fin d → M k → k} {F : M k → L.Sub ι} {T : Finset (M k)} (base : IsBasis w' (m * n)) (e : ∀ u, rk (F u) = r)
    (pos : 0 < m) (p : 0 < n) (c : T.card = m * j) : rk (cut w' T F) ≤ m * n * r + cost n (m * (Nat.card ι - r)) (Nat.card ι) j := by
  have r₀ : 0 ≤ r := e 0 ▸ rk_nonneg _
  have mn := Nat.mul_pos pos p
  rcases lt_trichotomy j n with o | rfl | o
  · grw [rk_cut_of_lt base (fun _ _ => e _) (mod_cast c ▸ Nat.mul_lt_mul_of_pos_left o pos)]; simp [cost, c, o.le, o.ne]; linarith
  · obtain ⟨T', l, c'⟩ := T.exists_subset_card_eq (Nat.sub_le _ 1)
    grw [cut_anti l, rk_cut_of_lt base (fun _ _ => e _) (by norm_cast; omega), c', c, Nat.cast_sub mn]; simp [cost]; linarith
  · grw [rk_cut_of_gt base (fun _ _ => e _) (mod_cast c ▸ Nat.mul_lt_mul_of_pos_left o pos) r₀,
      show Nat.card (Fin d) = m * n from mod_cast base.card_eq (mod_cast mn)]
    simp [cost, o.le, o.ne']

theorem Net.le_rk (h : Net w m n C) (t : ∀ b i, Tame .univ fun s => F (C b i s)) (e : ∀ u, rk (F u) = r) {H : Bool → ℝ} (pos : ∀ b, 0 ≤ H b)
    (fin : ∀ b i, (height fun s => F (C b i s)) = .ofReal (H b)) {J : ℕ} (p : 0 < n) (l : n < J) :
    Nat.card β * r - J * (H false + H true) - 2 * Nat.card ι ≤ rk (onCurves w C F false J ⊓ onCurves w C F true J) := by
  have := rk_le_sum (w := w) (C := C) (F := F) ⊤ (c := fun b j => cost n (m * (Nat.card ι - r)) (Nat.card ι) j + H b) J fun b i j => by
    obtain ⟨U, s, mem⟩ := h.system b i
    obtain ⟨d, w', base, rfl⟩ := s.exists_basis
    obtain ⟨T, c, node⟩ := h.nodes b i j
    obtain ⟨f, hf⟩ := exists_matrix_evalAt ι L.M (fun j s => w j (C b i s)) w'
    have hf x := hf x (coeff_mem mem)
    have lo := le_rk_sections base ((fin b i).trans_ne ENNReal.ofReal_ne_top)
    rw [fin, ENNReal.toReal_ofReal (pos b), genericRank_eq_of_eventually (.of_forall fun _ => e _)] at lo
    have hi := cost_rk_cut_le_mul_add_errorTerm (F := fun s => F (C b i s)) base (fun _ => e _) h.pos p c
    refine (excess_mono₃ (c := (cut w' T fun s => F (C b i s)).scalarComap f) (d := (sections w' fun s => F (C b i s)).scalarComap f) (fun x o => ?_) ?_).trans ?_
    · rw [mem_scalarComap, mem_cut]; intro s m
      obtain ⟨l, lt, s', e⟩ := node s m
      rw [hf, evalAt_comp, e]; exact h.mem t o.2 lt s'
    · exact le_sections.2 (.of_forall fun s x o => by
        have := (t b i).sections_le base.inSystem (u := s) trivial
        rw [mem_scalarComap] at o ⊢; rw [← hf, ← mem_scalarComap]; exact this o)
    · grw [excess_scalarComap_le, excess_of_ge₂ ((t b i).sections_le_cut base.inSystem (by simp))]; push_cast at lo; linarith
  rw [sum_congr rfl fun _ _ => add_add_add_comm .., sum_add_distrib, cost_sum_range_add_succ_eq_sq_mul_add _ _ _ l] at this
  simp [p.ne', h.card] at this ⊢; linarith

theorem tame_const (N : L.Sub ι) : Tame .univ fun _ : M k => N := by simpa [GoodAt.const] using (IsFamily.const (X := M k) N).tame

theorem Net.rk_le (h : Net w m n C) (e : ∀ u, rk (F u) = r) {H : Bool → ℝ} {ℓ : ℕ} {N : L.Sub (β × ι)} (p : ℓ < n)
    (zero : ∀ᶠ J in atTop, ∀ x : β × ι → L.M, (∀ i < J, ∀ s, act (evalAt ι w (C false i s)) x = 0) → x = 0)
    (grid : ∀ b i, ∃ S : Finset (M k), m * n < S.card ∧ (∀ s ∈ S, N ≤ (F (C b i s)).scalarComap (evalAt ι w (C b i s)) ∧ ∀ j s', C b i s ≠ C (!b) j s') ∧
      ∀ {d} {w' : Fin d → M k → k} {a}, IsBasis w' a → ℓ ≤ a → a ≤ m * n → rk (cut w' S fun s => F (C b i s)) ≤ a * r - H b) :
    rk N ≤ Nat.card β * r - (n - ℓ) * (H false + H true) + 2 * Nat.card ι := by
  obtain ⟨J, z, l⟩ := (zero.and (eventually_gt_atTop n)).exists
  have mem {b i j x} (o : x ∈ onCurves w C (⊥ : Ω → L.Sub ι) b j) (l : i < j) s : act (evalAt ι w (C b i s)) x = 0 := h.mem (F := ⊥) (fun _ _ => tame_const ⊥) o l s
  have := rk_le_sum (w := w) (C := C) (F := ⊥) N (c := fun b j => cost n (m * r) (Nat.card ι) j + if j < n - ℓ + b.toNat then -H b else 0) J fun b i j => by
    obtain ⟨U, s, inU⟩ := h.system b i
    obtain ⟨T, c, node⟩ := h.nodes b i j
    obtain ⟨W, s, v⟩ := s.vanishing T
    obtain ⟨d, w', base, rfl⟩ := s.exists_basis
    obtain ⟨S, big, on, bound⟩ := grid b i
    obtain ⟨N', le, cond⟩ := transfer (w := fun j s => w j (C b i s)) (N := N ⊓ onCurves w C ⊥ (!b) j) (K := sections (fun j s => w j (C b i s)) fun _ => ⊥)
      (fun x o a g => v ▸ coeff_mem_vanishing (L := L) inU (mem_cut.2 fun s m => let ⟨l, lt, s', e⟩ := node s m; by
        rw [evalAt_comp, e]; exact mem o.2 lt s') a g) fun x z => by
        have d := ‹IsSystem U (m * n)›.determined (S := S) (mod_cast big)
        exact (le_sections (N := cut (fun j s => w j (C b i s)) S ⊥) (w := fun j s => w j (C b i s)) (F := fun _ => ⊥)).2
          (.of_forall fun s y o => mem_scalarComap.2 (d.evalAt inU (mem_cut.1 o) s)) (mem_cut.2 fun s _ => z s)
    refine le.trans ((rk_mono (b := cut w' S fun s => F (C b i s)) (le_cut.2 fun s m => cond s _ (fun z => ?_) (inf_le_left.trans (on s m).1))).trans ?_)
    · obtain ⟨l, -, s', e⟩ := node s (theta_eq_zero.1 z); exact (on s m).2 l s' e
    have pos := h.pos
    rw [c] at base
    split_ifs with o
    · have o : j + ℓ ≤ n := by have := b.toNat_le; omega
      grw [bound base (by zify at o pos; push_cast; nlinarith) (by omega)]
      simp [cost, show j ≤ n by omega]; split <;> linarith [(Nat.card ι).cast_nonneg (α := ℝ)]
    · have r₀ : 0 ≤ r := e (C b i 0) ▸ rk_nonneg _
      grw [rk_cut_of_gt base (fun _ _ => e _) (by zify at big; omega) r₀, base.card_le]
      rw [← Nat.cast_mul, Int.toNat_sub, ← Nat.mul_sub]
      by_cases z : j = n
      · simpa [cost, z] using e (C b i 0) ▸ rk_le_card _
      · simp [cost, z, sub_eq_zero, pos.ne', Ne.symm z]; linarith
  have o : onCurves w C (⊥ : Ω → L.Sub ι) false J = ⊥ := le_bot_iff.1 fun x o => z x fun i l => mem o l
  have s (x : ℝ) : ∑ i ∈ range J, (if i < n - ℓ then x else 0) = (n - ℓ) * x := by
    rw [← sum_filter, show {i ∈ range J | i < n - ℓ} = range (n - ℓ) by ext; simp; omega]; simp [p.le]
  rw [sum_congr rfl fun _ _ => add_add_add_comm .., sum_add_distrib, cost_sum_range_add_succ_eq_sq_mul_add _ _ _ l] at this
  simp [o, rk_bot, sum_add_distrib, s, show n ≠ 0 by omega, h.card] at this ⊢; linarith

end GaussianFoundations.Points.Construction.Curve
