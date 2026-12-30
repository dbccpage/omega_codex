import Gln.GaussianModel.SteinbergForms.Model.ChowTheorem.JetApproximation
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.SteinbergForms.Variety.Limit

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Set

variable {K : Lin} [Tensor K] [Complete K] {A : Type} {n : ℕ} [NeZero n] {G : DimGroup} {P : Type} [MulAction G P] {R : Set Site}

namespace Theta.Pattern
variable (p : Pattern K A)

variable (n) in
theorem exists_stack {S : ℕ → K.Sub Unit} (o : ∀ j, p.label.Off (S j)) : ∃ Y, ∀ x, ∀ δ ≥ 0,
    ((∀ j < n, rk (p.step x (p.slack * ((j - 1) / n))) - δ ≤ rk (S j)) → rk (p.value x) - (4 / n + δ) ≤ rk Y) ∧
      ∀ Z, p.label.Off Z → (∀ j < n, exc (S j) (Z ⊔ p.step x (p.slack * ((j + 2) / n))) ≤ δ) → exc Y (Z ⊔ p.value x) ≤ δ := by
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  let I (k : Fin n) := if 2 ≤ k.1 then S (k - 2) else ⊥
  replace o k : (p.slots n).Off (I k) := Label.off_partition (by unfold I; split; exacts [o _, p.step_of_nonpos (fun _ => ⟨∅, countable_empty, fun _ => ⊤, fun _ => Class.top _⟩) le_rfl ▸ p.off_step _ 0])
  refine ⟨(p.slots n).mix I, fun x δ d => ?_⟩
  let U τ := p.step x (p.slack * τ)
  have m : Monotone U := p.stack_mono x
  have V : p.label.HasIntegral U _ := p.hasIntegral x
  have zero {t} (h : t ≤ 0) : U t = ⊥ := p.step_of_nonpos x (mul_nonpos_of_nonneg_of_nonpos p.slack_pos.le h)
  change ((∀ j < n, rk (U _) - _ ≤ _) → _) ∧ ∀ Z, _ → (∀ j < n, exc _ (Z ⊔ U _) ≤ _) → _
  clear_value U
  have slot {t : ℝ} (h : t ∈ Ioo 0 1) : (Fin.ofNat n ⌊n * t⌋₊ : ℕ) = ⌊n * t⌋₊ :=
    Nat.mod_eq_of_lt ((Nat.floor_lt' (NeZero.ne n)).2 (mul_lt_of_lt_one_right n0 h.2))
  have mix (f : Fin n → ℝ) : p.label.HasIntegral (fun t => U (f (.ofNat n ⌊n * t⌋₊))) ((p.slots n).mix fun k => U (f k)) :=
    Label.hasIntegral_mix (X := fun k => U (f k)) _ _ fun _ => V.off _
  have off (t) : (p.slots n).Off (U t) := Label.off_partition (V.off t)
  refine ⟨fun h => ?_, fun Z z h => ?_⟩
  · have m' : Monotone fun t : ℝ => U ((⌊n * t⌋₊ - 3) / n) := fun _ _ l => m (by gcongr)
    have A := p.label.hasIntegral_of_monotone m' fun _ => V.off _
    rw [p.uniform.eq A (mix fun k => (k - 3) / n) fun t h => by rw [slot h]] at A
    have gap := p.uniform.excess_le_of_shift_of_monotone (ε := 4 / n) V A m' (by positivity) le_rfl fun t a b => Eq.le <| excess_eq_zero₂.2 <| m <| by
      rw [mul_add, mul_div_cancel₀ _ n0.ne', le_div_iff₀' n0]; linarith [Nat.lt_floor_add_one (n * t + 4)]
    have lo (k : Fin n) : rk (U ((k - 3) / n)) ≤ rk (I k) + δ := by
      unfold I; split_ifs with l
      · have := h (k - 2) (by omega)
        rw [Nat.cast_sub l, sub_sub] at this; norm_num at this; exact this
      · rw [zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (by norm_cast; omega)) n0.le)]; linarith
    have lo := (p.slots n).mean_le_mean fun k _ => lo k
    simp only [mul_add, Finset.sum_add_distrib, Maass.Partition.mean_const] at lo
    rw [← Maass.Partition.rk_mix _ o, ← Maass.Partition.rk_mix _ fun _ => off _] at lo
    replace gap := (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)).trans gap
    rw [Nat.card_unique, Nat.cast_one] at gap; linarith
  grw [← p.uniform.le (mix fun k => k / n) V fun t h => m (by rw [slot h, div_le_iff₀' n0]; exact Nat.floor_le (mul_pos n0 h.1).le), sup_comm,
    ← (p.slots n).mix_sup_const (fun _ => off _) (Label.off_partition z)]
  refine (p.slots n).excess_mix_le o (fun _ => Class.sup _ (off _) (Label.off_partition z)) fun k => ?_
  unfold I; split_ifs with l
  · simpa [l, sup_comm] using h (k - 2) (by omega)
  · exact (excess_eq_zero₂.2 bot_le).trans_le d

variable (n) in
theorem exists_sections [IsRich K] (on : p.In (On R)) (c : R.Countable) {T : Frame K G P} (d : Disjoint R T.sites) {S : ℕ → K.Sub Unit} (l : ∀ j, S j ≤ T.space) :
    ∃ U Y, T.IsCopy U ∧ U.space = ⊤ ∧ Disjoint R U.sites ∧ ∀ x, ∀ δ ≥ 0,
      ((∀ j < n, (rk (p.step x (p.slack * ((j - 1) / n))) - δ) * rk T.space ≤ rk (S j)) → rk (p.value x) - (4 / n + δ) ≤ rk Y) ∧
        ∀ y ψ, (∀ j < n, exc (S j) (T.K y ψ ⊔ p.step x (p.slack * ((j + 2) / n))) ≤ δ * rk T.space) → exc Y (U.K y ψ ⊔ p.value x) ≤ δ := by
  obtain ⟨Z, z, o⟩ := Site.exists_large (eventually_countable_forall.2 fun j => eventually_on (S j))
  obtain ⟨k, new⟩ := exists_cancel T.space_ne_bot.bot_lt T.countable (Class.bot _) T.on_space ((z.union c).union T.countable)
  simp only [disjoint_union_right] at new
  obtain ⟨U, copy, -, sites, term⟩ := Frame.IsCopy.exists_down k T.countable le_rfl new.2
  have du : Disjoint R U.sites := by simp [sites, d, new.1.2.symm]
  obtain ⟨M, L, m, cl, apart, marks, label⟩ := p.apart
  have marks (a) := On.inter (marks a) (on.mark a)
  have label : p.label.In (On (L ∩ R)) := fun V => On.inter (label V) (on.label V)
  obtain ⟨g, copies, away⟩ := exists_copies Unit (S := U.sites ∪ M ∩ R) (U.countable.union (m.mono inter_subset_left)) (z.mono sdiff_subset) cl disjoint_sdiff_right
  have off {X : K.Sub Unit} (h : On (L ∩ R)ᶜ X) : p.label.Off X := Label.In.off label h
  obtain ⟨Y, h⟩ := p.exists_stack n (S := fun j => perm (g ()) (k.down (S j))) fun j => off <| On.mono (On.image (k.on_down (o j)) _) <| by
    rintro _ ⟨s, m, rfl⟩ ⟨a, b⟩
    by_cases e : s ∈ U.sites ∪ M ∩ R
    · rw [copies.fix _ s e] at a b
      exact e.elim (du.notMem_of_mem_left b) fun e => apart.notMem_of_mem_left e.1 a
    · exact (away ()).notMem_of_mem_left a ⟨s, ⟨m.resolve_left fun m => e (.inl (sites.ge (.inl m))), e⟩, rfl⟩
  have o (j) := On.mono (o j) new.1.1.subset_compl_left
  refine ⟨U, Y, copy, (term .space).trans (eq_of_le_of_rk_le le_top (by
    simp [Frame.term, k.rk_down (On.mono T.on_space new.2.subset_compl_left), T.rk_pos.ne'])), du, fun x δ z => ⟨fun a => (h x δ z).1 fun j m => ?_, fun y ψ a =>
    (h x δ z).2 _ (off (On.mono (U.on_K ..) (du.mono_left inter_subset_right).subset_compl_left)) fun j m => ?_⟩⟩
  · simpa [k.rk_down (o j), l, le_div_iff₀ T.rk_pos] using a j m
  have s := on_step x marks (p.slack * ((j + 2) / n))
  have t := On.mono (T.on_K y ψ) new.2.subset_compl_left
  have s' := On.mono s (inter_subset_right.trans new.1.2.subset_compl_left)
  rw [← On.fixed (Class.sup _ (On.inl (U.on_K y ψ)) (On.inr s)) (copies.fix ()), Emb.excess_hom_eq, show U.K y ψ = k.down (T.K y ψ) from term (.K y ψ),
    ← k.down_sup_off t (On.mono s (inter_subset_right.trans (d.union_right new.1.2.symm).subset_compl_right)) (by simp), k.excess_down (o j) (Class.sup _ t s')]
  simpa [l, div_le_iff₀ T.rk_pos] using a j m

end Theta.Pattern

variable {V : Set G} {w θ ε : ℝ}

theorem Model.exists_limit [IsRich K] {I : Type} (𝒰 : Ultrafilter I) (X : Variety K G P) (c : R.Countable) {r : I → Width} {W : Width} (p : W.Pos)
    {T : I → Frame K G P} (h : ∀ i, T i ∈ X.frames ∧ (T i).width = r i * W ∧ (T i).space = ⊤ ∧ Disjoint R (T i).sites) (Y : I → K.Sub Unit) :
    ∃ U ∈ Variety.limits 𝒰 r fun _ => X, U.width = W ∧ U.space = ⊤ ∧ Disjoint R U.sites ∧ ∃ Z, ∀ (t : Width) x (B : I → K.Sub Unit), (∀ i, On R (B i)) →
      (∀ᶠ i in 𝒰, Sections (fun ψ => (T i).K (x i) (r i • t • ψ)) V w θ ε (Y i) (B i)) → Sections (fun ψ => U.K x (t • ψ)) V w θ ε Z (ulim 𝒰 B) := by
  obtain ⟨Q, q, room⟩ := Twin.exists_room c
  choose A a o using fun i => exists_on (Y i)
  choose g fix into using fun i => room _ ((T i).countable.union (a i))
  obtain ⟨U, lim, rfl, sites⟩ := Frame.exists_isLim (𝒰 := 𝒰) (T := fun i => (T i).move (g i)) (R := Q \ R) p (fun i => (h i).2.1) (q.mono sdiff_subset)
    (by rintro i _ ⟨s, m, rfl⟩; exact ⟨into i ⟨s, .inl m, rfl⟩, fun k => (h i).2.2.2.ne_of_mem k m ((g i).injective (fix i _ k))⟩) one_pos
    (.of_forall fun i => by simp [(h i).2.2.1])
  have : HasLim fun i => perm (g i) (Y i) := .of_on q fun i => On.mono (On.image (o i) _) ((image_mono subset_union_right).trans (into i))
  refine ⟨U, ⟨_, fun i => X.move_mem (h i).1 _, lim⟩, rfl, by simp [lim.space, (h _).2.2.1, Lax.map_top], sites ▸ disjoint_sdiff_right,
    ulim 𝒰 fun i => perm (g i) (Y i), fun t x B b s => ?_⟩
  have : HasLim B := .of_on c b
  refine ⟨le_of_tendsto_of_tendsto ((tendsto_rk_ultralimit 𝒰 B).sub_const ε) (tendsto_rk_ultralimit 𝒰 _) (s.mono fun i s => by simpa using s.share), fun {f η} u v z => ?_⟩
  have : HasLim fun i => ((T i).move (g i)).K (x i) (r i • t • η • .cube f) := .of_on U.countable fun i => On.mono (Frame.on_K ..) (lim.sites i)
  rw [lim.K, ← ultralimit_sup]
  refine le_of_tendsto (tendsto_exc_ultralimit 𝒰 _ _) (s.mono fun i s => ?_)
  rw [← On.fixed (b i) (fix i), Frame.move_K, ← Hom.map_sup, Emb.excess_hom_eq]
  exact s.jets u v z

end SteinbergForms
