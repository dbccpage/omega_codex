import Gln.GaussianModel.SteinbergForms.Leaf.Morse.OrdinaryCohomologyLength
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.LocallyNearlyAnalytic
namespace SteinbergForms.Leaf.Morse
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {n : ℕ} {Y S V : Set (Pt n)} {W : Finset (Block Y)} {s : Stage} {v w : Pt n → ℝ≥0} {q : ℝ≥0}

variable (s Y w) in
def FixesOn : Prop := ∀ ⦃τ y z⦄, s.Conj τ y z → y ∈ Y → z ∈ Y → w z = w y

theorem fixesOn [NeZero n] (h : Vertical w) (a : Affinoid Y) : ∀ᶠ s in atTop, FixesOn Y s w := by
  obtain ⟨s, u, v, hu, hv, _, _, h⟩ := h Y a
  filter_upwards [eventually_ge_atTop s] with t l τ y z c i j
  have {u} (h : s.Nef Y u) : u z = u y := by
    obtain ⟨T, a, e⟩ := h
    rw [e z j, e y i]; exact Finset.sup_congr rfl fun f m => by simp [((a f m).mono l).conj c i j]
  rw [(h z j).2.2, (h y i).2.2, this hu, this hv]

variable {σ : Scale}

theorem isWide_near (h : Above V w) : IsWide (n := n) s fun i : σ => near V s (w · ^ σ.N i) :=
  h.imp fun _ => .imp_right fun l => .of_forall fun _ _ _ h => ⟨0, .const (zero_mem _), fun z m => by dsimp only; grw [sub_zero, h, l z m]⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ : L.Fun}

theorem mem_near (h : φ.Near V w) (a : s.Fixes (· ∈ V)) (b : FixesOn V s w) (p : Above V w) (o : 1 < q) (l : L.level ≤ s.2) :
    φ ∈ L.span s fun i => near V s fun z => (q * w z) ^ σ.N i := by
  obtain ⟨⟨χ, A, B⟩, c, p, k⟩ := And.intro h p
  rw [← sub_add_cancel φ χ]
  refine add_mem (span_mono (fun _ => .of_forall fun i f h _ _ => ?_) (B.mem_span a (fun _ y z c => ?_) (mul_pos (tsub_pos_of_lt o) p)))
    (span_mono (fun _ => .of_forall fun i f h _ _ => by exact ⟨f, h, by simp⟩) (A.mem_span a))
  · exact ⟨0, .const (zero_mem _), fun z m => by dsimp only; grw [sub_zero, h z m, k z m, ← one_add_mul, add_tsub_cancel_of_le o.le]⟩
  have e : (z ∈ V) = (y ∈ V) := a c
  by_cases m : y ∈ V
  exacts [by simpa [e, m] using b c m (e ▸ m), by simp [e, m]]

theorem mem_iInf {ι : Type} [Fintype ι] {Λ : ι → σ → Submodule s.1.int (Pt n → Cl)} (h : ∀ j, φ ∈ L.span s (Λ j ·)) (o : ∀ j, IsWide (n := n) s (Λ j ·))
    (l : L.level ≤ s.2) : φ ∈ L.span s fun i => (⨅ j, Λ j i : Submodule ..) := by
  simp only [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact mem_span_univ φ l
  | cons j t _ ih => simp only [Finset.inf_cons, inf_comm (Λ j _)]; exact mem_span_inf ih (h j) (o j)

theorem near_of_mem (h : φ ∈ L.span s fun i => near V s (w · ^ σ.N i)) (a : s.Fixes (· ∈ V)) {C} (l : ∀ z ∈ V, w z ≤ C) : φ.Near V w := by
  obtain ⟨χ, A, ψ, B, rfl⟩ := AddSubgroup.mem_sup.1 <| span_le_sup (B := fun _ => {f | s.Analytic V f}) (A' := fun i => {f | ∀ z ∈ V, ‖f z‖₊ ≤ w z ^ σ.N i})
    (fun D => ⟨max D C, .of_forall fun i f m _ b => by
      obtain ⟨g, A, B⟩ := m
      refine ⟨V.indicator g, A.congr fun _ m => by simp [m], A.indicator_mem a, fun z => ?_, fun z m => by simpa [m] using B z m⟩
      by_cases m : z ∈ V; swap; · simp [m]
      rw [Set.indicator_of_mem m]
      exact (Rigid.le_iff ((B z m).trans (pow_le_pow_left' (le_max_of_le_right (l z m)) _))).1 (by grw [b, ← le_max_left D C])⟩) h
  exact ⟨χ, ⟨s, A⟩, by simpa using Fun.le_of_mem_span B⟩

theorem exists_error (h : φ ∈ L.span s fun i => ((⨅ π : Chart W, near π.set s (v · ^ σ.N i)) ⊔ small Y s (w · ^ σ.N i) : Submodule ..))
    (a : ∀ π : Chart W, s.Fixes (· ∈ π.set)) (b : s.Fixes (· ∈ S)) (sub : S ⊆ Y) {C} (l : ∀ z ∈ Y, w z ≤ C) (le : ∀ z, v z ≤ w z) (eq : ∀ z ∉ S, v z = w z) :
    ∃ r : L.Fun, r.IsBoundedByPow .univ .univ (S.indicator w) ∧ ∀ π : Chart W, (φ - r).Near π.set v := by
  obtain ⟨r, A, ψ, B, rfl⟩ := AddSubgroup.mem_sup.1 <| span_le_sup (B := fun i => {f | ∀ z ∈ Set.univ, ‖f z‖₊ ≤ S.indicator w z ^ σ.N i})
    (A' := fun i => {f | ∀ π : Chart W, f ∈ near π.set s (v · ^ σ.N i)}) (fun _ => ⟨C, .of_forall fun i f m fn _ => by
      obtain ⟨F, hF, k, hk, e⟩ := Submodule.mem_sup.1 m
      obtain rfl := eq_sub_of_add_eq' e
      choose g an hg using (Submodule.mem_iInf _).1 hF
      have : Nonempty (Chart W) := ⟨fun b => b.1.nonempty.to_subtype.some⟩
      let pick (z) := Classical.epsilon fun π : Chart W => z ∈ π.set
      have mem {z} (m : z ∈ S) : z ∈ (pick z).set := Classical.epsilon_spec (p := fun π : Chart W => z ∈ π.set) ⟨_, Chart.mem_top (sub m)⟩
      have close {π z} (m : z ∈ Chart.set π) : ‖f z - g π z‖₊ ≤ w z ^ σ.N i := Rigid.tri (hk z m.1) ((hg π z m).trans (pow_le_pow_left' (le z) _))
      refine ⟨S.indicator fun z => f z - g (pick z) z, fun z _ => ?_, fun τ z y c => ?_, fun z => ?_, fun π => ⟨_, an π, fun z j => ?_⟩⟩ <;> by_cases m : z ∈ S
      · simpa [m] using close (mem m)
      · simp [m]
      · have p : pick y = pick z := congrArg Classical.epsilon (funext (a · c))
        have j : y ∈ S := (b c).mpr m
        simp [m, j, p, fn c, (an _).conj c (mem m) (p ▸ mem j)]
      · simp [m, show y ∉ S from mt (b c).mp m]
      · simpa [m] using (close (mem m)).trans (pow_le_pow_left' (l z (sub m)) _)
      · simp [m]
      · simpa [m] using Rigid.tri (Rigid.flip_le (hg _ z (mem m))) (hg π z j)
      · simpa [m, eq z m] using close j⟩) h
  refine ⟨r, Fun.le_of_mem_span A, fun π => near_of_mem (s := s) ?_ (a π) fun z m => (le z).trans (l z m.1)⟩
  rw [add_sub_cancel_left]; exact span_mono (fun _ => .of_forall fun _ _ h _ _ => by exact h π) B

theorem near_chart [NeZero n] (h : φ.LocallyNear .univ w) (aff : Affinoid Y) (fix : ∀ᶠ s in atTop, FixesOn Y s w) (p : Above Y w) {D} (l : ∀ z ∈ Y, w z ≤ D) (o : 1 < q)
    (flat : ∀ᶠ N : ℕ in atTop, ∃ d : W → ℤ, ∀ z ∈ Y, (w z / q) ^ N ≤ wt d z ∧ wt d z ≤ (q * w z) ^ N) (π : Chart W) : φ.Near π.set (q ^ 4 * w ·) := by
  have a := π.affinoid aff
  obtain ⟨t, c, k⟩ := h _ (Set.subset_univ _) a
  obtain ⟨s, lev, fix, has, y, f, C, H⟩ := (L.eventually_level.and <| fix.and <| (Chart.eventually_has W).and <| a.fixes.and <|
    (t.eventually_all.2 fun V m => (a.inter (k V m).1).fixes).and <| a.glue (V := fun V : t => V) (fun V => (k V V.2).1) (by simpa [Set.subset_def] using c)).exists
  have M := mem_iInf (fun V : t => mem_near ((k V V.2).2.mono Set.inter_subset_right fun _ _ => le_rfl) (f V V.2) (fun _ _ _ c a b => fix c a.1.1 b.1.1)
    (p.subset fun _ m => m.1.1) o lev) (fun _ => isWide_near (((Above.const o.pos).mul p).subset fun _ m => m.1.1)) lev
  refine near_of_mem (span_mono (fun _ => ?_) M) y fun z m => mul_le_mul' le_rfl (l z m.1)
  filter_upwards [σ.tendsto_N.eventually (flat.and ((tendsto_pow_atTop_atTop_of_one_lt o).eventually_ge_atTop C))] with i ⟨⟨d, hd⟩, hC⟩ f m _ _
  obtain ⟨c, pos, low⟩ := le_wt d
  obtain ⟨g, an, b⟩ := H (f / π.mono d) ((q ^ 2) ^ σ.N i) (by positivity) fun V => by
    obtain ⟨g, an, b⟩ := (Submodule.mem_iInf _).1 m V
    refine ⟨g / π.mono d, an.mul (((has.mono π d).inv pos fun z m => (low z m.1).trans (Chart.nnnorm_mono m).ge).subset Set.inter_subset_left), fun z m => ?_⟩
    rw [Pi.div_apply, Pi.div_apply, ← sub_div, nnnorm_div, Chart.nnnorm_mono m.1, div_le_iff₀ (wt_pos m.1.1)]
    grw [← (hd z m.1.1).1, ← mul_pow, show q ^ 2 * (w z / q) = q * w z by field_simp]; exact b z m
  refine ⟨_, an.mul (has.mono π d), fun z m => ?_⟩
  rw [Pi.sub_apply, Pi.mul_apply, ← div_mul_cancel₀ (f z) (Chart.mono_ne (d := d) m), ← sub_mul, nnnorm_mul, Chart.nnnorm_mono m]
  exact (mul_le_mul' ((b z m).trans (mul_le_mul' hC le_rfl)) (hd z m.1).2).trans_eq (by ring)

end SteinbergForms.Leaf.Morse
