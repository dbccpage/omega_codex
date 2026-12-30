import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.FunctionSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.GenericValues
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Copy

theorem Copy.exists_diagonal_pos {α : Type} [Nonempty α] {l : Filter ℕ} [Unbounded l] {p : ℝ → ℕ → α → Prop} (h : ∀ ε > 0, ∀ᶠ n in l, ∃ a, p ε n a)
    (m : ∀ {δ ε n a}, δ ≤ ε → p δ n a → p ε n a) : ∃ a : ℕ → α, ∀ ε > 0, ∀ᶠ n in l, p ε n (a n) := by
  obtain ⟨a, h⟩ := GaussianFoundations.exists_diagonal (l := l) (p := fun k : ℕ => p (1 / (k + 1))) fun s =>
    (h (1 / ((s.sup id : ℕ) + 1)) (by positivity)).mono fun _ => .imp fun _ h _ c => m (Nat.one_div_le_one_div (s.le_sup (f := id) c)) h
  exact ⟨a, fun ε e => have ⟨k, l⟩ := exists_nat_one_div_lt e; (h k).mono fun _ => m l.le⟩

theorem Copy.on_of_emb {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} (σ : PartialFieldEmb F Ω') {X : Ω.Sub Unit} {S} (x : F X) (o : On S (σ X)) : On S X := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  exact F.incl.on ((σ.after F.incl fun _ _ => F.incl_mem).on_iff.1 o)

namespace Base.Twist

variable {G : HaarGroup} {A : Base G} {F : A.Over} {𝓕 : Family F.V} {S P : Set Site} (t : Twist F 𝓕) {K : A.Ω.Sub Unit} {Y : t.lim.Ω.Sub Unit}
  {Z : ℕ → F.Ω.Sub Unit}

theorem exists_rational_terms (k : A.v.field K) (o : On P K) : ∃ X : ℕ → A.Ω.Sub Unit, (∀ n, A.v.field (X n) ∧ On P (X n)) ∧
    t.terms (t.lim.incl.fn.emb K) = ulim 𝓕.𝒰 fun n => F.incl.fn.emb (X n) := by
  have : t.terms.preimage (.uprod 𝓕.𝒰 fun _ => F.fns) (t.lim.incl.fn.emb K) := by
    refine t.lim.incl.fn.emb.mem_of_adjoin (fun _ c => t.terms.preimage_apply.2 ⟨t.lim.incl.fn.field (A.v.const_le c), ?_⟩)
      (fun ⟨⟨T, m⟩, ψ⟩ => t.terms.preimage_apply.2 ⟨t.lim.incl.fn.field (A.v.field_K m ψ), ?_⟩) k
    · obtain ⟨X, -, rfl⟩ := A.const_eq.le c
      have e : t.lim.incl.fn.emb (A.const X) = t.lim.const (ulim 𝓕.𝒰 (t.emb · X)) :=
        (t.lim.incl.fn_const X).trans (congrArg _ (SitedFieldEmbedding.uprod_udiag ..))
      refine (congrArg _ e |>.trans (t.terms_const _)).symm ▸ SubField.uprod_ultralimit (.of_forall fun n => ?_)
      obtain ⟨Y, -, y⟩ := (t.range_emb n).le ((t.emb n).range_self X)
      exact ⟨A.const Y, A.v.const_le (A.const_eq.ge (A.const.range_self Y)), (F.incl.fn_const Y).trans (congrArg _ y)⟩
    · exact (congrArg _ (t.lim.incl.fn_K m ψ) |>.trans (t.terms_K ψ m)).symm ▸
        SubField.uprod_ultralimit (.of_forall fun n => ⟨_, A.v.field_K (t.mem n m) _, F.incl.fn_K (t.mem n m) _⟩)
  obtain ⟨X, -, x, p, e⟩ := exists_ultralimit_mem_on (t.terms.preimage_apply.1 this).2 (t.terms.on (t.lim.incl.fn.field k) (t.lim.incl.fn.emb.on k o))
  choose W w x using x
  replace x n : F.incl.fn.emb (W n) = X n := x n
  exact ⟨W, fun n => ⟨w n, on_of_emb _ (w n) (x n ▸ p n)⟩, by simp only [x, e]⟩

theorem hasValues (y : t.lim.v.field Y) (z : ∀ n, F.v.field (Z n)) (e : t.terms Y = ulim 𝓕.𝒰 Z) (o : ∀ n, On S (Z n)) {d : ℕ → Spot F.k}
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, (d n).Sparse F.base.range S ε ∧ DenseFn F (d n) ε (Z n)) (u : ∀ n, (d n).IsSupportedOn₃ Pᶜ) (k : A.v.field K) (p : On P K) :
    HasValues t.lim.v.const ((fun X => t.lim.const (ulim 𝓕.𝒰 X)) '' {X | IsDense 𝓕.𝒰 F.base.range d X ∧ ∀ n, On (S ∪ P) (X n)})
      (Y ⊔ t.lim.incl.fn.emb K) := by
  have c (X : t.lim.k.Sub Unit) := t.lim.const_eq.ge (t.lim.const.range_self X)
  refine ⟨fun ⟨_, _, e⟩ => e ▸ c _, ⟨fun _ => ⊤, ⟨fun ε e => (h ε e).mono fun _ h => ⟨_, h.1.mem, h.1.top⟩, by simp⟩, by simp⟩, ?_, fun D a => ?_⟩
  · rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩
    exact ⟨fun n => X n ⊓ Y n, ⟨x.1.inf (fun ε e => (h ε e).mono fun _ => And.left) y.1 u x.2 y.2,
      fun n => Class.inf _ (x.2 n) (y.2 n)⟩, by simp⟩
  have ex (i : Fin 3) : ∃ C : ℕ → F.k.Sub Unit, t.lim.const (ulim 𝓕.𝒰 C) = D i := by
    obtain ⟨C, -, e⟩ := t.lim.const_eq.le (a i)
    obtain ⟨C, -, rfl⟩ := exists_ultralimit_eq C
    exact ⟨C, e⟩
  choose C eq using ex
  obtain ⟨W, w, ew⟩ := t.exists_rational_terms k p
  have : Nonempty {V : F.k.Sub Unit // On (S ∪ P) V} := ⟨⊤, by simp⟩
  obtain ⟨V, v⟩ := exists_diagonal_pos (l := 𝓕.𝒰) (p := fun ε n (V : {V // On (S ∪ P) V}) => (d n).Dense F.base.range ε V.1 ∧
      ∀ i, dist (exc (C i n) V.1) (exc (F.const (C i n)) (Z n ⊔ F.incl.fn.emb (W n))) < ε) (fun ε e => by
    filter_upwards [h (ε / 4) (by positivity)] with n h
    obtain ⟨V, o, a, b⟩ := h.2.exists_value h.1 (u n) (by positivity) (z n) (o n) (w n).1 (w n).2 (C · n)
    exact ⟨⟨V, o⟩, a.mono (by linarith), fun i => (b i).trans (by linarith)⟩) fun l h => ⟨h.1.mono l, fun i => (h.2 i).trans_le l⟩
  replace k := t.lim.incl.fn.field k
  refine ⟨_, ⟨_, ⟨fun ε e => (v ε e).mono fun _ => And.left, fun n => (V n).2⟩, rfl⟩, fun i => ?_⟩
  rw [← eq, ← t.terms.exc_apply_apply (t.lim.v.const_le (c _)) (Class.sup _ y k), t.terms.map_sup y k, e, ew, t.terms_const, t.lim.const.excess_hom_eq, ← ultralimit_sup]
  refine tendsto_nhds_unique ((tendsto_exc_ultralimit ..).congr_dist (Metric.tendsto_nhds.2 fun ε e => (v ε e).mono fun n h => ?_)) (tendsto_exc_ultralimit ..)
  simpa only [Real.dist_0_eq_abs, abs_dist] using h.2 i

end Base.Twist

end SteinbergRankThree.Descent
