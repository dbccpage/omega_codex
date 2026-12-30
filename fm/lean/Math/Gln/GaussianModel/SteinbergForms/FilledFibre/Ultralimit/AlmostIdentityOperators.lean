import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedOperators
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable {A R S T : Set Site}

theorem exists_perm_away (a : A.Countable) (r : R.Countable) (s : S.Countable) (d : A ⊆ Sᶜ) :
    ∃ g : Equiv.Perm Site, (∀ x ∈ A, g x = x) ∧ g '' R ⊆ Sᶜ := by
  obtain ⟨g, f, e⟩ := exists_copy (T := R \ A) a (r.mono Set.sdiff_subset) s Set.disjoint_sdiff_right
  refine ⟨g, f, Set.image_subset_iff.2 fun x m => ?_⟩
  by_cases i : x ∈ A
  · simpa [f x i] using d i
  · exact fun n => Set.disjoint_left.1 e (by simp [n]) ⟨x, ⟨m, i⟩, rfl⟩

theorem exists_perm_into (a : A.Countable) (r : R.Countable) (t : (T \ A).Infinite) :
    ∃ g : Equiv.Perm Site, (∀ x ∈ A, g x = x) ∧ g '' R ⊆ R ∩ A ∪ T := by
  classical
  obtain ⟨e, i⟩ := Set.countable_iff_exists_injOn.1 r
  let u := t.natEmbedding
  obtain ⟨g, h⟩ := Site.exists_extend (a.union r) (f := fun x => if x ∈ A then x else u (e x)) fun x m y n k => by
    dsimp only at k
    split_ifs at k with p q q
    exacts [k, ((u _).2.2 (k ▸ p)).elim, ((u _).2.2 (k ▸ q)).elim, i (m.resolve_left p) (n.resolve_left q) (u.injective (Subtype.ext k))]
  refine ⟨g, fun x m => by simp [h x (.inl m), m], Set.image_subset_iff.2 fun x m => ?_⟩
  by_cases p : x ∈ A <;> simp [h x (.inr m), p, m, (u _).2.1]

theorem exists_half (t : T.Infinite) : ∃ S ⊆ T, S.Countable ∧ S.Infinite ∧ (T \ S).Infinite :=
  let f := t.natEmbedding
  ⟨.range fun j => (f (2 * j)).1, Set.range_subset_iff.2 fun _ => (f _).2, Set.countable_range _,
    Set.infinite_range_of_injective fun _ _ h => by simpa using f.injective (Subtype.ext h),
    Set.infinite_of_injective_forall_mem (f := fun j => (f (2 * j + 1)).1) (fun _ _ h => by simpa using f.injective (Subtype.ext h))
      fun j => ⟨(f _).2, fun ⟨_, h⟩ => by have := f.injective (Subtype.ext h); omega⟩⟩

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {k : I → ℕ}

theorem exists_absorb {c m : Bop K} (s : S.Countable) (o : c.On Sᶜ) (p : m.On Sᶜ) :
    ∃ e : Bop K, e.On Sᶜ ∧ Deep 0 e ∧ (1 - e).rank ≤ (1 - m).rank ∧ e * c * m = e * c := by
  obtain ⟨e, i, r, h⟩ := exists_left_proj (c * (1 - m))
  obtain ⟨A, l, a, x⟩ := GaussianFoundations.On.exists_countable (o.mul (Bop.On.sub (a := 1) (by simp) p))
  obtain ⟨R, n, y⟩ := e.exists_on
  obtain ⟨g, f, z⟩ := exists_perm_away a n s l
  replace h : g • e * (c * (1 - m)) = c * (1 - m) := by rw [← Bop.On.fixed x f, ← smul_mul', h]
  refine ⟨1 - g • e, .sub (by simp) ((y.perm g).mono z), (i.perm g).compl.deep, by simpa [r] using rank_mul_le_right .., ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← sub_eq_zero.2 h.symm]; noncomm_ring

variable (𝒰 k) in
structure Trim (u : I → Bop K) : Prop where
  deep (i) : Deep 0 (u i)
  null : Tendsto (fun i => k i * (1 - u i).rank) 𝒰 (𝓝 0)

namespace Trim
variable {u w : I → Bop K}

theorem of_le {f : I → ℝ} (d : ∀ i, Deep 0 (u i)) (t : Tendsto f 𝒰 (𝓝 0)) (l : ∀ᶠ i in 𝒰, k i * (1 - u i).rank ≤ f i) : Trim 𝒰 k u :=
  ⟨d, squeeze_zero' (.of_forall fun _ => mul_nonneg (by simp) (rank_nonneg _)) l t⟩

protected theorem one : Trim 𝒰 k (1 : I → Bop K) := ⟨fun _ => .one, by simp⟩

protected theorem mul (h : Trim 𝒰 k u) (j : Trim 𝒰 k w) : Trim 𝒰 k (u * w) :=
  of_le (fun i => (h.deep i).mul (j.deep i)) (by simpa using h.null.add j.null) <| .of_forall fun i => by
    grw [show 1 - (u * w) i = 1 - u i + u i * (1 - w i) by simp [mul_sub], rank_add_le, rank_mul_le_right, mul_add]

protected theorem perm (h : Trim 𝒰 k u) (g : I → Equiv.Perm Site) : Trim 𝒰 k fun i => g i • u i :=
  ⟨fun i => (h.deep i).perm _, h.null.congr fun i => by rw [← rank_perm (g i), smul_sub, smul_one]⟩

theorem exists_absorb (h : Trim 𝒰 k u) (c : I → Bop K) : ∃ w, Trim 𝒰 k w ∧ u * (c * w) = c * w := by
  choose e p r x using fun i => exists_right_proj ((1 - u i) * c i)
  refine ⟨1 - e, of_le (fun i => (p i).compl.deep) h.null (.of_forall fun i => ?_), funext fun i => ?_⟩
  · grw [Pi.sub_apply, Pi.one_apply, sub_sub_cancel, r, rank_mul_le_left]
  · rw [eq_comm, ← sub_eq_zero, ← sub_eq_zero.2 (x i).symm]; dsimp; noncomm_ring

theorem exists_common (h : Trim 𝒰 k u) (j : Trim 𝒰 k w) : ∃ x y, Trim 𝒰 k x ∧ Trim 𝒰 k y ∧ u * x = w * y :=
  let ⟨y, t, e⟩ := h.exists_absorb w; ⟨_, y, j.mul t, t, e⟩

end Trim

theorem exists_trim [Unbounded (𝒰 : Filter I)] {a : I → Bop K} (h : ∀ s, Tendsto (fun i => k i * (a i).len s) 𝒰 (𝓝 0)) :
    ∃ u, Trim 𝒰 k u ∧ ∀ t, ∀ᶠ i in 𝒰, Deep t (a i * u i) := by
  obtain ⟨m, t, l⟩ := GaussianFoundations.exists_slow fun m : ℕ => (h (m + 1)).eventually_le_const (Nat.one_div_pos_of_nat (n := m))
  choose e p r d using fun i => (small_count (m i) (a i)).exists_right
  refine ⟨1 - e, .of_le (fun i => (p i).compl.deep) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t) (l.mono fun i l => ?_), fun s =>
    ((tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop s).mono fun i l => (d i).mono l⟩
  refine le_trans ?_ (l _ le_rfl)
  gcongr; simpa using (r i).trans (by simpa using (a i).mul_count_le (s := m i) (t := m i + 1) (by simp))

end SteinbergForms.Filling.Limit
