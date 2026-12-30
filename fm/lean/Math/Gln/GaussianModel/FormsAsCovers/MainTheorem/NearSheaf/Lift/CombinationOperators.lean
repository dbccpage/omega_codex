import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.EqualRankPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.ThickAmbientSpaces
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.RegularModuleOperations

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology MulOpposite Function
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Near.Lift (Diffuse)
open scoped Pointwise ENNReal Grand.Volume

variable {K F L G : Type} [OpField K] [OpField F] [Consts K F] [OpField L] [OpField G] [Consts L G] {A B : Set F} {Λ r ε : ℝ}

variable (G L) in
def FunctionOperatorPair : Type := G × L

namespace FunctionOperatorPair

instance instRing : Ring (FunctionOperatorPair L G) := inferInstanceAs (Ring (G × L))

def fst : FunctionOperatorPair L G →+* G := RingHom.fst G L
def snd : FunctionOperatorPair L G →+* L := RingHom.snd G L
def const : L →+* FunctionOperatorPair L G := (emb L G).toRingHom.prod ev

@[simp] theorem fst_const (k : L) : fst (const k) = emb L G k := rfl
@[simp] theorem snd_const (k : L) : snd (const k : FunctionOperatorPair L G) = ev k := rfl

instance : Module Lᵐᵒᵖ (FunctionOperatorPair L G) := .compHom _ (const (L := L) (G := G)).op

@[simp] theorem smul_eq (k : Lᵐᵒᵖ) (z : FunctionOperatorPair L G) : k • z = z * const k.unop := rfl

@[simps] def left (x : FunctionOperatorPair L G) : FunctionOperatorPair L G →ₗ[Lᵐᵒᵖ] FunctionOperatorPair L G := ⟨⟨(x * ·), mul_add x⟩, fun _ _ => (mul_assoc ..).symm⟩

end FunctionOperatorPair
open FunctionOperatorPair

theorem apart_ambient {j : K →ₒ L} {ρ : F →+* L} {S} (h : IsAmbient j ρ S) {s : F} {k : L} : s ⫫ k → ρ s ⫫ ev k := fun ⟨_, a, b⟩ =>
  (h.lies a).apart (lies_move even b) ((disjoint_halves.symm.mono h.subset (image_subset_range ..)).sup_left
    ((disjoint_image_iff even.injective).2 disjoint_compl_right))

variable (K F L G) in
structure Setting extends Change K F L G where
  ρ : F →+* L
  S : Set Site
  ambient : IsAmbient j ρ S
  diffuse (x : F) : Diffuse (ρ x) S (excess K · {x} ∅)

variable (K) in
def IsFolner (ε : ℝ) (A : Set F) (U : Set (Set F)) : Prop := ∀ T : Set Site, T.Countable → ∃ B : Finset F, ↑B ∈ U ∧ (∀ b ∈ B, Lies Tᶜ b) ∧
  ∃ Λ, 1 ≤ ε * Λ ∧ 1 - ε ≤ excess K Λ (B : Set F) ∅ ∧ ∃ w : F, ‖w‖ ≤ ε ∧ Rk (.span Kᵐᵒᵖ (A * (B : Set F))) (Variety.ideal K w) ≤ .ofReal (Λ * (1 + ε))

theorem lt_of_add_le {a b : ℝ≥0∞} {p q : ℝ} (h : a + b ≤ .ofReal p) (k : .ofReal q ≤ b) (l : p - q < r) (z : 0 < r) : a < .ofReal r := lt_of_not_ge fun n => by
  obtain c | c := le_total 0 q
  · exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show p < r + q by linarith)).not_ge (ENNReal.ofReal_add_le.trans ((add_le_add n k).trans h))
  · exact ((ENNReal.ofReal_lt_ofReal_iff z).2 (show p < r by linarith)).not_ge (n.trans (le_self_add.trans h))

theorem norm_le_of_dvd' {x y : L} : y ∣ x → ‖x‖ ≤ ‖y‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..

namespace Setting
variable (R : Setting K F L G) {x : FunctionOperatorPair L G} {U : Submodule Lᵐᵒᵖ (FunctionOperatorPair L G)}

def old : F →+* FunctionOperatorPair L G := R.hom.toRingHom.prod R.ρ

@[simp] theorem fst_combination_eq_hom (s) : fst (R.old s) = R.hom s := rfl
@[simp] theorem snd_combination_eq_rho (s) : snd (R.old s) = R.ρ s := rfl
theorem apply_emb_eq_const (a) : R.old (emb K F a) = FunctionOperatorPair.const (R.j a) := Prod.ext (R.const a) (R.ambient.const a)

abbrev span (A : Set F) : Submodule Lᵐᵒᵖ (FunctionOperatorPair L G) := .span _ (R.old '' A)

theorem span_mono (l : A ⊆ B) : R.span A ≤ R.span B := Submodule.span_mono (image_mono l)

theorem const_mem (m : 1 ∈ A) (k) : FunctionOperatorPair.const k ∈ R.span A := by simpa using (R.span A).smul_mem (op k) (Submodule.subset_span ⟨1, m, rfl⟩)

theorem exists_mem_span {s} (m : s ∈ Submodule.span Lᵐᵒᵖ (R.hom '' A)) : ∃ x ∈ R.span A, fst x = s := by
  have := Submodule.map_span (⟨⟨fst, map_add _⟩, by simp⟩ : FunctionOperatorPair L G →ₗ[Lᵐᵒᵖ] G) (R.old '' A)
  rw [image_image] at this
  exact this.ge m

theorem exists_sites (m : x ∈ R.span A) : ∃ T : Set Site, T.Countable ∧ (∀ k, Lies Tᶜ k → Commute (FunctionOperatorPair.const k) x) ∧
    ∀ B, ∀ b ∈ B, Lies Tᶜ b → x * R.old b ∈ R.span (A * B) := by
  have comm {s k} (a : s ⫫ k) : Commute (FunctionOperatorPair.const k) (R.old s) :=
    Prod.ext ((emb L G).apart (R.hom.apart a).symm).commute (apart_ambient R.ambient a).symm.commute
  have l {T T' : Set Site} : (T ∪ T')ᶜ ⊆ Tᶜ ∧ (T ∪ T')ᶜ ⊆ T'ᶜ := by simp
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨s, m, rfl⟩ := m
    exact (exists_lies s).imp fun T h => ⟨h.1, fun k o => comm ⟨T, h.2, o⟩, fun B b n _ => Submodule.subset_span ⟨_, mul_mem_mul m n, map_mul ..⟩⟩
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨⟨T, c, p, q⟩, T', c', p', q'⟩ := And.intro p q
    exact ⟨_, c.union c', fun k o => (p k (o.mono l.1)).add_right (p' k (o.mono l.2)),
      fun B b n o => add_mul x y _ ▸ add_mem (q B b n (o.mono l.1)) (q' B b n (o.mono l.2))⟩
  | smul a x _ p =>
    obtain ⟨⟨T, c, p, q⟩, T', c', s⟩ := And.intro p (exists_lies a.unop)
    refine ⟨_, c.union c', fun k o => (p k (o.mono l.1)).mul_right ((Apart.commute ⟨_, s, o.mono l.2⟩).symm.map _), fun B b n o => ?_⟩
    rw [FunctionOperatorPair.smul_eq, (comm (Apart.symm ⟨_, s, o.mono l.2⟩)).right_comm]
    exact Submodule.smul_mem _ a (q B b n (o.mono l.1))

theorem exists_fold {ι : Type} [Fintype ι] {a : Matrix ι ι (FunctionOperatorPair L G)} (m : ∀ i j, a i j ∈ R.span A) :
    ∃ x ∈ R.span A, ∀ {C : Type} [OpField C] (f : FunctionOperatorPair L G →+* C), Mx.rk (a.map f) = Fintype.card ι * ‖f x‖ := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, zero_mem _, fun f => by simp [Subsingleton.elim (a.map f) 0]⟩
  choose T c comm _ using fun p : ι × ι => R.exists_sites (m p.1 p.2)
  obtain ⟨E, mul, sum⟩ := FormsAsCovers.Near.Lift.exists_units L ι
  obtain ⟨g, o⟩ := exists_copy_off E (countable_iUnion c)
  let f : L →+* FunctionOperatorPair L G := FunctionOperatorPair.const.comp (MulSemiringAction.toRingHom 𝔖 L g)
  exact ⟨_, sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ (op (g • E i j)) (m i j), rk_fold (E := fun i j => f (E i j))
    (fun _ _ _ _ => by rw [← map_mul, mul, apply_ite f, map_zero]) (by rw [← map_sum, sum, map_one])
    fun i j k l => comm (k, l) _ (((o.apply i).apply j).mono (compl_subset_compl.2 (subset_iUnion ..)))⟩

theorem Rk_comb (B : Finset F) (U) : Rk (.span Lᵐᵒᵖ (range fun a : B => R.old a)) U = Rk (R.span B) U := by rw [span, image_eq_range]; rfl

theorem excess_le_rk [Serves K F] (B : Finset F) {n : ℕ} (pos : 0 < n) (p : 0 < Λ) {g : Fin n → 𝔖} (fix : ∀ k t, g k (even t) = even t)
    (apart : Pairwise (Disjoint on fun k => g k '' R.S)) : excess K Λ (B : Set F) ∅ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * Mx.rk (.of fun k (a : B) => g k • R.ρ a) := by
  obtain ⟨e, z, ne, sep, mem, le⟩ := Powers.exists_spanning (K := K) B
  obtain ⟨c, o, big, inj⟩ := R.diffuse z pos
  have fixed {c : L} (o : Lies (range even) c) k : g k • c = c := o.fixed (forall_mem_range.2 (fix k))
  set M : Matrix _ _ L := .of fun k (a : B) => g k • R.ρ a
  have far : ev (R.j e) ⫫ M := Apart.symm <| (pi_apart (x := fun k (a : B) => g k • R.ρ a)).2 fun k => pi_apart.2 fun a => fixed (lies_ev (R.j e)) k ▸
    (apart_ambient R.ambient (R.j.apart ((emb K F).apart_iff.1 (sep a a.2 _ (Finset.mem_singleton_self _)).symm)).symm).smul (g k)
  have col : (fun k => g k • R.ρ z) ∈ Mx.img (ev (R.j e) • M) := by
    rw [Mx.img_eq_span]
    refine Submodule.span_mono ?_ (map_mem_span (ev.comp R.j.toRingHom) (.mk' (fun z k => g k • R.ρ z) fun _ _ => by ext; simp)
      (fun a x => funext fun k => by simp [R.ambient.const, fixed (lies_ev _)]) mem)
    rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, i, rfl⟩ := Finset.mem_smul_finset.1 m
    exact ⟨⟨a, i⟩, funext fun k => by simp [M, R.ambient.const, fixed (lies_ev _)]⟩
  have low : ‖c‖ ≤ ‖e‖ * Mx.rk M := by
    refine ((FormsAsCovers.Near.Lift.injective_iff_rk (g · • R.ρ z)).1 fun x h => inj g fix apart x (by simpa [fixed o] using h)).trans
      ((Mx.rk_le_of_le_map (a := ev (R.j e) • M) .id ?_).trans (by simp [Mx.rk_smul far]))
    rw [Submodule.map_id, Mx.img_eq_span, Submodule.span_le]
    exact range_subset_iff.2 fun _ => Submodule.smul_mem _ (op c) col
  refine le_of_mul_le_mul_left ?_ ne
  calc ‖e‖ * Volume.tail K Λ B ≤ _ := by simpa using Volume.le_tail_smul (K := K) p sep.symm
    _ ≤ _ := (le Λ).trans (big Λ p)
    _ ≤ _ := by grw [low, mul_left_comm]

theorem excess_le_snd [Serves K F] {B : Finset F} {n : ℕ} (pos : 0 < n) (p : 0 < Λ) (l : Rk (R.span B) U < .ofReal r) {y : L} (dvd : ∀ z ∈ U, y ∣ snd z) :
    excess K Λ (B : Set F) ∅ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * (r + n * ‖y‖) := by
  obtain ⟨g, fix, apart⟩ := FormsAsCovers.Near.Lift.exists_separate R.ambient.countable R.ambient.subset n
  obtain ⟨c, big, mem⟩ := exists_relations ((R.Rk_comb B U).trans_lt l)
  choose w e using fun b => dvd _ (mem b)
  grw [R.excess_le_rk B pos p fix apart]
  gcongr
  have eq : Matrix.of (fun k (a : B) => g k • R.ρ a) * c.map ev = Matrix.diagonal (fun k => g k • y) * Matrix.of (fun (k : Fin n) (b : B) => g k • w b) := Matrix.ext fun k b => by
    rw [Matrix.diagonal_mul]
    simpa [Matrix.mul_apply, Finset.smul_sum, fun c : L => (lies_ev c).fixed (forall_mem_range.2 (fix k))] using congrArg (g k • ·) (e b)
  have := Mx.rk_sylvester (.of fun k (a : B) => g k • R.ρ a) (c.map ev)
  grw [eq, Mx.rk_mul_le_left, Mx.rk_map (φ := (ev : L →+* L)) (by simp), Mx.rk_diagonal] at this
  simp only [rkOf_field, rank_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

variable [Serves K F] [Serves L G] [Algebra ℚ L]

theorem exists_large {B : Finset F} (p : 0 < Λ) (l : Rk (R.span B) U < .ofReal (Λ * r)) : ∃ u ∈ R.span B, u ∈ U ∧ excess K Λ (B : Set F) ∅ ≤ r + ‖fst u‖ := by
  rw [← Rk_comb, ← Variety.range_comb, Rk.range_left] at l
  obtain ⟨k, m, le⟩ := Free.exists_large (fun a : B => R.hom a) _ p l
  refine ⟨_, ?_, m, ?_⟩
  · exact (Variety.comb_apply (fun a : B => R.old a) k).symm ▸ sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, a.2, rfl⟩)
  · rw [← R.toChange.excess _ B.finite_toSet _ p, image_eq_range]; simpa using le

theorem exists_count {V} (h : IsFolner K ε A V) (one : 1 ∈ A) (m : x ∈ R.span A) : ∃ (B : Finset F) (Λ : ℝ) (w : F), ↑B ∈ V ∧ 1 ≤ ε * Λ ∧
    1 - ε ≤ excess K Λ (B : Set F) ∅ ∧ ‖w‖ ≤ ε ∧
    Rk (R.span B) ((left x).range ⊔ (left (R.old w)).range) + Rk (R.span B) ((left (R.old w)).range.comap (left x)) ≤ .ofReal (Λ * (1 + ε)) := by
  obtain ⟨T, c, -, mul⟩ := R.exists_sites m
  obtain ⟨B, v, off, Λ, large, rich, w, small, le⟩ := h T c
  refine ⟨B, Λ, w, v, large, rich, small, le_trans ?_ ((Rk_image_le R.j.toRingHom R.old.toAddMonoidHom (by simp [apply_emb_eq_const]) _ (Y := Variety.ideal K w) (Y' := (left (R.old w)).range)
    fun _ ⟨z, e⟩ => ⟨R.old z, by simp [e]⟩).trans le)⟩
  have := Rk.inf_right (R.span (A * (B : Set F))) ((left x).range ⊔ (left (R.old w)).range) (left (R.old w)).range
  rw [inf_of_le_right le_sup_right] at this
  refine le_trans (add_le_add (Rk.mono_left (R.span_mono (subset_mul_right _ one))) ?_) this.ge
  rw [← Rk.map_left]
  exact Rk.mono_left (le_inf ((Submodule.map_span_le ..).2 (forall_mem_image.2 fun b n => mul _ b n (off b n))) (le_sup_of_le_left LinearMap.map_le_range))

theorem le_of_isUnit {V} (h : IsFolner K (ε ^ 2) A V) (pos : 0 < ε) (one : 1 ∈ A) (m : x ∈ R.span A) (u : IsUnit (fst x)) :
    1 ≤ ‖snd x‖ + (5 * ε + 7 * ε ^ 2) := by
  obtain ⟨B, Λ, w, -, large, rich, small, le⟩ := R.exists_count h one m
  have p : 0 < Λ := pos_of_mul_pos_right (one_pos.trans_le large) (sq_nonneg ε)
  replace le := lt_of_add_le (r := 4 * ε ^ 2 * Λ) (q := Λ * (1 - 5 / 2 * ε ^ 2)) le (le_of_not_gt fun l => by
    obtain ⟨τ, -, ⟨z, e⟩, l⟩ := R.exists_large p l
    have := norm_le_of_dvd' (x := fst x * fst τ) (y := R.hom w) ⟨fst z, by simpa using congrArg fst e.symm⟩
    rw [rank_unit_mul u, OpHom.rank_map] at this
    linarith [pow_pos pos 2]) (by linarith) (by linarith)
  obtain ⟨y, a, b, y'⟩ := Variety.exists_gcd (snd x) (R.ρ w)
  have n0 := Nat.ceil_pos.2 (mul_pos pos p)
  have := R.excess_le_snd n0 p le (y := y) fun _ m => by
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    exact ⟨snd x * snd s + R.ρ w * snd t, by simp [mul_add, ← mul_assoc, a, b]⟩
  have lo := Nat.le_ceil (ε * Λ); have hi := Nat.ceil_lt_add_one (mul_pos pos p).le
  replace n0 := (Nat.cast_pos (α := ℝ)).2 n0
  generalize (⌈ε * Λ⌉₊ : ℝ) = n at *
  have e : (n⁻¹ + Λ⁻¹) * (4 * ε ^ 2 * Λ + n * ‖y‖) = 4 * ε * (ε * Λ / n) + ‖y‖ + 4 * ε ^ 2 + n / Λ * ‖y‖ := by field_simp; ring
  have k : n / Λ * ‖y‖ ≤ ε + ε ^ 2 := by grw [Laurent.rank_le_one, mul_one, div_le_iff₀ p]; linarith
  grw [e, (div_le_one n0).2 lo] at this
  rw [norm_hom R.ρ] at y'
  linarith

theorem snd_le (h : IsFolner K ε A {B | ∀ τ ∈ R.span B, ‖fst τ‖ ≤ ‖snd τ‖ + ε}) (pos : 0 < ε) (one : 1 ∈ A) (m : x ∈ R.span A) : ‖snd x‖ ≤ ‖fst x‖ + 8 * ε := by
  obtain ⟨B, Λ, w, v, large, rich, small, le⟩ := R.exists_count h one m
  have p : 0 < Λ := pos_of_mul_pos_right (one_pos.trans_le large) pos.le
  replace le := lt_of_add_le (r := Λ * (‖fst x‖ + 5 * ε)) (q := Λ * (1 - ‖fst x‖ - 3 * ε)) ((add_comm ..).trans_le le) (le_of_not_gt fun l => by
    obtain ⟨τ, -, m, l⟩ := R.exists_large p l
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    simp only [left_apply, map_add, map_mul, fst_combination_eq_hom] at l
    grw [norm_add_le, rank_mul_le_left, rank_mul_le_left, OpHom.rank_map] at l
    linarith) (by linarith) (by positivity)
  obtain ⟨τ, m, ⟨z, e⟩, l⟩ := R.exists_large p le
  have a := norm_le_of_dvd' (x := snd x * snd τ) (y := R.ρ w) ⟨snd z, by simpa using congrArg snd e.symm⟩
  have b : ‖snd x‖ + ‖snd τ‖ ≤ 1 + ‖snd x * snd τ‖ := by
    simpa [Mx.rk_unit, Matrix.mul_apply] using Mx.rk_sylvester (.of fun _ _ : Unit => snd x) (.of fun _ _ : Unit => snd τ)
  rw [norm_hom R.ρ] at a
  linarith [v τ m]

end Setting
end FormsAsCovers.Summit.Near
