import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.WideModule

set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide.Cone
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Summit.Model Matrix Finset
open scoped ENNReal
variable {P A K κ : Type} [Divisors P] [Ring A] [OpField K] {d r : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c g : Deg H} {s t : A} {ε : ℝ}
  (C : Cone K F n)

def dim (a : Deg H) : ℝ := Mx.rk (C.act a a 1)

theorem up (m : s ∈ F.sec g) (a : Deg H) : s ∈ F.sec ↑(a + g - a) := by rwa [add_sub_cancel_left]

theorem isConvex_of_isConvex_sub (p : IsConvex a.1) (q : IsConvex (b - a).1) : IsConvex b.1 := sub_add_cancel b a ▸ Divisors.add_mem q p

section
variable (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ F.sec ↑(b - a))
include p q m

theorem act_one : C.act a b s * C.act a a 1 = C.act a b s := by rw [C.mul p p q (F.one_mem_sub a) m, mul_one]
theorem one_act : C.act b b 1 * C.act a b s = C.act a b s := by rw [C.mul p q q m (F.one_mem_sub b), one_mul]

theorem rk_le : Mx.rk (C.act a b s) ≤ C.dim a ∧ Mx.rk (C.act a b s) ≤ C.dim b :=
  ⟨(congrArg Mx.rk (C.act_one p q m)).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk (C.one_act p q m)).ge.trans (Mx.rk_mul_le_left ..)⟩

theorem rk_mul (o : IsConvex c.1) (k : t ∈ F.sec ↑(c - b)) : letI x := Mx.rk (C.act a c (t * s))
    x ≤ Mx.rk (C.act a b s) ∧ x ≤ Mx.rk (C.act b c t) ∧ Mx.rk (C.act b c t) + Mx.rk (C.act a b s) ≤ C.dim b + x := by
  rw [← C.mul p q o m k]
  refine ⟨Mx.rk_mul_le_right .., Mx.rk_mul_le_left .., ?_⟩
  have x := Rk.map_add_ker (Mx.lin (C.act b c t)) (Mx.img (C.act a b s)); have y := Rk.map_add_ker (Mx.lin (C.act b c t)) (Mx.img (C.act b b 1))
  rw [← Mx.img_mul] at x y
  have key : Rk (Mx.img (C.act b c t)) ⊥ + Rk (Mx.img (C.act a b s)) ⊥ ≤ Rk (Mx.img (C.act b b 1)) ⊥ + Rk (Mx.img (C.act b c t * C.act a b s)) ⊥ := by
    rw [← x, ← y, C.act_one q o k, add_right_comm, add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl (Rk.mono_left (inf_le_inf_right _ (Mx.img_le_img.2 ⟨_, (C.one_act p q m).symm⟩))))
  exact (ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)).ge.trans (ENNReal.toReal_le_add key (Rk.ne_top _ _) (Rk.ne_top _ _))

end

def Separates (x : κ → A) (g a : Deg H) : Prop := ∀ v ∈ Mx.img (C.act a a 1), (∀ j, C.act a (a + g) (x j) *ᵥ v = 0) → v = 0

variable {C}

theorem Separates.of_sum {ι : Type} [Fintype ι] {x : κ → A} {y : ι → A} (h : C.Separates x g a) (p : IsConvex a.1) (cg : IsConvex g.1) (m : ∀ i, y i ∈ F.sec g)
    (e : ∀ j, ∃ u : ι → A, (∀ i, u i ∈ F.sec 0) ∧ ∑ i, u i * y i = x j) : C.Separates y g a := fun v o z => h v o fun j => by
  have q : IsConvex (a + g).1 := Divisors.add_mem p cg
  obtain ⟨u, k, e⟩ := e j
  replace k i : u i ∈ F.sec ↑(a + g - (a + g)) := by simpa using k i
  refine e ▸ (sum_induction _ (fun s => s ∈ F.sec ↑(a + g - a) ∧ C.act a (a + g) s *ᵥ v = 0) (fun _ _ x y => ⟨add_mem x.1 y.1, by rw [C.add p q x.1 y.1, add_mulVec, x.2, y.2, add_zero]⟩)
    ⟨zero_mem _, ?_⟩ fun i _ => ⟨F.mul_mem_sub (up (m i) a) (k i), by rw [← C.mul p q q (up (m i) a) (k i), ← mulVec_mulVec, z, mulVec_zero]⟩).2
  rw [show C.act a (a + g) 0 = 0 by simpa using C.add p q (zero_mem _) (zero_mem _), zero_mulVec]

variable (p : IsConvex a.1) (cg : IsConvex g.1) (pos : 0 < ε)
include p cg pos

theorem exists_injective {x : ℕ → A} (mem : ∀ c, x c ∈ F.sec g) (comm : ∀ i j, Commute (x i) (x j))
    (free : ∀ b, IsConvex (b - a).1 → ∀ c : Fin (r + 1) → ℕ, c.Injective → C.Separates (x ∘ c) g b) : ∃ c, C.dim a ≤ Mx.rk (C.act a (a + g) (x c)) + ε := by
  let N (b c) := Mx.img (C.act b b 1) ⊓ (Mx.lin (C.act b (b + g) (x c))).ker
  have key (k : ℕ) : ∀ b (S : Fin (r + 1) → Finset ℕ) v, IsConvex (b - a).1 → Pairwise (fun i j => Disjoint (S i) (S j)) → ∑ j, #(S j) < k → (∀ j, v ∈ (S j).sup (N b)) → v = 0 := by
    induction k with intro b S v late apart few m
    | zero => omega
    | succ k ih =>
    by_cases! none : ∃ j, S j = ∅
    · exact none.elim fun j e => by simpa [e] using m j
    choose c o using none
    have cb := isConvex_of_isConvex_sub p late
    have q : IsConvex (b + g).1 := Divisors.add_mem cb cg
    refine free b late c (fun i j e => by_contra fun ne => disjoint_left.1 (apart ne) (o i) (e ▸ o j)) v (Finset.sup_le (f := N b) (fun _ _ => inf_le_left) (m 0)) fun j => ?_
    refine ih (b + g) (fun i => (S i).erase (c j)) _ (by rw [add_sub_right_comm]; exact Divisors.add_mem late cg) (fun _ _ ne => (apart ne).mono (erase_subset ..) (erase_subset ..))
      ((sum_lt_sum (f := fun i => #((S i).erase (c j))) (fun _ _ => card_erase_le) ⟨j, mem_univ _, card_erase_lt_of_mem (o j)⟩).trans_le (Nat.le_of_lt_succ few))
      fun i => (Finset.sup_le fun e k w z => ?_ : _ ≤ Submodule.comap (Mx.lin (C.act b (b + g) (x (c j)))) _) (m i)
    replace z : C.act b (b + g) (x e) *ᵥ w = 0 := z.2
    obtain rfl | ne := eq_or_ne e (c j)
    · rw [Submodule.mem_comap, Mx.lin_apply, z]; exact zero_mem _
    have mul i j := C.mul (c := b + g + g) cb q (Divisors.add_mem q cg) (up (mem i) _) (up (mem j) _)
    exact le_sup (f := N (b + g)) (mem_erase.2 ⟨ne, k⟩) ⟨Mx.img_le_img.2 ⟨_, (C.one_act cb q (up (mem _) _)).symm⟩ ⟨w, rfl⟩,
      show C.act _ _ _ *ᵥ (C.act _ _ _ *ᵥ w) = 0 by rw [mulVec_mulVec, mul, (comm ..).eq, ← mul, ← mulVec_mulVec, z, mulVec_zero]⟩
  obtain ⟨k, lt⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 (div_pos pos r.cast_add_one_pos)).ne' (Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ (Fin (n a) → K)) ⊥)
  obtain ⟨c, S, apart, small⟩ := Generic.exists_greedy Rk (N a) (lt.trans_le (mul_le_mul' le_self_add le_rfl)) (r + 1)
  have le : Rk (N a c) ⊥ ≤ .ofReal ε := (Rk.anti_right fun v m => key _ a S v (by rw [sub_self]; exact (convex P).Convex.zero_mem) apart (Nat.lt_succ_self _) ((Submodule.mem_iInf _).1 m)).trans <|
    (Rk.iInf_le_sum ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => (small j).2).trans_eq (by rw [← ENNReal.ofReal_nsmul]; congr 1; simp; field_simp))
  have y := Rk.map_add_ker (Mx.lin (C.act a (a + g) (x c))) (Mx.img (C.act a a 1))
  rw [← Mx.img_mul, C.act_one (b := a + g) p (Divisors.add_mem p cg) (up (mem c) a)] at y
  exact ⟨c, (congrArg ENNReal.toReal y).ge.trans (ENNReal.toReal_add_le.trans (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal pos.le le)))⟩

theorem eventually_injective {Λ : Type} [CommRing Λ] (χ : Λ →+* A) (const : ∀ c, χ c ∈ F.sec 0 ∧ ∀ s, Commute (χ c) s) {t : κ → Λ} (many : Pairwise fun i j => IsUnit (t i - t j))
    {y : Fin (r + 1) → A} (mem : ∀ j, y j ∈ F.sec g) (comm : ∀ i j, Commute (y i) (y j)) (free : ∀ b, IsConvex (b - a).1 → C.Separates y g b) :
    ∀ᶠ c in cofinite, C.dim a ≤ Mx.rk (C.act a (a + g) (∑ j, χ (t c ^ j.1) * y j)) + ε := by_contra fun no => by
  let e := Set.Infinite.natEmbedding _ no
  have sec c : ∑ j, χ (t c ^ j.1) * y j ∈ F.sec g := sum_mem fun j _ => by simpa only [zero_add] using F.mul (const _).1 (mem j)
  refine (exists_injective (C := C) (r := r) p cg pos (fun c => sec (e c)) (fun _ _ => .sum_left _ _ _ fun i _ => .sum_right _ _ _ fun j _ =>
    ((const _).2 _).mul_left (((const _).2 _).symm.mul_right (comm i j))) fun b late c inj => (free b late).of_sum (isConvex_of_isConvex_sub p late) cg (fun _ => sec _) fun j => ?_).elim fun c => (e c).2
  obtain ⟨B, inv⟩ := ((isUnit_iff_isUnit_det (vandermonde fun i => t (e (c i)))).2 (by
    rw [det_vandermonde]
    exact IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j m => many ((Subtype.val_injective.comp (e.injective.comp inj)).ne (mem_Ioi.1 m).ne'))).exists_left_inv
  refine ⟨fun i => χ (B j i), fun _ => (const _).1, .trans ?_ (show ∑ k, χ ((1 : Matrix _ _ Λ) j k) * y k = y j by simp [one_apply])⟩
  simp only [← inv, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Function.comp_apply, _root_.map_mul, mul_assoc, vandermonde_apply]
  exact sum_comm

end FormsAsCovers.Summit.Robustness.Link.Wide.Cone
