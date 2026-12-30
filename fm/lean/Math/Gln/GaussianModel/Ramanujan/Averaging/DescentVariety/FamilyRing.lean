import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.BinaryFormSplittingFactor
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

namespace RamanujanBound.Average.Stage.Cover

open Polynomial Finset Function Variety
open scoped Classical

noncomputable section

variable {k : Type} [Field k] {P : Variety k} (B : P.Params) {u v : B.τ} {j : B.ι} {S : Type} [CommRing S]

def blk (j : B.ι) : Finset B.τ := {u | B.block u = j}

@[simp] theorem mem_blk : u ∈ blk B j ↔ B.block u = j := by simp [blk]

theorem exists_idx : ∃ f : B.τ → ℕ, ∀ j, Set.BijOn f (blk B j) (range #(blk B j)) := by
  choose f h using fun j => (blk B j).finite_toSet.exists_bijOn_of_encard_eq (t := (range #(blk B j) : Set ℕ))
    (by simp only [Set.encard_coe_eq_coe_finsetCard, card_range])
  exact ⟨fun v => f (B.block v) v, fun j => (h j).congr fun v m => by simp_all⟩

def idx : B.τ → ℕ := (exists_idx B).choose

theorem bijOn_idx (j) : Set.BijOn (idx B) (blk B j) (range #(blk B j)) := (exists_idx B).choose_spec j

theorem idx_cases (j) : ∀ d, d = 0 ∨ (∃ v, B.block v = j ∧ idx B v + 1 = d) ∨ #(blk B j) < d
  | 0 => .inl rfl
  | d + 1 => .inr <| (lt_or_ge d _).imp (fun l => by simpa using (bijOn_idx B j).surjOn (mem_range.2 l)) Nat.lt_succ_of_le

def form (j : B.ι) : P.A[X] := C (B.lead j) + ∑ v ∈ blk B j, monomial (idx B v + 1) (B.eqn v)

theorem form_zero : (form B j).coeff 0 = B.lead j := by simp [form]

theorem form_idx : (form B (B.block v)).coeff (idx B v + 1) = B.eqn v := by
  rw [form, coeff_add, finsetSum_coeff, sum_eq_single v (fun u m n => coeff_monomial_of_ne _ fun e =>
    n ((bijOn_idx B _).injOn m (by simp) (by omega))) (by simp)]
  simp

theorem natDegree_form : (form B j).natDegree ≤ #(blk B j) :=
  natDegree_C_add.trans_le <| natDegree_sum_le_of_forall_le _ _ fun _ m => (natDegree_monomial_le _).trans (mem_range.1 ((bijOn_idx B j).mapsTo m))

theorem form_mem (d) : (form B j).coeff d ∈ P.deg (B.deg j) := by
  obtain rfl | ⟨v, rfl, rfl⟩ | l := idx_cases B j d
  · exact form_zero B ▸ B.lead_mem j
  · exact form_idx B ▸ B.eqn_mem v
  · simp [coeff_eq_zero_of_natDegree_lt ((natDegree_form B).trans_lt l)]

theorem coeff_twistedLinearizations_mem {ι : Type} (X : Variety k) (T : Finset ι) {x : ι → Fin 2 → X.A} {w : ι → X.G} (h : ∀ i σ, x i σ ∈ X.deg (w i)) (d) :
    (∏ i ∈ T, lin (x i)).coeff d ∈ X.deg (∑ i ∈ T, w i) := by
  induction T using Finset.cons_induction generalizing d with
  | empty => cases d <;> simp [coeff_one, X.one_mem]
  | cons i T _ ih =>
    rw [prod_cons, sum_cons]
    cases d
    · rw [coeff_lin_zero]; exact X.mul_mem (h ..) (ih _) rfl
    · rw [coeff_lin_succ]; exact add_mem (X.mul_mem (h ..) (ih _) rfl) (X.mul_mem (h ..) (ih _) rfl)

def rep (v : B.τ) : B.τ := Set.rangeSplitting B.block ⟨_, v, rfl⟩

@[simp] theorem block_rep : B.block (rep B v) = B.block v := Set.apply_rangeSplitting ..
theorem rep_congr (e : B.block u = B.block v) : rep B u = rep B v := by simp only [rep, e]
@[simp] theorem rep_rep : rep B (rep B v) = rep B v := rep_congr B (block_rep B)

@[to_additive (dont_translate := k)] theorem prod_rep {M : Type} [CommMonoid M] (f : B.ι → M) :
    ∏ u ∈ blk B (B.block v), (if rep B u = u then f (B.block u) else 1) = f (B.block v) := by
  rw [prod_eq_single (rep B v) (fun u m n => by simp [rep_congr B ((mem_blk B).1 m), n.symm])] <;> simp

def wt (v : B.τ) : P.G × ({u // rep B u ≠ u} → ℤ) :=
  (if rep B v = v then B.deg (B.block v) else 0, fun u => (if u = v then 1 else 0) - if rep B u = v then 1 else 0)

theorem sum_wt : ∑ u ∈ blk B (B.block v), wt B u = (B.deg (B.block v), 0) :=
  Prod.ext (Prod.fst_sum.trans (sum_rep B _)) (funext fun u => by simp [Prod.snd_sum, wt])

theorem closure_wt : AddSubgroup.closure (.range (AddMonoidHom.inl ..) ∪ .range (wt B)) = ⊤ := (AddSubgroup.eq_top_iff' _).2 fun g => by
  have e (u : {u // rep B u ≠ u}) : wt B u = (0, Pi.single u 1) := Prod.ext (by simp [wt, u.2]) <| funext fun w => by
    have : rep B w ≠ u := fun e => u.2 (e ▸ rep_rep B)
    simp [wt, this, Pi.single_apply, Subtype.ext_iff]
  rw [show g = (g.1, 0) + ∑ u, g.2 u • wt B u by ext <;> simp [e, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  exact add_mem (AddSubgroup.subset_closure (.inl ⟨_, rfl⟩)) (sum_mem fun u _ => zsmul_mem (AddSubgroup.subset_closure (by simp)) _)

abbrev free : Variety k := (P.regrade (.inl _ ({u // rep B u ≠ u} → ℤ))).poly fun p : B.τ × Fin 2 => wt B p.1

abbrev freeMap : Map (free B) P := (P.regradeMap _).comp (polyMap ..)

def var (v : B.τ) (σ : Fin 2) : (free B).Form := polyVar _ _ (v, σ)

theorem sum_var : ∑ u ∈ blk B (B.block v), (var B u 0).deg = (freeMap B).deg (B.deg (B.block v)) := sum_wt B (v := v)

def ideal : Ideal (free B).A := .span <| .range fun p : B.τ × ℕ =>
  ((form B (B.block p.1)).map (freeMap B).ring).coeff p.2 - (∏ u ∈ blk B (B.block p.1), lin fun σ => (var B u σ).val).coeff p.2

instance : (free B).Homog (ideal B) := homog_span _ <| Set.forall_mem_range.2 fun p => ⟨(freeMap B).deg (B.deg (B.block p.1)),
  sub_mem (by rw [coeff_map]; exact Map.map_mem _ (form_mem B _))
    (by rw [← sum_var]; exact coeff_twistedLinearizations_mem (free B) _ (fun u σ => (var B u σ).mem) _)⟩

abbrev Q : Variety k := (free B).cut (ideal B)

def π : Map (Q B) P := (freeMap B).comp (cutMap ..)

instance : (π B).Linear := ⟨fun _ => rfl⟩

def x (v : B.τ) (σ : Fin 2) : (Q B).A := ((free B).cutMap (ideal B)).ring (var B v σ).val

def degree (v : B.τ) : (Q B).G := wt B v

def retract : (Q B).G →+ P.G := .fst ..

theorem retract_deg (g) : retract B ((π B).deg g) = g := rfl
theorem retract_degree : retract B (degree B v) = if rep B v = v then B.deg (B.block v) else 0 := rfl
theorem sum_degree (v) : ∑ u ∈ blk B (B.block v), degree B u = (π B).deg (B.deg (B.block v)) := sum_wt B
theorem degrees : AddSubgroup.closure (.range (π B).deg ∪ .range (degree B)) = ⊤ := closure_wt B
theorem x_mem (v σ) : x B v σ ∈ (Q B).deg (degree B v) := ((free B).cutMap (ideal B)).map_mem (var B v σ).mem

theorem irr_eq : (Q B).irr = P.irr.map (π B).ring := Ideal.map_map (freeMap B).ring ((free B).cutMap (ideal B)).ring

theorem map_form (v) : (form B (B.block v)).map (π B).ring = ∏ u ∈ blk B (B.block v), lin (x B u) := by
  have : ((form B (B.block v)).map (freeMap B).ring).map ((free B).cutMap (ideal B)).ring =
      (∏ u ∈ blk B (B.block v), lin fun σ => (var B u σ).val).map ((free B).cutMap (ideal B)).ring := Polynomial.ext fun d => by
    rw [coeff_map ((free B).cutMap _).ring, coeff_map ((free B).cutMap _).ring]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(v, d), rfl⟩)
  simp only [Polynomial.map_map, Polynomial.map_prod, map_lin] at this
  exact this

theorem exists_lift (φ : P.A →+* S) (y : B.τ → Fin 2 → S) (h : ∀ v, (form B (B.block v)).map φ = ∏ u ∈ blk B (B.block v), lin (y u)) :
    ∃ ψ : (Q B).A →+* S, ψ.comp (π B).ring = φ ∧ ∀ v σ, ψ (x B v σ) = y v σ := by
  obtain ⟨ψ, a, b⟩ : ∃ ψ : (free B).A →+* S, ψ.comp (freeMap B).ring = φ ∧ ∀ v σ, ψ (var B v σ).val = y v σ :=
    ⟨MvPolynomial.eval₂Hom φ (uncurry y), MvPolynomial.eval₂Hom_comp_C .., fun _ _ => MvPolynomial.eval₂_X ..⟩
  have l : ideal B ≤ RingHom.ker ψ := Ideal.span_le.2 <| Set.range_subset_iff.2 fun p => (RingHom.sub_mem_ker_iff _).2 <| by
    simp only [← coeff_map ψ, Polynomial.map_map, Polynomial.map_prod, map_lin, a, b, h]
  exact ⟨Ideal.Quotient.lift _ ψ l, a, b⟩

def mk : MvPolynomial (B.τ × Fin 2) P.A →+* (Q B).A := ((free B).cutMap (ideal B)).ring

theorem mk_eq (p) : mk B p = ∑ d ∈ p.support, (π B).ring (p.coeff d) * ∏ i : B.τ × Fin 2, x B i.1 i.2 ^ d i := by
  have : mk B = MvPolynomial.eval₂Hom (π B).ring fun i => x B i.1 i.2 :=
    MvPolynomial.ringHom_ext (fun _ => by rw [MvPolynomial.eval₂Hom_C]; rfl) fun _ => by rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [this, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

theorem mem_of_x {V : Subring (Q B).A} (h : ∀ a, (π B).ring a ∈ V) (h' : ∀ v σ, x B v σ ∈ V) (a) : a ∈ V := by
  obtain ⟨p, rfl⟩ : ∃ p, mk B p = a := Ideal.Quotient.mk_surjective a
  rw [mk_eq]
  exact sum_mem fun _ _ => V.mul_mem (h _) (prod_mem fun _ _ => V.pow_mem (h' ..) _)

theorem weight_eq {g d} {p : MvPolynomial (B.τ × Fin 2) P.A} (h : p ∈ (free B).deg (g, 0)) (m : d ∈ p.support) :
    (Finsupp.weight (fun p : B.τ × Fin 2 => wt B p.1) d).2 = 0 := by
  by_contra n
  have z := P.regrade_deg_eq_bot (.inl _ ({u // rep B u ≠ u} → ℤ)) (l := (g, 0) - Finsupp.weight (fun p : B.τ × Fin 2 => wt B p.1) d)
    fun l e => n (by simpa using congr($(e).2))
  exact MvPolynomial.mem_support_iff.1 m
    (z.le (((P.regrade (.inl _ ({u // rep B u ≠ u} → ℤ))).mem_poly fun p : B.τ × Fin 2 => wt B p.1).1 h d))

theorem mem_of_blocks {V : Subring (Q B).A} (h : ∀ a, (π B).ring a ∈ V) (h' : ∀ v (σ : B.τ → Fin 2), ∏ u ∈ blk B (B.block v), x B u (σ u) ∈ V)
    {g a} (ha : a ∈ (Q B).deg ((π B).deg g)) : a ∈ V := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : MvPolynomial (B.τ × Fin 2) P.A, p ∈ (free B).deg (g, 0) ∧ mk B p = a := ha
  rw [mk_eq]
  refine sum_mem fun d m => V.mul_mem (h _) ?_
  have eq (u) : d (rep B u, 0) + d (rep B u, 1) = d (u, 0) + d (u, 1) := by
    by_cases n : rep B u = u
    · rw [n]
    have := congrFun (weight_eq B hp m) ⟨u, n⟩
    simp [Finsupp.weight_eq_sum, Prod.snd_sum, wt, Fintype.sum_prod_type, mul_sub, sum_add_distrib] at this
    omega
  rw [Fintype.prod_prod_type, ← prod_fiberwise_of_maps_to (g := B.block) fun _ => mem_image_of_mem _]
  refine prod_mem (forall_mem_image.2 fun v _ => ?_)
  refine Set.mem_of_eq_of_mem ?_ (V.prod_mem (t := range (d (rep B v, 0) + d (rep B v, 1))) fun m _ => h' v fun u => if m < d (u, 0) then 0 else 1)
  rw [prod_comm (s := range _)]
  refine prod_congr rfl fun u m => ?_
  rw [← rep_congr B ((mem_blk B).1 m), eq, prod_range_add, prod_eq_pow_card (s := range _) (b := x B u 0) (by simp +contextual)]
  simp

instance [P.Projective] : AddGroup.FG (Q B).G := inferInstanceAs (AddGroup.FG (P.G × ({u // rep B u ≠ u} → ℤ)))

theorem finiteType [P.Projective] : Algebra.FiniteType k (Q B).A :=
  .of_surjective (A := MvPolynomial (B.τ × Fin 2) P.A) ⟨mk B, fun _ => rfl⟩ Ideal.Quotient.mk_surjective

end

end RamanujanBound.Average.Stage.Cover
