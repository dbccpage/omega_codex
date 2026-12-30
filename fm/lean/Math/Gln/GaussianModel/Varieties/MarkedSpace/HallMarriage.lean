import Gln.GaussianModel.Varieties.MarkedSpace.Pairing
import Gln.GaussianModel.Cohomology.Formula.Marriage.Main

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology Submodule Filter GaussianFoundations.Laurent Finset
open GaussianFoundations (Site)
open GaussianCohomology.Formula (img pre keeping Definable Coeffs words)
open FormsAsCovers.Hall (IsUnits)

section
variable {Λ C J V V' α : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [Ring C] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype α]

def gain (x : Marked Λ C J V) (y : Marked Λ C J V') (s : Finset J) (w : Option J → C) (P : Conds J C α) (o : α → C) : ℝ :=
  rdim Λ ↥((x.sol P).map (x.form o) ⊓ x.solve s w) - rdim Λ ↥((y.sol P).map (y.form o) ⊓ y.solve s w)

end

namespace Marriage
variable {N C J σ α : Type} [Ring N] [Ring C] [Fintype σ] [DecidableEq σ] [Fintype α] {c : C →+* N} {s : Finset J}

def shaped (c : C →+* N) (G K : Bool → σ → N) : Subring N where
  carrier := {a | (∃ M : Matrix σ σ C, ∀ b l, a * G b l = ∑ k, G b k * c (M k l)) ∧ ∀ b k, ∃ t, a * K b k = K b k * t}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp [Matrix.one_apply]⟩, fun _ _ => ⟨1, by simp⟩⟩
  neg_mem' := fun ⟨⟨M, e⟩, h⟩ => ⟨⟨-M, by simp [e]⟩, fun b k => let ⟨t, e⟩ := h b k; ⟨-t, by simp [e]⟩⟩
  add_mem' := fun ⟨⟨M, e⟩, h⟩ ⟨⟨M', e'⟩, h'⟩ => ⟨⟨M + M', by simp [add_mul, mul_add, sum_add_distrib, e, e']⟩, fun b k =>
    let ⟨t, e⟩ := h b k; let ⟨t', e'⟩ := h' b k; ⟨t + t', by rw [add_mul, mul_add, e, e']⟩⟩
  mul_mem' := fun ⟨⟨M, e⟩, h⟩ ⟨⟨M', e'⟩, h'⟩ => ⟨⟨M * M', fun b l => by
    rw [mul_assoc, e']; simpa [Matrix.mul_apply, mul_sum, ← mul_assoc, e, sum_mul] using sum_comm⟩, fun b k =>
    let ⟨t, e⟩ := h b k; let ⟨t', e'⟩ := h' b k; ⟨t * t', by rw [mul_assoc, e', ← mul_assoc, e, mul_assoc]⟩⟩

theorem exists_formula {E : Bool × σ → Bool × σ → N} (u : IsUnits E) (o) {q : Bool → σ → N} {f : Bool → Option J → N} (comm : ∀ b a j, Commute (c a) (f b j))
    (m : σ → Option J) (hm : ∀ k, m k ∈ s.insertNone) (idem : ∀ b k, q b k * q b k = q b k) (hq : ∀ b k v, v * q b k = v ↔ v ∈ (ofKernels c _ (comm b)).part (m k))
    (eq : ∀ i j b k, Commute (E i j) (q b k)) (ec : ∀ i j a, Commute (E i j) (c a)) (k₀ : σ) {U}
    (d : Definable (shaped c (fun b k => E (b, k) o * q b k) fun b k => E (b, k) o * (1 - q b k)) U) :
    ∃ (α : Type) (_ : Fintype α) (P : Conds J C α) (out : α → C), P.Uses s ∧ ∀ b, letI x := ofKernels c _ (comm b)
      img U (E (b, k₀) o * q b k₀) ≤ (x.sol P).map (x.form out) ∧ img ((x.sol P).map (x.form out)) (E o o) ≤ img U (E (b, k₀) o) := by
  classical
  obtain ⟨t, rfl⟩ := d
  choose M hM using fun a : shaped c (fun b k => E (b, k) o * q b k) (fun b k => E (b, k) o * (1 - q b k)) => a.2.1
  let P : Conds J C (t.ι × σ) := (.range fun a => (m a.2, Pi.single a ((m a.2).elim 0 fun _ => 1))) ∪ .range fun e : t.κ × σ => (none, fun a => M (t.eqs a.1 e.1) a.2 e.2)
  have mem (b r) : r ∈ (ofKernels c _ (comm b)).sol P ↔ (∀ a, r a * q b a.2 = r a) ∧ ∀ e l, ∑ i, ∑ k, r (i, k) * c (M (t.eqs i e) k l) = 0 := by
    simp only [mem_sol, P, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, ← and_assoc, hq]
    refine and_congr (forall_and.symm.trans (forall_congr' fun a => ?_)) (by simp [Fintype.sum_prod_type])
    cases m a.2 <;> simp [Pi.single_apply]
  refine ⟨_, inferInstance, P, fun a => M (t.out a.1) a.2 k₀, Conds.uses_iff.2 ⟨Set.toFinite _, by rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩); exacts [hm _, by simp]⟩,
    fun b => ⟨Formula.img_le.2 fun _ h' => ?_, Formula.img_le.2 ?_⟩⟩
  · obtain ⟨v, h, rfl⟩ := (t.mem_space _).1 h'
    have key (a : t.ι → _) (l) : ∑ i, ∑ k, v i * (E (b, k) o * q b k) * c (M (a i) k l) = (∑ i, v i * (a i).1) * (E (b, l) o * q b l) := by
      simp only [sum_mul, mul_assoc (v _), hM, mul_sum]
    refine ⟨fun a => v a.1 * (E (b, a.2) o * q b a.2), (mem ..).2 ⟨by simp [mul_assoc, idem], fun e l => (key ..).trans (mul_eq_zero_of_left (h e) _)⟩, ?_⟩
    simpa [Fintype.sum_prod_type] using key t.out k₀
  · rintro _ ⟨r, h, rfl⟩
    obtain ⟨fix, h⟩ := (mem ..).1 h
    let v (i) := ∑ k, r (i, k) * E o (b, k)
    have row (i b' k) : v i * E (b', k) o = if b = b' then r (i, k) * E o o else 0 := by simp [v, sum_mul, mul_assoc, u.mul, ite_and]
    have top (i b' k) : v i * E (b', k) o * q b' k = v i * E (b', k) o := by
      rw [row]; split_ifs with e; exacts [by rw [← e, (eq ..).right_comm, fix (i, k)], zero_mul _]
    have key (a : t.ι → _) (b' l) : (∑ i, v i * Subring.subtype _ (a i)) * E (b', l) o = if b = b' then (∑ i, ∑ k, r (i, k) * c (M (a i) k l)) * E o o else 0 := by
      have (i : _) : v i * (a i).1 * E (b', l) o = ∑ k, v i * E (b', k) o * c (M (a i) k l) := by
        obtain ⟨t, e⟩ := (a i).2.2 b' l
        rw [mul_assoc, show E (b', l) o = E (b', l) o * q b' l + E (b', l) o * (1 - q b' l) by noncomm_ring, mul_add, e, hM]
        simp [mul_add, mul_sum, mul_sub, ← mul_assoc, top]
      simp only [sum_mul, Subring.coe_subtype, this, row]
      split_ifs <;> simp [(ec ..).right_comm]
    refine ⟨_, (t.mem_space _).2 ⟨v, fun e => ?_, rfl⟩, (key ..).trans (by simp [Fintype.sum_prod_type])⟩
    refine (show ∀ y : N, y = ∑ i, y * E i i by simp only [← mul_sum, u.sum, mul_one, implies_true]) _ |>.trans ?_
    refine sum_eq_zero fun i _ => ?_
    rw [show E i i = E (i.1, i.2) o * E o i by simp [u.mul], ← mul_assoc, key]; simp [h]

theorem keeping_solve {f : Option J → N} {e : N} (k w) (a : ∀ a, Commute e (c a)) (b : ∀ j, Commute e (f j)) : e ∈ keeping ((ofKernels c f k).solve s w) := fun v => by
  simp +contextual [mem_solve_kernels, (a _).right_comm, (b _).right_comm]

theorem keeping_formula {f : Option J → N} {e : N} (k P) (o : α → C) (a : ∀ a, Commute e (c a)) (b : ∀ j, Commute e (f j)) :
    e ∈ keeping (((ofKernels c f k).sol P).map ((ofKernels c f k).form o)) := by
  rintro _ ⟨r, h, rfl⟩
  have key (o) : (ofKernels c f k).form o (r · * e) = (ofKernels c f k).form o r * e := by simp [sum_mul, (a _).right_comm]
  rw [SetLike.mem_coe, mem_sol] at h
  refine ⟨_, (mem_sol _).2 ⟨fun i => ((b _).right_comm _).trans (mul_eq_zero_of_left (h.1 i) _), fun ⟨j, o⟩ m => ?_⟩, key o⟩
  rw [key]; cases j; exacts [mul_eq_zero_of_left (h.2 _ m) _, ((b _).right_comm _).trans (mul_eq_zero_of_left (h.2 _ m) _)]

theorem rdim_eq_card_mul_rdim_corner [Norm N] [Neumann N] {E : σ → σ → N} (u : IsUnits E) (o) {X} (k : ∀ i j, E i j ∈ keeping X) : rdim N X = Fintype.card σ * rdim N (img X (E o o)) := by
  rw [← realDim_map_eq₂ (A := X) (g := .pi fun i => .mulRight N (E i o)) fun v _ h => ?_, show X.map _ = .pi .univ fun _ => img X (E o o) from le_antisymm ?_ fun r m => ?_]
  · simp [rdim_submodule_pi_eq_sum]
  · rintro _ ⟨v, m, rfl⟩ i _; exact ⟨_, k i o v m, by simp [mul_assoc, u.mul]⟩
  · choose v m e using fun i => m i trivial
    exact ⟨∑ i, v i * E o i, sum_mem fun i _ => k _ _ _ (m i), funext fun i => by simp [← e, mul_assoc, u.mul]⟩
  · rw [← mul_one v, ← u.sum, mul_sum]
    exact sum_eq_zero fun i _ => by simpa [mul_assoc, u.mul] using congr($h i * E o i)

end Marriage

open Marriage in
theorem hall_wild {R J : Type} [OpField R] [RamanujanBound.IsHard (lin R)] [Countable J] (f : Bool → Option J → R) (s : Finset J) :
    ∃ S : Set Site, S.Countable ∧ Lies S f ∧ ∀ {N C κ : Type} [Ring N] [Norm N] [Neumann N] [Ring C] [Fintype κ] {ρ : R →+* N} {c : C →+* N}, Coeffs ρ S (.range c) →
      ∀ (comm : ∀ b a j, Commute (c a) (ρ (f b j))) (w : κ → Option J → C) {T}, T.Countable → Disjoint S T → ∀ ε > 0, letI x (b) := ofKernels c _ (comm b)
      ∃ ψ, Lies Tᶜ ψ ∧ Carries s ε (f false) (f true) ψ ∧ ∀ k, ∃ (α : Type) (_ : Fintype α) (P : Conds J C α) (o : α → C), P.Uses s ∧
        rdim N ↥((x false).solve s (w k) ⊓ (LinearMap.mulRight N (ρ ψ)).ker) ≤ gain (x false) (x true) s (w k) P o + ε := by
  classical
  let p (b) (k : s.insertNone) := proj (f b none) (f b k)
  let k₀ : s.insertNone := ⟨none, by simp⟩
  let o := (false, k₀)
  have : Nonempty s.insertNone := ⟨k₀⟩
  obtain ⟨A, cA, l⟩ := exists_lies (f, p)
  obtain ⟨E, B, u, cB, d, lE⟩ := FormsAsCovers.Hall.exists_units (R := R) (ι := Bool × s.insertNone) cA
  obtain ⟨lf, lp⟩ := lies_prod.1 l
  have ep (i j b k) : Commute (E i j) (p b k) := ((lE i j).apart ((lp.apply b).apply k) d.symm).commute
  have ef (i j b k) : Commute (E i j) (f b k) := ((lE i j).apart ((lf.apply b).apply k) d.symm).commute
  have pp (b k) : p b k * p b k₀ = p b k := (mul_proj (.id R)).2 ⟨proj_left, proj_left⟩
  replace lE (i j) : Lies (A ∪ B) (E i j) := (lE i j).mono (by simp)
  replace lf : Lies (A ∪ B) f := lf.mono (by simp)
  refine ⟨_, cA.union cB, lf, fun {N C κ} _ _ _ _ _ ρ c co comm w T cT dT ε pos => ?_⟩
  let x (b) := ofKernels c _ (comm b)
  let z (k) := ∑ b, E (b, k) (b, k₀) * p b k
  have zE (k b l i) : z k * E (b, l) i = if k₀ = l then E (b, k) i * p b k else 0 := by cases b <;> simp [z, add_mul, ← (ep ..).right_comm, u.mul]
  have Ez (k b i) : E i (b, k) * z k = E i (b, k₀) * p b k := by cases b <;> simp [z, mul_add, ← mul_assoc, u.mul]
  have ec (i j a) : Commute (ρ (E i j)) (c a) := let ⟨_, _, d, m⟩ := Formula.mem_off.1 (co.off ⟨a, rfl⟩); FormsAsCovers.Hall.wild_commute m (lE i j) d.symm
  have word {a} (l : Lies (A ∪ B) a) := Formula.arrow_mem_words (fun x : lying R (A ∪ B) => ρ x) (.range c) ⟨a, l⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, Fintype.card (Bool × s.insertNone) = n := ⟨_, rfl⟩
  have np : 0 < n := hn ▸ by positivity
  obtain ⟨U, dU, h⟩ := Formula.marriage (z := z) (A := fun k => img ((x false).solve s (w k)) (ρ (E o o))) (C := fun _ => pre ⊥ (ρ (E (true, k₀) o))) (cA.union cB)
    (lies_pi.2 fun k => (lying R _).sum_mem fun b _ => (lying R _).mul_mem (lE ..) (((lp.apply b).apply k).mono (by simp))) (fun _ => co)
    (fun k => .img (.inf (Definable.bot.pre (word ((lf.apply _).apply _))) <| by
      rw [iInf_subtype']
      exact .iInf fun ⟨j, _⟩ => .pre (by cases j; exacts [.bot, Definable.bot.pre (word ((lf.apply _).apply _))]) (Formula.mem_words ⟨w k j, rfl⟩)) (word (lE ..)))
    (fun _ => Definable.bot.pre (word (lE ..))) (div_pos pos np)
  obtain ⟨ψ, lψ, near, h⟩ := Formula.frequently_homs.1 h T cT dT _ (div_pos pos np)
  let φ := ∑ i, E i o * ψ * E (true, k₀) i
  have φE (i j) : φ * E i j = E i o * ψ * E (true, k₀) j := by simp only [φ, sum_mul, mul_assoc, u.mul]; simp
  have Eφ (i j) : Commute (E i j) φ := .trans (by simp only [φ, mul_sum, ← mul_assoc, u.mul]; simp) (φE i j).symm
  refine ⟨φ, (lying R _).sum_mem fun i _ => mul_mem (mul_mem ((lE ..).mono dT.subset_compl_right) lψ) ((lE ..).mono dT.subset_compl_right),
    fun j m => norm_proj_le.1 ?_, fun k => ?_⟩
  · have (i : _) : p false ⟨j, m⟩ * (E i o * ψ * E (true, k₀) i * f true j) = E i (false, ⟨j, m⟩) * (z ⟨j, m⟩ * ψ - ψ * z ⟨j, m⟩) * (E (true, k₀) i * f true j) := by
      have : p true ⟨j, m⟩ * f true j = 0 := proj_right
      rw [mul_sub, sub_mul, ← mul_assoc _ (z _), Ez, (ep ..).eq]; simp only [mul_assoc]; rw [← mul_assoc (z _), zE]; simp [mul_assoc, this, o]
    rw [sum_mul, mul_sum]
    exact (norm_sum_le_of_le _ fun i _ => (congrArg _ (this i)).trans_le ((rank_mul_le_mid ..).trans (near _))).trans (by rw [sum_const, card_univ, nsmul_eq_mul, hn, mul_div_cancel₀ _ np.ne'])
  have hq (b k v) : v * ρ (p b k) = v ↔ v ∈ (x b).part k := (mul_proj ρ).trans (by rcases k with ⟨_ | _, _⟩ <;> simp [x])
  obtain ⟨α, _, P, out, uses, le⟩ := exists_formula (u.map ρ) o (q := (ρ <| p · ·)) comm Subtype.val (·.2) (by simp [p, ← map_mul]) hq (fun _ _ _ _ => (ep ..).map ρ) ec k₀
    (U := U k) <| (dU k).mono <| Formula.words_le (fun k => ⟨⟨.single k k₀ 1, fun b l => by
        simp only [Function.comp, ← map_mul, ← mul_assoc, zE]; by_cases e : k₀ = l
        · simp [← e, mul_assoc, pp, Matrix.single_apply]
        · simp [e]⟩, fun b l => ⟨0, by
        simp only [Function.comp, ← map_one ρ, ← map_sub, ← map_mul, ← mul_assoc, zE]; split_ifs with e; exacts [by simp [← e, mul_sub, mul_assoc, pp], by simp]⟩⟩) <|
      Set.range_subset_iff.2 fun a =>
        have cp (b k) : Commute (ρ (p b k)) (c a) :=
          let ⟨_, _, d, m⟩ := Formula.mem_off.1 (co.off ⟨a, rfl⟩); FormsAsCovers.Hall.wild_commute m (((lp.apply b).apply k).mono (by simp)) d.symm
        ⟨⟨.diagonal fun _ => a, fun b l => by simp [Matrix.diagonal_apply, apply_ite, ((ec ..).mul_left (cp ..)).eq]⟩,
          fun b l => ⟨_, ((ec ..).mul_left ((Commute.one_left _).sub_left (cp ..))).symm⟩⟩
  refine ⟨α, inferInstance, P, out, uses, ?_⟩
  have ks (b i j) := keeping_solve (s := s) (comm b) (w k) (ec i j) fun _ => (ef ..).map ρ
  have a (b) := rdim_eq_card_mul_rdim_corner (u.map ρ) o fun i j => Formula.keeping_inf (keeping_formula (comm b) P out (ec i j) fun _ => (ef ..).map ρ) (ks b i j)
  have b := rdim_eq_card_mul_rdim_corner (X := img ((x false).solve s (w k)) (ρ φ)) (u.map ρ) o fun i j => Formula.keeping_img (ks false i j) ((Eφ i j).map ρ)
  have one : rdim N ↥(img ((x false).solve s (w k)) (ρ (E o o)) ⊓ U k) ≤ rdim N (img (((x false).sol P).map ((x false).form out) ⊓ (x false).solve s (w k)) (ρ (E o o))) := by
    refine realModuleDim_mono ?_
    rintro _ ⟨⟨v, m, rfl⟩, m'⟩
    have i : v * ρ (E o o) * ρ (E o o) = v * ρ (E o o) := by simp [mul_assoc, (u.map ρ).mul]
    have := (le false).1 (Formula.mul_mem_img (v := v * ρ (E o o)) m')
    rw [← mul_assoc, i, (hq false k₀ _).2 (ks false o o v m).1] at this
    exact ⟨_, ⟨this, ks false o o v m⟩, i⟩
  have two := realModuleDim_mono ((Formula.img_mono (inf_le_left (b := (x true).solve s (w k)))).trans (le true).2)
  have three : _ + rdim N (img ((x false).solve s (w k)) (ρ φ)) = _ := realModuleDim_inf_ker_add_map (.mulRight N (ρ φ)) _
  specialize h k
  rw [← Formula.relDim_img_eq_relDim_pre, ← Formula.relDim_img_eq_relDim_pre, Formula.relDim_bot, Formula.relDim_bot, Formula.relDim_eq_sub_inf] at h
  rw [Formula.img_img, Formula.img_img, ← mul_assoc, ← map_mul, ← map_mul] at h
  rw [Formula.img_img, ← map_mul, φE] at b
  rw [eq_sub_of_add_eq three, gain, a, a, b, rdim_eq_card_mul_rdim_corner (u.map ρ) o (ks false), hn, ← mul_div_cancel₀ ε np.ne']
  linear_combination n * (h + one + two)

end GaussianVarieties.Marked
