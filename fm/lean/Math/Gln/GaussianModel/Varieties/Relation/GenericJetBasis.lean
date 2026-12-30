import Gln.GaussianModel.Varieties.Relation.JetUpperBound
import Gln.GaussianModel.Varieties.Relation.Transport

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open RamanujanBound (IsHard copyAlong)
variable {S : Blocks} {F R : Type} [OpField F] [OpField R] [Algebra Qbar R] {δ : ℝ}

variable (S δ) in
def Blocks.jetRank : ℝ := ∏ i, if S.moving i then δ ^ (S.factor i).d / (S.factor i).d.factorial else 1

theorem Blocks.jetRank_pos (pos : 0 < δ) : 0 < S.jetRank δ := Finset.prod_pos fun _ _ => by positivity

namespace Omega
variable {n a : ℕ}

set_option backward.isDefEq.respectTransparency false in
open Jets in
theorem exists_independent (X : RamanujanBound.Variety Qbar) [e : Embedded X S] (z : Size S) {v : S.ι → ℕ} (l : z.t ≤ v + 1) (s) (reg : (e.axes s).val 0 ∈ nonZeroDivisors X.A) :
    ∃ V : Fin z.rank → X.deg (e.unit v), ∀ g : _ → X.A,
    (X.fst X).ring ((e.axes s).val 0) * ∑ p, (X.snd X).ring (g p) * (X.fst X).ring (V p) ∈ e.thick z.t → g = 0 := by
  obtain ⟨N, D, ζ, W⟩ := exists_words X
  have := (minimalPrimes.finite_of_isNoetherianRing X.A).to_subtype
  have ex (n) (k : n ≤ z.rank) : ∃ V : Fin n → X.deg (e.unit v), ∀ P, LinearIndependent P.1.ResidueField fun p => genericJet D z.t P ((X.fst X).ring (V p)) := by
    induction n with
    | zero => exact ⟨0, fun _ => linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨V, ind⟩ := ih (by omega)
      let j (P : minimalPrimes X.A) : X.deg (e.unit v) →ₗ[Qbar] boundedMultiIndices z.t → P.1.ResidueField :=
        ⟨⟨fun a => genericJet D z.t P ((X.fst X).ring a), fun _ _ => funext fun _ => by simp only [genericJet, Submodule.coe_add, map_add]; rfl⟩, fun c a => funext fun _ => by
          simp only [genericJet, Submodule.coe_smul, Pi.smul_apply]
          rw [Algebra.smul_def, map_mul, RamanujanBound.Variety.Map.Linear.commutes, ← RamanujanBound.Variety.Map.Linear.commutes (f := X.snd X), FirstVariableOperator.map_mul, map_mul,
            ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]; rfl⟩
      obtain ⟨a, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : minimalPrimes X.A =>
          ((Submodule.span P.1.ResidueField (.range (j P ∘ V))).restrictScalars Qbar).comap (j P)) fun P q => by
        have := finrank_le_of_span_eq_top (v := j P ∘ V) (top_unique ((W.span l P).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (Submodule.eq_top_iff'.1 q)))))
        simp [z.card_boundedMultiIndices] at this; omega
      exact ⟨Fin.cons a V, fun P => show LinearIndependent _ (j P ∘ Fin.cons a V) by rw [Fin.comp_cons]; exact linearIndependent_finCons.2 ⟨ind P, h P⟩⟩
  refine (ex _ le_rfl).imp fun V ind g m => ?_
  let I := ⨆ i, affine e i ^ z.t i
  obtain ⟨k, h⟩ : (X.snd X).ring ((e.axes s).val 0) ∈ Ideal.radical (Submodule.comap (.mulRight _ (∑ p, (X.snd X).ring (g p) * (X.fst X).ring (V p))) I) := by
    refine Ideal.radical_eq_sInf (R := (X.prod X).A) _ ▸ Submodule.mem_sInf.2 fun P ⟨le, prime⟩ => ?_
    have same (i p) := Ideal.Quotient.eq.2 (prime.mem_of_pow_mem _ (le (Ideal.mul_mem_right _ _ (Ideal.mem_iSup_of_mem i (Ideal.pow_mem_pow (diff_mem e i p) _)))))
    have : (X.fst X).ring ((e.axes s).val 0) ∈ P := le (iSup_mono (fun i => Ideal.pow_right_mono (diag_le_affine e i) _) m)
    simpa only [← Ideal.Quotient.eq_zero_iff_mem, axes_val, mon, map_prod, map_pow, same] using this
  refine funext fun p => eq_zero_of_minimal fun P => (P.2.1.1.mem_or_mem (x := (e.axes s).val 0 ^ k) (Ideal.algebraMap_residueField_eq_zero.1 <|
    Fintype.linearIndependent_iff.1 (ind P) (fun p => algebraMap X.A _ ((e.axes s).val 0 ^ k * g p)) (funext fun α => ?_) p)).resolve_left fun m => 
      notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (P.2.1.1.mem_of_pow_mem _ m) P.2 reg
  have := congrArg (algebraMap X.A P.1.ResidueField) (FirstVariableOperator.Kills.iSup (W.kills_of_mem α.2) _ h)
  simpa only [LinearMap.mulRight_apply, ← map_pow, Finset.mul_sum, map_sum, FirstVariableOperator.map_mul, map_mul, map_zero, Finset.sum_apply, ← mul_assoc (G := P.1.ResidueField)] using! this

variable (S n a δ) in
abbrev corners : Submodule Qbar S.Ring := S.sections (S.degree n a) ⊓ ⨅ k, ideal n (corner S (a - δ) k)

set_option backward.isDefEq.respectTransparency false in
theorem exists_basis [Nontrivial S.Ring] (pos : 0 < n) (d : δ ∈ Set.Ioc 0 1) (ap : 0 < a) : ∃ V ≤ corners S δ n a, Module.finrank Qbar V = (size S pos d).rank ∧
    ∀ z ∈ Submodule.map₂ (TensorProduct.mk ..) V ⊤, z ∈ S.thick n δ → z = 0 := by
  let s (k) := a * S.units n k - ((size S pos d).t k - 1)
  have le (k) : (size S pos d).t k - 1 ≤ a * S.units n k := (Nat.sub_le ..).trans (((size S pos d).le k).trans (Nat.le_mul_of_pos_left _ ap))
  obtain ⟨V, h⟩ := exists_independent (S.var Qbar) (size S pos d) (v := (size S pos d).t - 1) (fun _ => le_tsub_add (α := ℕ)) s <| mem_nonZeroDivisors_iff_right.2 fun f z =>
    Blocks.eq_zero_of_monomial (u := s) (E := S.exponents (Pi.single 0 1)) (by rw [Blocks.monomial_exponents]; simpa [Blocks.toric, Pi.single_apply] using! z)
  let v (p) : S.Ring := (V p).1
  let b (p) := S.reduce (S.axes Qbar s 0) * v p
  replace h (g : _ → S.Ring) (m : ∑ p, b p ⊗ₜ g p ∈ S.thick n δ) : g = 0 := by
    have : S.reduce (S.axes Qbar s 0) ⊗ₜ[Qbar] (1 : S.Ring) * ∑ p, (1 : S.Ring) ⊗ₜ[Qbar] g p * v p ⊗ₜ[Qbar] (1 : S.Ring) ∈ S.thick n δ := by simpa [Finset.mul_sum, b] using m
    exact h g this
  refine ⟨.span _ (.range b), Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ⟨Blocks.mul_mem_sections (h := fun k => ((size S pos d).t k - 1 : ℕ))
    ⟨_, S.axes_mem Qbar s 0, rfl⟩ (V p).2 fun k => by simp only [s, Blocks.degree]; exact_mod_cast Nat.sub_add_cancel (le k),
    (Submodule.mem_iInf _).2 fun k => Ideal.mul_mem_right _ _ (axes_mem_corner pos k (Nat.ceil_le.2 ?_))⟩),
    (finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c z p => ?_)).trans (by simp), fun z m k => ?_⟩
  · rw [Nat.cast_sub (le k), Nat.cast_pred ((size S pos d).t_pos k), Nat.cast_mul, size_t]
    linarith [Nat.ceil_lt_add_one (mul_nonneg d.1.le (S.units n k).cast_nonneg)]
  · simpa using congrFun (h (c · • 1) (by simp only [← smul_tmul, ← sum_tmul, z, zero_tmul, zero_mem])) p
  · obtain ⟨g, rfl⟩ := (Submodule.map₂_le (r := (∑ p, TensorProduct.mk Qbar _ S.Ring (b p) ∘ₗ LinearMap.proj (φ := fun _ => S.Ring) p).range)).2 (fun x m y _ =>
      let ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m; ⟨(c · • y), by simp [← e]⟩) m
    rw [h g (by simpa using k), map_zero]

theorem tendsto_rank {I : Type} {l : Filter I} {n : I → ℕ} (pos : ∀ i, 0 < n i) (top : Tendsto n l atTop) (d : δ ∈ Set.Ioc 0 1) :
    Tendsto (fun i => ((size S (pos i) d).rank / S.volume (n i) : ℝ)) l (𝓝 (S.jetRank δ)) := by
  simp only [Jets.Size.rank, Blocks.volume, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine tendsto_finsetProd _ fun k _ => ?_
  split_ifs with h; swap
  · simp [Blocks.units, h, Nat.sub_eq_zero_of_le (show ⌈δ⌉₊ ≤ 1 by simpa using d.2), tendsto_const_nhds]
  have := ((tendsto_finsetProd (.range (S.factor k).d) fun j _ => ((tendsto_nat_ceil_mul_div_atTop d.1.le).comp tendsto_natCast_atTop_atTop).add
    (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))).div_const ((S.factor k).d.factorial : ℝ)).comp top
  convert this using 2 with i; swap; · simp
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose ((size S (pos i) d).t k - 1) (S.factor k).d)
  rw [Nat.sub_add_cancel ((size S (pos i) d).t_pos k), Nat.ascFactorial_eq_prod_range] at e
  simp [Blocks.units, h] at e ⊢; simp [← add_div, e]; field_simp

theorem exists_projection {K : Type} (s : Finset K) (f : K → F) : ∃ p : F, p * p = p ∧ ∀ (ρ : F →+* F) r, r * ρ p = r ↔ ∀ k ∈ s, r * ρ (f k) = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simp⟩
  | cons k s _ ih => obtain ⟨p, -, h⟩ := ih; exact ⟨proj (f k) (p - 1), proj_idem, by simp [mul_proj, mul_sub, sub_eq_zero, h]⟩

theorem exists_values {V C : Submodule Qbar S.Ring} [Module.Finite Qbar C] (l : V ≤ C) : ∃ (m : ℕ) (φ : Fin m → _), m + Module.finrank Qbar V = Module.finrank Qbar C ∧
    ∀ v ∈ C.baseChange R, (∀ k, value (φ k) v = 0) → v ∈ V.baseChange R := by
  let b := Module.finBasis Qbar (C ⧸ V.comap C.subtype)
  choose φ e using fun k => (b.coord k ∘ₗ Submodule.mkQ _).exists_extend
  refine ⟨_, φ, (Submodule.comapSubtypeEquivOfLe l).finrank_eq ▸ Submodule.finrank_quotient_add_finrank _, fun v m z => mem_baseChange.2 fun l => ?_⟩
  refine (Submodule.Quotient.mk_eq_zero (V.comap C.subtype) (x := ⟨_, mem_baseChange.1 m l⟩)).1 (b.forall_coord_eq_zero_iff.1 fun k =>
    (LinearMap.congr_fun (e k) _).symm.trans (.trans (show φ k (slice l v) = _ from ?_) ((congrArg l (z k)).trans l.map_zero)))
  clear m z; induction v <;> simp [mul_comm, *]

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] {γ : Germs F R} {a N : ℕ} [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections]

omit [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections] in
theorem isModel_trivial {J : Type} [Countable J] {w : ℕ → ℝ} {m : ℕ → ℕ} {c} {q : F} (pos : 0 < c) (i : q * q = q) (t : Tendsto (fun i => m i / w i) γ.filter (𝓝 (c * ‖q‖))) :
    γ.IsModel w (fun i => (ofTuple (0 : Option J → R)).pi (Fin (m i))) c (mean q 0 1) := ⟨pos, fun s ε p => isNear_iff.2 (eventually_forall_of_seq fun v =>
  (((t.mul (Marked.tendsto_pair γ.filter s v 0)).sub ((γ.tendsto_pair s v (mean q 0 1)).const_mul c)).abs.eventually_le_const (u := ε)
    (by simpa [pair_emb_mean i, ← Pi.zero_def, ← Pi.one_def, pair_one, mul_assoc])).mono fun i h => by rwa [rdim_solve_pi_eq_card_mul, Fintype.card_fin, mul_div_right_comm])⟩

theorem exists_dual (d : δ ∈ Set.Ioc 0 1) (ha : S.room ≤ a) {b : S.ι → ℝ} (hb : ∀ k, S.room ≤ b k) {V : ℕ → Submodule Qbar S.Ring} (le : ∀ i, V i ≤ S.sections (S.degree (γ.n i) a))
    (ind : ∀ i, ∀ z ∈ Submodule.map₂ (TensorProduct.mk ..) (V i) ⊤, z ∈ S.thick (γ.n i) δ → z = 0) : ∃ c H, γ.Models (Blocks.Spot.dual δ) b c H ∧ ∀ ε > (0 : ℝ), ∃ s : Finset S.Spot,
      ∀ᶠ i in γ.filter, ∀ A ≤ (V i).baseChange R, A ≤ (((S.marked R (γ.un S i)).reindex (·.mark)).along odds).solve s (γ.stage H i) → rdim R A ≤ ε * S.volume (γ.n i) := by
  obtain ⟨N, ⟨H, model⟩, big⟩ := ((tendsto_natCast_atTop_atTop.eventually (γ.eventually_models (Blocks.Spot.dual δ) (pos_of_high hb))).and (γ.eventually_finrank_le b)).exists
  obtain ⟨B, dim, ia, ib⟩ := ((γ.eventually_finrank_le (S := S) fun _ => a).and ((γ.exists_Icc (S := S) fun _ => Nat.cast_le.2 ha).and (γ.exists_Icc hb))).exists
  refine ⟨_, H, model, fun ε pos => ?_⟩
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt (mul_pos model.1 pos) (B + 1)
  refine (((room_spec S).2.2.1 δ d).near B p).imp fun s near => ?_
  let Q := (fun p : S.Spot => ((p.mark, some p), fun _ : Unit => (1 : F))) '' s
  filter_upwards [eventually_square model big (Q := Q) (s.finite_toSet.image _) p, γ.tendsto.eventually near] with i key near A x y
  obtain ⟨D, _, small, near⟩ := near _ (ia i) _ (ib i)
  replace le : V i ≤ S.sections (γ.round (fun _ => a) i) := (le i).trans_eq (congrArg _ (γ.round_int a i).symm)
  have := Submodule.finiteDimensional_of_le le
  replace key := (abs_le.1 (key (V i) 1 (Omega.copy R od) (by simp))).2
  have one := realModuleDim_mono (A := A.map (.pi fun _ => .id)) (B := folded (γ.n i) (V i) 1 Q (Omega.copy R od <| γ.stage H i ·)) <| by
    rintro _ ⟨v, m, rfl⟩
    have := ((mem_solve _).1 (y m)).2
    exact mem_markedSolutionSubmodule.2 ⟨fun _ => ⟨x m, this none (by simp)⟩, Set.forall_mem_image.2 fun p m => by simpa [← Algebra.TensorProduct.one_def, copyAlong_od] using this p (by simpa)⟩
  have two : rdim R (square (R := R) (γ.round b i) (γ.n i) (Blocks.Spot.dual δ) (V i) 1 Q) ≤ rdim R (D.baseChange R) := by
    let T := ((S.thick (γ.n i) δ).restrictScalars Qbar).baseChange R
    refine (realDim_map_eq₂ (g := T.mkQ ∘ₗ .proj ()) fun z m e => funext fun _ => ?_).ge.trans ((realModuleDim_mono ?_).trans (realDim_map_le₂ (g := T.mkQ)))
    · simpa using (mem_baseChange (A := ⊥) (v := z ())).2 fun l => ind i _ (Submodule.map₂_le_map₂_right le_top (mem_baseChange.1 ((mem_markedSolutionSubmodule.1 m).1 ()) l))
        (mem_baseChange.1 ((Submodule.Quotient.mk_eq_zero T).1 e) l)
    rintro _ ⟨z, m, rfl⟩
    refine (Submodule.comap_map_mkQ T _).ge ((baseChange_sup ..).le (mem_baseChange.2 fun l => ?_))
    exact near _ (Submodule.map₂_le_map₂_left le (mem_baseChange.1 ((mem_markedSolutionSubmodule.1 m).1 ()) l)) fun p k => by
      simpa [← Algebra.TensorProduct.one_def] using mem_baseChange.1 ((mem_markedSolutionSubmodule.1 m).2 _ ⟨p, k, rfl⟩) l
  rw [realDim_map_eq₂ fun _ _ z => congrFun z ()] at one
  rw [rdim_baseChange_eq_finrank] at two
  replace two := (div_le_iff₀ (γ.volume_pos S i)).2 (two.trans (small.trans_eq (by rw [sq, ← mul_assoc])))
  have three : (Module.finrank Qbar (V i) : ℝ) ≤ B * S.volume (γ.n i) := mod_cast (Submodule.finrank_mono le).trans (dim i)
  exact le_of_mul_le_mul_left (by linear_combination key + (N : ℝ) * one + two + η * three + (S.volume (γ.n i) : ℝ) * lt.le) model.1

theorem exists_generic [Nontrivial S.Ring] (d : δ ∈ Set.Ioc 0 1) (ha : S.room ≤ a) {G} (model : γ.Models (Sum.elim Blocks.Spot.mark (corner S (a - δ))) (fun _ => a) N G) (e) :
    ∃ p : ℕ → F, (∀ j, p j * p j = p j ∧ p j * G none = 0 ∧ ∀ k, p j * G (some (.inr k)) = 0) ∧ Tendsto (N * ‖p ·‖) atTop (𝓝 (S.jetRank δ)) ∧ ∀ b : S.ι → ℝ, (∀ k, S.room ≤ b k) →
      ∀ ε > 0, ∀ᶠ j in atTop, γ.dim (tuple (Blocks.Spot.dual δ) fun k => copyAlong e (k.elim (1 - p j) (G <| some <| .inl ·))) b ≤ ε := by
  classical
  choose V le rank ind using fun i => exists_basis (S := S) (γ.pos i) d ((NeZero.pos _).trans_le ha)
  choose m φ sum ker using fun i => exists_values (R := R) (le i)
  let x (i) := ((S.lineSpace R (γ.un S i) (S.degree (γ.n i) a)).reindex (Sum.elim Blocks.Spot.mark (corner S (a - δ)))).along odds
  have mx : γ.IsModel (S.volume <| γ.n ·) x N G := ⟨model.1, fun s ε p => isNear_iff.2 ((isNear_iff.1 (model.2 s ε p)).mono fun i h v => by
    have := h v; rwa [← solve_copy _ od, show γ.round (fun _ => a) i = _ from γ.round_int a i] at this)⟩
  let w {R : Type} [One R] (v : Option S.Spot → R) (k : Option (S.Spot ⊕ S.ι)) : R := k.elim (v none) (Sum.elim (v <| some ·) 1)
  have is {v : Option S.Spot → F} {l : ℕ → Option S.Spot → R} (h : ∀ j, γ.HasGerm (l · j) (v j)) : ∀ j, γ.HasGerm (fun i => w (l i) j) (w v j) := fun | none | some (.inl _) => h _ | some (.inr _) => .one
  have top (i) : (x i).solve (.disjSum ∅ .univ) (w 0) = (corners S δ (γ.n i) a).baseChange R := by
    ext; simp [mem_solve, Option.forall, w, x, ← Algebra.TensorProduct.one_def, mem_baseChange, -Submodule.mem_map]; grind
  have sub (i s v) : (x i).solve (.disjSum s .univ) (w v) ≤ (corners S δ (γ.n i) a).baseChange R := top i ▸ fun r => by simp +contextual [mem_solve, Option.forall, w]
  have lim := (mx.tendsto_solve (.disjSum ∅ .univ) (is (v := 0) (l := fun _ => 0) fun _ => .zero)).sub (tendsto_rank (S := S) γ.pos γ.tendsto d)
  replace lim := lim.congr (f₂ := fun i => (m i / S.volume (γ.n i) : ℝ)) fun i => by rw [top, rdim_baseChange_eq_finrank, ← sum, rank]; push_cast; ring
  obtain ⟨q, idem, nq⟩ := exists_idempotent F (div_nonneg (ge_of_tendsto' lim fun _ => by positivity) mx.1.le)
    ((div_le_one mx.1).2 ((sub_le_self _ (S.jetRank_pos d.1).le).trans (mul_le_of_le_one_right mx.1.le pair_le_one)))
  rw [eq_div_iff mx.1.ne', mul_comm] at nq
  have my := isModel_trivial (J := S.Spot ⊕ S.ι) mx.1 idem (nq ▸ lim)
  obtain ⟨s, -, all⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset S.Spot)
  choose ψ car gen using fun j : ℕ => hall ((s j).disjSum .univ) G (mean q 0 1) (ε := 1 / (j + 1)) (by positivity)
  choose p pp mem using fun j => exists_projection .univ fun k : Option (Option S.ι) => k.elim (ψ j) (G <| ·.map .inr)
  have type (j s v) : pair s v (·.elim (1 - p j) (G <| some <| .inl ·)) = pair (s.disjSum .univ) (w v) (kernel G (ψ j)) :=
    .trans (congrArg (fun A : Submodule F F => rdim F A) (Submodule.ext fun r => by
      simp [mem_solve_kernels, w, mul_sub, sub_eq_zero, eq_comm (a := r), mem, Option.forall]; tauto)) pair_kernel.symm
  have bound (j) {v : Option S.Spot → F} {l : ℕ → Option S.Spot → R} {r : ℝ} (h : ∀ j, γ.HasGerm (l · j) (v j))
      (k : ∀ᶠ i in γ.filter, ∀ A ≤ (V i).baseChange R, A ≤ (x i).solve ((s j).disjSum .univ) (w (l i)) →
      rdim R A ≤ r * S.volume (γ.n i)) : pair (s j) v (·.elim (1 - p j) (G <| some <| .inl ·)) ≤ r / N + 1 / (j + 1) := (type ..).trans_le <| gen j _ _ fun β _ P o u => by
    rw [le_div_iff₀' mx.1, gain, mul_sub]
    refine le_of_tendsto ((mx.tendsto_sub' _ (is h) u.1 o).sub (my.tendsto_sub' _ (is h) u.1 o)) (k.mono fun i k => ?_)
    have lin : (x i).Linear ((ofTuple 0).pi _) (.pi (value <| φ i ·)) := fun c v => funext fun k => show value _ (v * odds c.unop ⊗ₜ 1) = value _ v * odds c.unop by
      induction v <;> simp [add_mul, *]
    rw [← sub_div, div_le_iff₀ (γ.volume_pos S i)]
    refine (lin.gain_le (u.map _) _ _).trans ?_
    rw [loss, Finset.sum_eq_zero fun j _ => excess_eq_zero_of_le₂ fun _ _ => by cases j <;> simp, mul_zero, add_zero]
    exact k _ (fun v m => ker i v (sub _ _ _ m.1) (congrFun m.2)) inf_le_left
  have norm (j s) : pair s 0 (fun k : Option S.Spot => k.elim (1 - p j) (G <| some <| .inl ·)) = ‖p j‖ := by simp [pair_zero, rank_one_sub (pp j)]
  have tiny (c : ℝ) {ε} (pos : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).eventually_lt_const ((mul_zero c).trans_lt pos)
  refine ⟨p, fun j => have := (mem j (.id F) _).1 (pp j); ⟨pp j, this (some none) (by simp), fun k => this (some k) (by simp)⟩,
    tendsto_order.2 ⟨fun r lt => (tiny (N * ((Fintype.card S.ι + 1) * 4)) (sub_pos.2 lt)).mono fun j small => ?_, fun r lt => ?_⟩, fun b hb ε pos => ?_⟩
  · have := Maps.solve_le (s := .disjSum ∅ .univ) (k := (pair (.disjSum ∅ .univ) · (kernel G (ψ j))))
      ⟨_, linear_evens G (mean q 0 1) (ψ j), ((car j).mono (Finset.disjSum_mono (by simp) le_rfl) le_rfl).loss_le .., fun _ => pair_kernel.ge⟩ (w 0)
    grw [← pair.eq_1, ← pair.eq_1, ← type, norm, pair_mean idem, pair_one, pair_le_one (f := 0)] at this
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, zero_add] at this
    linear_combination (N : ℝ) * this + small + nq
  · obtain ⟨r', lt, gap⟩ := exists_between lt
    filter_upwards [tiny N (sub_pos.2 gap)] with j small
    grw [← norm j (s j), bound j (v := 0) (l := 0) (r := r') (fun _ => .zero) (((tendsto_rank (S := S) γ.pos γ.tendsto d).eventually_le_const lt).mono fun i k A l _ => by
      have := Submodule.finiteDimensional_of_le (le i); grw [realModuleDim_mono l, rdim_baseChange_eq_finrank, rank, ← div_le_iff₀ (γ.volume_pos S i), k]), mul_add, mul_div_cancel₀ _ mx.1.ne']
    linarith
  · obtain ⟨c, H, mod, small⟩ := exists_dual d ha hb (fun i => (le i).trans inf_le_left) ind
    obtain ⟨η, ep, lt⟩ := exists_pos_mul_lt (half_pos pos) (c / N)
    obtain ⟨t, small⟩ := small η ep
    filter_upwards [all.eventually_ge_atTop t, tiny c (half_pos pos)] with j l tiny
    have cp := mod.1
    grw [γ.dim_anti (piece_subset (s j)), mod.dim_piece, pair_comm, pair, solve_copy, ← pair.eq_1, pair_comm, bound j (l := γ.stage H) (r := η) (fun _ => γ.is_lift _)
      (small.mono fun i k A x y => k A x fun v m => (mem_solve _).2 ⟨trivial, fun
        | none, _ => ((mem_solve _).1 (y m)).2 none (by simp)
        | some p, k => ((mem_solve _).1 (y m)).2 (some (.inl p)) (by simpa using l (by simpa using k))⟩)]
    linear_combination lt + tiny

end Germs
end GaussianVarieties
