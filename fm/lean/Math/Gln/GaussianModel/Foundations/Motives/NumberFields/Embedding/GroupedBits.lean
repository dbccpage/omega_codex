import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.ChargedBits

noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy MeasureTheory
open _root_.GaussianFoundations.Flag (joint_eq_prod pair_eq_mul integral_law_add)
variable {L : Lin} [World L] {C : ℝ} {ι κ : Type} [Finite ι] [Fintype κ] (e : Site ≃ Site × κ)

theorem fourth_add {y z : Flag (L.Sub Unit)} (h : HasKurtosisBound C y) (h' : HasKurtosisBound C z) (m : y.mean = 0) (m' : z.mean = 0)
    (i : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) :
    ∫ x, x ^ 4 ∂(y + z).law = ∫ x, x ^ 4 ∂y.law + ∫ x, x ^ 4 ∂z.law + 6 * ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
  have p {y : Flag (L.Sub Unit)} (h : HasKurtosisBound C y) {k} (l : k ≤ 4) : Integrable (fun x => x ^ k) y.law := (integrable_norm_iff (by fun_prop)).1 <| by
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) (by fun_prop) l (by simpa using h.1.norm)
  rw [integral_law_add y z _, joint_eq_prod i]
  simp only [add_pow _ _ 4]
  rw [integral_finsetSum _ fun k m => ((p h (Finset.mem_range_succ_iff.1 m)).mul_prod (p h' (Nat.sub_le 4 k))).mul_const (Nat.choose 4 k : ℝ)]
  simp only [integral_mul_const, fun k => integral_prod_mul (μ := y.law) (ν := z.law) (fun x => x ^ k) fun x => x ^ (4 - k)]
  rw [Flag.mean] at m m'
  simp [Finset.sum_range_succ, m, m', ← norm_sq_eq, Nat.choose]; ring

theorem fourth_le (B : BitPermutationGraphs L) (k : ∀ ξ, HasKurtosisBound C (B.q ξ)) (ξ) :
    ∫ x, x ^ 4 ∂(B.q ξ).law ≤ 3 * (‖B.q ξ‖ ^ 2) ^ 2 + C * ξ.sum fun _ x => x ^ 4 := by
  induction ξ using Finsupp.induction with
  | zero => simpa [← Flag.pair_self, B.pair_q] using (k 0).2
  | single_add b c ξ m z h =>
    have i s t := (On.indep (B.const_q (single b c) s).1 (B.const_q ξ t).1 (by simpa [support_single _ z] using m)).rk_inf
    have n : ‖B.q (single b c)‖ ^ 2 = c * c := by simp [← Flag.pair_self, B.pair_q]
    have := (k (single b c)).2
    rw [B.q_add, fourth_add (k _) (k _) (B.mean_q _) (B.mean_q _) i, Flag.norm_add_sq, pair_eq_mul i, B.mean_q,
      sum_add_index_of_disjoint (by simpa [support_single _ z] using m), sum_single_index (by simp)]
    rw [n] at this ⊢; linear_combination h + this + 3 * sq_nonneg (c * c)

def Regroup (L : Lin) (_ : Site ≃ Site × κ) : Lin := L

def inner : Perm Site →* Perm Site := .mk' (fun g => e.symm.permCongr (g.prodCongr (.refl κ))) fun _ _ => by ext; simp [Prod.map]

omit [Fintype κ] in
@[simp] theorem inner_apply (g u) : inner e g u = e.symm (g (e u).1, (e u).2) := rfl
omit [Fintype κ] in
@[simp] theorem inner_symm_apply (g u) : (inner e g).symm u = e.symm (g.symm (e u).1, (e u).2) := rfl

omit [Fintype κ] in
theorem inner_fix {g : Perm Site} {u} (h : g (e u).1 = (e u).1) : inner e g u = u := by simp [h]

instance : Sited (Regroup L e) where
  toRanked := (inferInstance : Ranked L)
  perm g := perm (L := L) (inner e g)
  perm_one X := by rw [_root_.map_one]; exact perm_one (L := L) X
  perm_mul g h X := by rw [map_mul]; exact perm_mul (L := L) _ _ X
  exists_fixed X := let ⟨_, c, o⟩ := exists_on (L := L) X
    ⟨_, c.image fun u => (e u).1, fun _ h => On.fixed (L := L) o fun u m => inner_fix e (h _ ⟨u, m, rfl⟩)⟩

omit [Fintype κ] in
theorem on_regroup {S : Set Site} (X : L.Sub ι) : On (L := Regroup L e) S X ↔ On {u | (e u).1 ∈ S} X := by
  refine ⟨fun ⟨T, l, c, h⟩ => ?_, fun ⟨T, l, c, h⟩ => ⟨_, Set.image_subset_iff.2 l, c.image fun u => (e u).1,
    fun _ k => h _ fun u m => inner_fix e (k _ ⟨u, m, rfl⟩)⟩⟩
  obtain ⟨A, a, o⟩ := exists_on X
  replace a := a.image fun u => (e u).1
  obtain ⟨g, fix, d⟩ := exists_copy c (a.mono Set.sdiff_subset) a Set.disjoint_sdiff_right
  have o' := On.image o (inner e g)
  rw [show perm (inner e g) X = X from h g fix] at o'
  refine On.mono (On.inter o o') ?_
  rintro _ ⟨m, u, k, rfl⟩
  by_cases t : (e u).1 ∈ T
  · rw [inner_fix e (fix _ t)]; exact l t
  · exact (Set.disjoint_left.1 d ⟨_, m, rfl⟩ ⟨_, ⟨⟨u, k, rfl⟩, t⟩, by simp⟩).elim

instance : World (Regroup L e) where
  toSited := inferInstance
  rk_tens x y := Tensor.rk_tens (L := L) ((on_regroup e _).1 x) ((on_regroup e _).1 y)
  complete := Complete.complete (L := L)
  toDegrees := (inferInstance : Degrees L)
  bdl_perm g := Invariant.bdl_perm (L := L) (inner e g)
  ht_perm g := ht_perm (L := L) (inner e g)
  vol_perm g := vol_perm (L := L) (inner e g)
  exists_packing := World.exists_packing (L := L)
  deg_tens D E _ _ _ x y := World.deg_tens (L := L) D E ((on_regroup e _).1 x) ((on_regroup e _).1 y)
  slopes_tens D E _ _ _ _ _ a b c d :=
    World.slopes_tens (L := L) D E ((on_regroup e _).1 a) ((on_regroup e _).1 b) ((on_regroup e _).1 c) ((on_regroup e _).1 d)

theorem hasSwaps_regroup (h : (Neutral : Class L).HasSwaps) : (Neutral : Class (Regroup L e)).HasSwaps := fun g R c fix _ _ X ε p =>
  let ⟨θ, G, Y, n, o, k⟩ := h (inner e g) {u | (e u).1 ∈ R} (((c.prod Set.countable_univ).preimage e.injective).mono fun _ => by simp)
    (fun _ m => inner_fix e (fix _ m)) X ε p
  ⟨θ, G, Y, n, (on_regroup e _).2 o, k⟩

def parallel : Perm (Site → Bool) →* Perm (Site → Bool) := MonoidHom.toHomPerm
  ⟨⟨fun γ x u => γ (fun s => x (e.symm (s, (e u).2))) (e u).1, by funext x u; exact congrArg x (e.symm_apply_apply u)⟩,
    fun γ δ => by funext x u; show _ = γ (fun s => δ _ _) _; simp⟩

omit [Fintype κ] in
@[simp] theorem parallel_apply (γ x u) : parallel e γ x u = γ (fun s => x (e.symm (s, (e u).2))) (e u).1 := rfl

def copies (I : Finset Site) : Finset Site := (I ×ˢ .univ).map e.symm.toEmbedding

@[simp] theorem mem_copies {I u} : u ∈ copies e I ↔ (e u).1 ∈ I := by simp [copies]

theorem on_copies {I : Finset Site} {X : L.Sub ι} (h : On (copies e I) X) : On (L := Regroup L e) I X :=
  (on_regroup e X).2 (On.mono h fun _ => (mem_copies e).1)

theorem isGate_copies_parallel {I : Finset Site} {γ} (h : IsGate ↑I γ) : IsGate ↑(copies e I) (parallel e γ) :=
  ⟨fun x u m => by simp [h.writes _ (e u).1 (by simpa using m)], fun x y k u m => h.reads _ _ (fun s i => k _ (by simpa)) _ (by simpa using m)⟩

variable [Nonempty κ]

def spread (ξ : Site →₀ ℝ) : Site →₀ ℝ := ⟨copies e ξ.support, fun u => ξ (e u).1 / √(Fintype.card κ), by simp⟩

@[simp] theorem spread_apply (ξ u) : spread e ξ u = ξ (e u).1 / √(Fintype.card κ) := rfl

theorem spread_move (ξ : Site →₀ ℝ) (g : Perm Site) : spread e (ξ.equivMapDomain g) = (spread e ξ).equivMapDomain (inner e g) := by ext; simp

theorem sum_spread (ξ : Site →₀ ℝ) (f : Site → ℝ → ℝ) :
    ((spread e ξ).sum fun u => f (e u).1) = ξ.sum fun s x => Fintype.card κ * f s (x / √(Fintype.card κ)) := by
  simp [Finsupp.sum, spread, copies, Finset.sum_product]

def regroup (B : BitPermutationGraphs L) : BitPermutationGraphs (Regroup L e) where
  gate γ := B.gate (parallel e γ)
  gate_one := by rw [_root_.map_one]; exact B.gate_one
  gate_mul h h' := by rw [map_mul]; exact B.gate_mul (isGate_copies_parallel e h) (isGate_copies_parallel e h')
  graph γ := B.graph (parallel e γ)
  mem_graph _ := B.mem_graph _
  const_graph h := (B.const_graph (isGate_copies_parallel e h)).imp_left (on_copies e)
  gatePreservesOfSupportedCompl h o := B.gatePreservesOfSupportedCompl (isGate_copies_parallel e h) (On.mono ((on_regroup e _).1 o) fun _ => by simp)
  perm_graph {I γ δ} g h k := B.perm_graph (inner e g) (isGate_copies_parallel e h) fun x => funext fun u => by
    simpa [Function.comp_def] using congrFun (k fun s => x (e.symm (s, (e u).2))) (e u).1
  q ξ := B.q (spread e ξ)
  const_q ξ t := (B.const_q (spread e ξ) t).imp_left (on_copies e)
  perm_q g ξ t := by rw [spread_move]; exact B.perm_q ..
  q_add ξ η := (congrArg B.q (by ext; simp [add_div])).trans (B.q_add (spread e ξ) (spread e η))
  mean_q _ := B.mean_q _
  pair_q ξ η := (B.pair_q _ _).trans ((sum_spread e ξ fun s x => x * (η s / √(Fintype.card κ))).trans
    (sum_congr fun _ _ => by simp [div_mul_div_comm, mul_div_cancel₀]))
  gate_q t h k := B.gate_q t (isGate_copies_parallel e h) fun a i b j => congrArg (· / _) (k _ ((mem_copies e).1 i) _ ((mem_copies e).1 j))
  move_q {I g γ} ξ t h k := by
    rw [spread_move]
    exact B.move_q (I := copies e I) _ t (fun u m => inner_fix e (h _ (by simpa using m))) fun x => funext fun u => by
      simpa using congrFun (k fun s => x (e.symm (s, (e u).2))) (e u).1

theorem hasKurtosisBound_spread (B : BitPermutationGraphs L) (k : ∀ ξ, HasKurtosisBound C (B.q ξ)) (l : C ≤ Fintype.card κ) (ξ) : HasKurtosisBound 4 (B.q (spread e ξ)) := by
  refine ⟨(k _).1, (fourth_le B k _).trans ?_⟩
  have p : (0 : ℝ) < Fintype.card κ := by positivity
  suffices C * ((spread e ξ).sum fun _ x => x ^ 4) ≤ (‖B.q (spread e ξ)‖ ^ 2) ^ 2 by linarith
  rw [← Flag.pair_self, show (B.q (spread e ξ)).pair (B.q (spread e ξ)) = _ from (regroup e B).pair_q ξ ξ, sum_spread e ξ fun _ x => x ^ 4, mul_sum]
  refine (Finset.sum_le_sum fun s _ => ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => mul_self_nonneg _)
  dsimp only
  grw [l, div_pow, pow_mul (√_) 2 2, Real.sq_sqrt p.le]; apply le_of_eq; field

theorem exists_uniform [FirstChargedBitModelsExist] (K : Type) [Field K] [NumberField K] :
    ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (B : BitPermutationGraphs L), (Neutral : Class L).HasSwaps ∧ ∀ ξ, HasKurtosisBound 4 (B.q ξ) := by
  obtain ⟨L, _, 𝓜, swaps, B, C, k⟩ := exists_chargedBits_fourthMomentBound K
  obtain ⟨n, l⟩ := exists_nat_ge C
  obtain ⟨e⟩ : Nonempty (Site ≃ Site × Fin (n + 1)) := Cardinal.eq.1 <| by
    rw [← Cardinal.mul_def, Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) (Cardinal.mk_ne_zero _)]
  exact ⟨Regroup L e, inferInstance, ⟨𝓜.toPrimeDivisors, (e 𝓜.site).1, 𝓜.act, 𝓜.graph, 𝓜.mem_graph,
    fun a => (on_regroup e _).2 (On.mono (𝓜.on_graph a) (by simp)), 𝓜.bdl_graph, 𝓜.act_congr, 𝓜.deg_graph⟩,
    regroup e B, hasSwaps_regroup e swaps, hasKurtosisBound_spread e B k (l.trans (by simp))⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
