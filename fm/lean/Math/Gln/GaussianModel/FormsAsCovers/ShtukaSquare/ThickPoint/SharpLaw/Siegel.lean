import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.DegreeHalving
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter Topology
open Grand.Variety hiding Term
open Submodule (span subset_span span_le)
open FormsAsCovers.Blur.True (Close)
open scoped Pointwise

variable {K F E J : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {Λ V γ μ ε δ ρ : ℝ} {A B O U : Set F}

theorem Rk_mul_le (T : Finset F) (B : Set F) : Rk (span Kᵐᵒᵖ ((T : Set F) * B)) ⊥ ≤ T.card * Rk (span Kᵐᵒᵖ B) ⊥ := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons t T _ ih =>
    rw [Finset.coe_cons, Set.insert_eq, Set.union_mul, Submodule.span_union, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm, Set.singleton_mul]
    exact (Rk.sup_le_add ..).trans (add_le_add (Rk_image_le (.id K) (.mulLeft t) (by simp [mul_assoc]) B (by simp)) ih)

theorem mul_mem_span {a t : F} (m : a ∈ A) (k : t ∈ span Kᵐᵒᵖ U) : a * t ∈ span Kᵐᵒᵖ (A * U) :=
  Submodule.span_mono (Set.image_subset_iff.2 fun _ => Set.mul_mem_mul m) (Submodule.apply_mem_span_image_of_mem_span (lmul K a) k)

theorem _root_.FormsAsCovers.Blur.Thick.NearlyBoundedDimension.image {a : J → F} {q e k k' N} (h : NearlyBoundedDimension K a q ε e U k k' δ ρ N) (φ : F →ₒ F) {ψ : K →+* K} (const : ∀ a, φ (emb K F a) = emb K F (ψ a)) :
    NearlyBoundedDimension K (φ ∘ a) q ε ⟨e.ι, e.κ, φ ∘ e.a, φ ∘ e.b, fun j => φ ∘ e.m j⟩ (φ '' U) k k' δ ρ (φ '' N) := by
  have mem {U x} (m : x ∈ span Kᵐᵒᵖ U) : φ x ∈ span Kᵐᵒᵖ (φ '' U) := map_mem_span ψ φ.toRingHom.toAddMonoidHom (by simp [const]) m
  have sub {N : Set F} (l : N ⊆ span Kᵐᵒᵖ U) : φ '' N ⊆ span Kᵐᵒᵖ (φ '' U) := Set.image_subset_iff.2 fun _ m => mem (l m)
  have balls (t t' l r) : φ '' ball t t' l r = ball (φ t) (φ t') l r := by
    induction l generalizing r with
    | nil => simp [ball, Set.singleton_one]
    | cons g l ih => cases r <;> simp only [ball, Set.image_union, Set.image_mul, Set.image_singleton, map_smul, ih]
  have range {ι : Type} (g : 𝔖) (x : ι → F) : φ '' .range (g • x) = .range (g • φ ∘ x) := by rw [← Set.range_comp]; exact congrArg _ (funext fun _ => map_smul φ ..)
  have one (c : F) (f : 𝔖) (e : f • c = c) : f • φ c = φ c := by rw [← map_smul, e]
  induction h with
  | empty => simpa using .empty
  | mono _ a b c d ih => exact ih.mono a b c d
  | close _ f l c ih =>
    obtain ⟨z, y, n, r⟩ := c
    refine ih.close (f.image _) (sub l) ⟨z, φ y, (φ.rank_map y).trans_le n, (Rk_image_le ψ φ.toRingHom.toAddMonoidHom (by simp [const]) _ fun x m => ?_).trans r⟩
    obtain ⟨b, m, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add]; exact Submodule.add_mem_sup (mem ‹_›) ⟨_, map_mul φ ..⟩
  | trade j t t' d l r C _ near len fin pair off s ih =>
    replace s := sub s
    simp only [Set.image_union, Set.image_mul, Set.image_singleton, balls, map_mul, map_list_prod, List.map_map, Function.comp_def (g := fun g : 𝔖 => g • t), map_smul] at ih s ⊢
    have e (g f : 𝔖) (e : f • g • (t, t', a j) = g • (t, t', a j)) : f • g • (φ t, φ t', φ (a j)) = g • (φ t, φ t', φ (a j)) := by
      simpa [-Prod.mk.injEq] using congrArg (Prod.map φ (Prod.map φ φ)) e
    exact ih.trade j _ _ _ _ _ _ (by rwa [Function.comp, ← map_mul, ← map_sub, φ.rank_map]) len (fin.image _) (pair.imp fun k => ((k.of (e _)).symm.of (e _)).symm)
      (fun g m => Set.forall_mem_image.2 fun c k => (((off g m c k).of (e g)).symm.of (one c)).symm) s
  | equation g d C _ fin off s ih =>
    replace s := sub s
    simp only [Set.image_union, Set.image_mul, Set.image_singleton, range] at ih s ⊢
    refine NearlyBoundedDimension.equation (e := ⟨e.ι, e.κ, φ ∘ e.a, φ ∘ e.b, _⟩) g _ _ ih (fin.image _) (Set.forall_mem_image.2 fun c k => (((off c k).of fun f e => ?_).symm.of (one c)).symm) s
    exact Prod.ext (funext fun i => by simpa using congrArg (φ <| ·.1 i) e) (funext fun i => by simpa using congrArg (φ <| ·.2 i) e)

theorem excess_le_smul (σ : F) (A : Set F) : excess K Λ A ∅ ≤ excess K Λ ({σ} * A) ∅ + (1 - ‖σ‖) := by
  obtain ⟨i, h, e⟩ := exists_exact σ 1
  obtain ⟨y, k⟩ := OpField.regular σ
  have a : excess K Λ A ((y * ·) '' ({σ} * A)) ≤ ‖i‖ := excess_le_norm fun x m => add_sub_cancel (y * (σ * x)) x ▸
    Submodule.add_mem_sup (subset_span ⟨_, Set.mul_mem_mul rfl m, rfl⟩) ((h _).2 ⟨one_dvd _, by simp [mul_sub, ← mul_assoc, k]⟩)
  have b := excess_lmul (K := K) (Λ := Λ) y ({σ} * A) ∅
  rw [Set.image_empty] at b; rw [mul_one, norm_one] at e
  linarith [excess_triangle (K := K) (Λ := Λ) A ((y * ·) '' ({σ} * A)) ∅]

variable (K) in
def Strong (e : Equation F) (γ μ : ℝ) : Prop := Set.range e.b ⊆ span Kᵐᵒᵖ (.range e.a) ∧
  ∃ Λ > 0, 1 - γ ≤ excess K Λ (.range e.a) ∅ ∧ Rk (span Kᵐᵒᵖ (.range e.b)) ⊥ ≤ .ofReal (Λ * μ)

variable [Serves K F]

theorem Strong.exists_ruzsa_covering {e : Equation F} (h : Strong K e γ μ) (a : J → F) (q ε) {g : 𝔖} (fin : U.Finite) (sub : O ⊆ U) (one : 1 ∈ O) (off : ∀ c ∈ U, g • (e.a, e.b) ⫫ c)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1 / 2) (μ0 : 0 < μ) (few : excess K V (O * .range (g • e.a)) ∅ < γ) :
    ∃ σ : F, 1 - 3 * γ ≤ ‖σ‖ ∧ {σ} * U ⊆ span Kᵐᵒᵖ (.range (g • e.a) * U) ∧ NearlyBoundedDimension K a q ε e (.range (g • e.a) * U) 0 1 (1 / 16 + 2 * γ) (2 * V * μ) ({σ} * O) := by
  obtain ⟨inside, Λ, Λ0, many, rank⟩ := h
  have range {ι : Type} (x : ι → F) : Set.range (g • x) = (g • ·) '' .range x := Set.range_comp (g • ·) x
  replace many : 1 - γ ≤ excess K Λ (.range (g • e.a)) ∅ := by rwa [← excess_copy g, Set.image_empty, ← range] at many
  replace rank : Rk (span Kᵐᵒᵖ (.range (g • e.b))) ⊥ ≤ .ofReal (Λ * μ) :=
    range e.b ▸ (Rk_image_le (MulSemiringAction.toRingHom 𝔖 K g) (DistribSMul.toAddMonoidHom F g) (by simp) _ (by simp)).trans rank
  have le : Λ ≤ V := le_of_not_gt fun l => by linarith [excess_mono (K := K) (T := ∅) l.le (Set.subset_mul_right (.range (g • e.a)) one) le_rfl]
  have V0 := Λ0.trans_le le
  have := fin.to_subtype
  obtain ⟨S, count, out, on⟩ := (pi_apart.2 fun c : U => (off c c.2).symm).exists_countable
  obtain ⟨S', dis, count', on'⟩ := out.exists_countable
  obtain ⟨onA, onB⟩ := lies_prod.1 on
  obtain ⟨y, r, r0, l, lt⟩ := exists_of_excess_lt few
  have y0 := norm_nonneg y
  have ceil := (div_le_iff₀ Λ0).1 (Nat.le_ceil (V / Λ))
  obtain ⟨T, card, mem, h⟩ := Dense.hasSpectator (Set.finite_range _) (fin.subset sub) count (Set.forall_mem_range.2 onA.apply) (fun x m => out.apply ⟨x, sub m⟩)
    (mul_pos Λ0 γ0) γ0 ⌈V / Λ⌉₊ Set.finite_empty (l.trans_lt (by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]; nlinarith))
  obtain ⟨σ, m, lies, big, w, nw, cover⟩ := h S' count'
  lift T to Finset F using Set.finite_of_encard_le_coe card
  have comm {ι : Type} {x : ι → F} (k : Lies S x) : {1} * Set.range x * T = T * .range x := by
    rw [Set.singleton_one, one_mul]; exact Dense.mul_comm_of_lies (Set.forall_mem_range.2 k.apply) fun t m => (mem t m).2
  have mul {x t} (m : x ∈ span Kᵐᵒᵖ (.range (g • e.a))) (k : t ∈ span Kᵐᵒᵖ U) (o : Lies Sᶜ t) (ap : x ⫫ t) : x * t ∈ span Kᵐᵒᵖ (.range (g • e.a) * U) :=
    mul_mem_of_mem_finsetSpan (S := .image (g • e.a) .univ) (by simpa only [sp, Finset.coe_image, Finset.coe_univ, Set.image_univ])
      (sep_union.2 ⟨Powers.sep_single.2 ap, Finset.forall_mem_image.2 fun i _ => by simpa using ⟨S, onA.apply i, o⟩⟩) (Finset.forall_mem_image.2 fun i _ => mul_mem_span (Set.mem_range_self i) k)
  have ρ0 : 0 ≤ 2 * V * μ := by positivity
  have first := (NearlyBoundedDimension.empty (K := K) (a := a) (q := q) (ε := ε) (e := e) (U := .range (g • e.a) * U)).close (N := {1} * Set.range (g • e.b) * (T : Set F)) (δ' := 0) (Set.toFinite _) (by
    rintro _ ⟨_, ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩, t, k, rfl⟩
    simpa only [one_mul] using! mul (range e.a ▸ copy_mem_span g (inside ⟨j, rfl⟩)) (Submodule.span_mono sub (mem t k).1) (mem t k).2 ⟨S, onB.apply j, (mem t k).2⟩) ⟨ρ0, 0, by simp, by
      grw [comm onB, Submodule.span_empty, ideal_zero, sup_idem, Rk_mul_le, rank, show T.card ≤ ⌈V / Λ⌉₊ by simpa using card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        Nat.ceil_le_two_mul (by linarith [(one_le_div Λ0).2 le])]
      exact le_of_eq (by congr 1; field_simp)⟩
  have all : {σ} * U ⊆ span Kᵐᵒᵖ (.range (g • e.a) * U) := by
    rintro _ ⟨_, rfl, t, k, rfl⟩
    exact mul m (subset_span k) (out.apply ⟨t, k⟩) (.symm ⟨S', on'.apply ⟨t, k⟩, by rwa [Set.inter_eq_left.2 dis] at lies⟩)
  refine ⟨σ, ?_, all, ((NearlyBoundedDimension.equation (X := ∅) g 1 T (by rwa [Set.union_empty]) T.finite_toSet (fun t k => ⟨S, on, (mem t k).2⟩) ?_).close (ρ' := 0) ((Set.finite_singleton σ).mul (fin.subset sub))
    ((Set.mul_subset_mul_left sub).trans all) ⟨le_rfl, w, nw, (Rk.eq_zero (span_le.2 ?_)).trans_le bot_le⟩).mono le_rfl le_rfl ?_ (by simp)⟩
  · linarith [excess_le (Λ := Λ) (r := 2 * γ) (by positivity) (big.trans_eq (by congr 1; ring))]
  · rintro _ ⟨_, ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩, t, k, rfl⟩
    simpa only [one_mul] using! mul (subset_span ⟨j, rfl⟩) (Submodule.span_mono sub (mem t k).1) (mem t k).2 ⟨S, onA.apply j, (mem t k).2⟩
  · rintro _ ⟨_, rfl, t, k, rfl⟩; rw [Set.union_empty, comm onA]; simpa only [Set.union_empty] using! cover t k
  linarith

theorem Rungs.exists_system_few_functions {𝓒 : Counter K F late} {𝓜 : Monos E 𝓒} {P : Set E} {d : ℕ} (R : Rungs 𝓜 P d) (p : 0 < ε) : ∃ (J : Type) (_ : Fintype J) (a : J → F), ∃ r₀ > (0 : ℕ),
    ∀ γ ∈ Set.Ioc (0 : ℝ) (1 / 32), ∃ V > 0, ∀ᶠ Z in 𝓒.small, ∀ e : Equation F, ∀ μ > 0, (∀ n, ((Z n : Finset F) : Set F) = Set.range e.a) → Strong K e γ μ → ∀ (i : ℕ) (r), r = 2 ^ i * r₀ →
      ∃ (g : 𝔖) (U : _), 1 ≤ U ∧ 𝓜.Below U ((8 * r : ℚ) • P) ∧ ∀ᶠ j in terms 𝓒, 1 ∈ j.P → (∀ c ∈ (U j.n * j.P : Set F), g • (e.a, e.b) ⫫ c) ∧ ∃ N, 1 - 4 * γ ≤ excess K ((4 * r) ^ d * j.κ) N ∅ ∧
        NearlyBoundedDimension K a 8 ε e (.range (g • e.a) * (U j.n * j.P)) (Fintype.card J * (8 * r)) 1 (1 / 4) (3 * V * μ * j.κ) N := by
  obtain ⟨J, _, a, r₀, z, ladder⟩ := R.exists_ladder p
  obtain ⟨W, o, w, mult⟩ := R.fills (t := 4 * r₀) (by positivity)
  refine ⟨J, ‹_›, a, r₀, z, fun γ ⟨γ0, γ1⟩ => ?_⟩
  obtain ⟨V, V0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos γ0)).eventually_gt_atTop (((4 * r₀ : ℚ) : ℝ) ^ d))).exists
  replace big := lt_of_mul_lt_mul_left (((mult V V0).trans_le (min_le_left ..)).trans_lt big) V0.le
  refine ⟨V, V0, ((𝓒.tendsto_small.1 tendsto_id).2 W V V0 _ (half_pos γ0)).mono fun Z small e μ μ0 eq strong i r hr => ?_⟩
  have le : r₀ ≤ r := hr ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have r0 := z.trans_le le
  obtain ⟨N, -, fills, mult'⟩ := R.fills (t := 4 * r) (by positivity)
  obtain ⟨D, U, unit, below, falls⟩ := ladder i r hr N W fills.below w
  obtain ⟨g, off⟩ := exists_apart_copy (e.a, e.b) fun x : (n : ℕ) × (W ⊔ U) n => x.2.1
  replace off n c m : g • (e.a, e.b) ⫫ c := (off.symm.apply ⟨n, c, m⟩).symm
  have coe (n) : ((g • Z n : Finset F) : Set F) = Set.range (g • e.a) := by rw [Finset.coe_smul_finset, eq, Set.smul_set_range]; rfl
  replace small := (small (fun _ => g) ⟨fun n s m t k => let ⟨i, e⟩ := (coe n).le k; e ▸ ((prod_apart.1 (off n s (Finset.mem_union_left _ m))).1.apply i).symm⟩).trans_lt
    (show _ < γ by linarith)
  have q : (0 : ℝ) < (4 * r) ^ d := by positivity
  have full : 𝓒.tail N ((4 * r) ^ d) = 1 := mul_left_cancel₀ q.ne' (by simpa using mult' _ q)
  refine ⟨g, W ⊔ U, le_sup_of_le_left o, (R.mono w.below (by positivity) (by gcongr; norm_num)).sup below, ?_⟩
  filter_upwards [falls _ (lt_min γ0 (mul_pos V0 μ0)), (tendsto_tail _ V0).eventually_lt_const small, (tendsto_tail (𝓒 := 𝓒) N q).eventually_const_le (u := 1 - γ) (by linarith),
    eventually_sep fun _ => .image (g • e.a) .univ ∪ .image (g • e.b) .univ] with j falls few many ⟨κ0, sep⟩ one
  replace sep c (m : c ∈ j.P) : g • (e.a, e.b) ⫫ c := .prod (pi_apart.2 fun i => sep _ (by simp) c m) (pi_apart.2 fun i => sep _ (by simp) c m)
  have out : ∀ c ∈ ((W ⊔ U) j.n * j.P : Set F), g • (e.a, e.b) ⫫ c := by
    rintro _ ⟨x, a, y, b, rfl⟩; exact ((off _ x a).symm.of₂ (sep y b).symm fun _ a b => by simp only [smul_mul', a, b]).symm
  obtain ⟨σ, rank, all, f⟩ := strong.exists_ruzsa_covering a 8 ε (V := V * j.κ) (O := ((W j.n : Finset F) : Set F) * (j.P : Set F)) (((W ⊔ U) j.n).finite_toSet.mul j.P.finite_toSet) (Set.mul_subset_mul_right Finset.subset_union_left)
    ⟨1, Finset.one_subset.1 (o _), 1, one, one_mul 1⟩ out γ0 (by linarith) μ0 (by
      have : Volume.Sep (g • Z j.n) j.P := fun s k c m => let ⟨i, e⟩ := (coe _).le k; e ▸ (prod_apart.1 (sep c m)).1.apply i
      rwa [← coe j.n, ← Finset.coe_mul, ← Finset.coe_mul, ← this.commute.right_comm])
  refine ⟨out, _, ?_, (falls (subset_trans (Set.mul_subset_mul_left (Set.mul_subset_mul_right Finset.subset_union_right)) all) f).mono (by simp) le_rfl
    (by linarith [min_le_left γ (V * μ)]) (by nlinarith [min_le_right γ (V * μ)])⟩
  have := excess_le_smul (K := K) (Λ := (4 * r) ^ d * j.κ) (σ * D j.n) (N j.n * j.P)
  rw [rank_mul_unit (unit.apply _)] at this; rw [tail, Finset.coe_mul] at many
  rw [j.pad_single, Term.pad]; linarith

end FormsAsCovers.Blur.Thick.Ladder
