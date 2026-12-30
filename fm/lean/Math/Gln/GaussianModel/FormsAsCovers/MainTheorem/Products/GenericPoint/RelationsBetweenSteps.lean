import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericSemistability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.ErrorDistribution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.StepEmbedding

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g : Lat.Point} {Q : ℕ} {A N : W.Sub} {r : ℝ}
  (x : F.Axis) (θ : ℚ≥0)

open Classical in
variable (W) in
def vertices : Finset (W.Scalar (x.i.by θ)) := univ.image (W.vertex x θ)

theorem vertices_spec : #(vertices W x θ) ≤ x.r + 1 ∧ (∀ j, W.vertex x θ j ∈ vertices W x θ) ∧ ∀ N, (vertices W x θ).inf (·.endo.pull N) = divide x θ N := by
  classical exact ⟨card_image_le.trans (by simp), by simp [vertices], fun N => by rw [vertices, inf_image]; rfl⟩

theorem principal_pulls {e} (s : Finset (W.Scalar e)) (A : W.Sub) : ↓(s.inf (·.endo.pull A)) = s.inf (·.endo.comap ↓A) := by
  simp only [Endo.comap_principal]; exact apply_inf_eq_inf_comp (fun N : W.Sub => ↓N) principal_inf Order.Ideal.principal_top

theorem torsion_le_fault (g) (A : W.Sub) : torsion (vertices W x θ) g A ≤ fault (W.vertex x θ) g A ⊤ := by
  simpa only [killed, torsion, principal_pulls, Order.Ideal.principal_top, top_inf_eq] using killed_le_fault (vertices_spec x θ).2.1 g A ⊤

theorem excess_divide_le (g) (N A : W.Sub) : exc g ↓(divide x θ N) ↓(divide x θ A) ≤ (x.r + 1) * exc (g + x.i.by θ) ↓N ↓A := by
  grw [← (vertices_spec x θ).2.2, ← (vertices_spec x θ).2.2, excess_inf_pull_le]; exact mul_le_mul_of_nonneg_right (mod_cast (vertices_spec x θ).1) (excess_nonneg₃ ..)

theorem le_divide (N : W.Sub) : N ≤ divide x θ N := Finset.le_inf fun _ _ => le_pull _ N

theorem excess_divide_le₂ (g) (N A : W.Sub) : exc g ↓(divide x θ N) ↓A ≤ (x.r + 1) * exc (g + x.i.by θ) ↓N ↓A + torsion (vertices W x θ) g A := by
  rw [torsion, (vertices_spec x θ).2.2]; exact (excess_triangle₃ ..).trans (add_le_add (excess_divide_le ..) le_rfl)

theorem formula_divide (h : W.plain.Formula (g + x.i.by θ) N) (p : g.Pos) (z : x.i.by θ .slow = 0 := by rfl) : W.plain.Formula g (divide x θ N) :=
  inf_induction (.top p) (fun _ a _ b => a.inf b) fun _ _ => .pull z trivial p h

theorem formula_relations {u : Presented W} {s t δ} (h : u.Has (g + Dir.two.by t + Dir.one.by s)) (p : g.Pos) (δ0 : 0 < δ) :
    W.plain.Formula (Function.update g .slow δ) (relations u s t) := by
  have pos : Point.Pos (Function.update g .slow δ) := fun i => by cases i <;> simp [δ0, p _]
  refine formula_divide _ _ (formula_divide _ _ (formula_ker ⟨(pos.add _).add _, fun j i => ?_⟩) (pos.add _)) pos
  obtain rfl | ne := eq_or_ne i .slow
  exacts [by simpa [u.slow], by simpa [ne] using h.2 j i]

theorem excess_sup_push_le_koszul_defect (g) (A : W.Sub) : exc (g + (x.r + 1) • x.i.by θ) ↓A ↓(univ.sup fun j => (W.vertex x θ j).endo.push A) ≤ fault (W.vertex x θ) g A ⊤ := by
  rw [show (x.r + 1) • x.i.by θ = #(univ : Finset (Fin (x.r + 1))) • x.i.by θ by simp]
  refine le_of_tendsto_of_tendsto' (scales ..) (tendsto_fault g A x θ) fun n => ?_
  rw [exactnessDefectAt_eq]; refine div_le_div_of_nonneg_right ?_ (W.pos n).le
  simp only [Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot]
  let a (T : Finset (Fin (x.r + 1))) := F.deg (g + #T • x.i.by θ) n
  let D := W.koszul x θ n a; let C := Submodule.pi .univ ((A n).1 <| a ·)
  have cycles : C.map D ≤ C ⊓ D.ker := Submodule.map_le_iff_le_comap.2 fun v m => ⟨fun U _ => by
    rw [Model.block_apply]; exact Submodule.sum_mem _ fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _, (ker_koszul x θ g n).ge ⟨v, rfl⟩⟩
  refine ((relLength_mono₂ ?_ ?_).trans (relLength_map_le₂ (LinearMap.proj (φ := ((W.M n).obj <| a ·)) univ) (C ⊓ D.ker) (C.map D))).trans_eq (by
    rw [relLength_of_le₂ cycles]; linarith [(relLength_map_left D C ⊥).trans (relLength_eq_sub_inf C D.ker)])
  · refine fun v m => ⟨Pi.single univ v, ⟨Submodule.le_comap_single_pi ((A n).1 <| a ·) m, funext fun U => ?_⟩, by simp⟩
    rw [Model.block_apply, Fintype.sum_eq_single univ (by simp +contextual)]
    simp [Koszul.coef, fun i => (ne_of_mem_of_not_mem' (mem_univ i) (U.notMem_erase i)).symm]
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  simp only [LinearMap.coe_proj, Function.eval, D, Model.block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun T _ => Submodule.sum_mem _ fun j k => ?_
  split; swap; · exact Set.mem_of_eq_of_mem (y := 0) (by simp) (Submodule.zero_mem _)
  subst T
  have := le_sup (f := fun j => (W.vertex x θ j).endo.push A) k n _ (((W.vertex x θ j).endo.u n).app_mem (b := a univ)
    (show a (univ.erase j) + F.deg _ n = _ by rw [← F.deg_add, add_assoc, ← succ_nsmul, card_erase_add_one k]) (m _ trivial))
  rw [Koszul.sign, prod_ite, prod_const_one, mul_one, prod_const, neg_one_pow_eq_ite]; split
  exacts [by simpa using! this, Set.mem_of_eq_of_mem (by simp; rfl) (Submodule.neg_mem _ this)]

theorem excess_divide_le_pow_mul {s : ℕ} (le : x.r ≤ s) (r0 : 0 ≤ r) (faults : ∀ a, a + x.r < Q → fault (W.vertex x θ) (g + a • x.i.by θ) A ⊤ ≤ r) (first : exc (g + s • x.i.by θ) ↓A ↓N ≤ r) {a} (l : a ≤ Q) (big : 2 * s ≤ Q) :
    exc (g + a • x.i.by θ) ↓A ↓(divide x (s * θ) N) ≤ (x.r + 2) ^ (Q + 1) * r := by
  have one : (1 : ℝ) ≤ x.r + 2 := by norm_cast; omega
  have key k (l : k + s ≤ Q) : exc (g + (k + s) • x.i.by θ) ↓A ↓N ≤ (x.r + 2) ^ k * r := by
    induction k with
    | zero => simpa only [zero_add, pow_zero, one_mul]
    | succ k ih =>
      have top := (excess_sup_push_le_koszul_defect x θ _ A).trans (faults (k + s - x.r) (by omega))
      rw [add_assoc, ← add_smul, show k + s - x.r + (x.r + 1) = k + s + 1 by omega, succ_nsmul, ← add_assoc] at top
      rw [show g + (k + 1 + s) • x.i.by θ = g + (k + s) • x.i.by θ + x.i.by θ by module]
      refine (excess_triangle₃ ..).trans ((add_le_add top (?_ : _ ≤ _)).trans (?_ : _ + (x.r + 1) * ((x.r + 2) ^ k * r) ≤ _))
      · simp only [principal_finsetSup, ← Endo.map_principal]
        exact (excess_finsetSup_le_sum₂ ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => (excess_mono₂ le_rfl ((Endo.map_principal ..).trans_le (down_mono ((W.vertex x θ j).push_le N))) _).trans
          (((W.vertex x θ j).excess_scalar_map_le _ ↓A ↓N).trans (ih (by omega)))).trans (by simp))
      · linear_combination le_mul_of_one_le_left r0 (one_le_pow₀ (n := k) one)
  obtain m | m := le_total s a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' m
    exact (excess_mono₂ le_rfl (down_mono (le_divide _ _ N)) _).trans ((key k l).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) r0))
  grw [excess_mono₂ (down_mono (le_divide x (s * θ) A)) le_rfl, excess_divide_le, show g + a • x.i.by θ + x.i.by (s * θ) = g + (a + s) • x.i.by θ by
    rw [← nsmul_eq_mul, Dir.by, Dir.by, Pi.single_smul]; module, key a (by omega), pow_succ', mul_assoc]
  gcongr; norm_num

theorem gap_relations {B P : W.Sub} {s : ℕ} (big : F.r₁ + F.r₂ < s ∧ 2 * s ≤ Q) (r0 : 0 ≤ r) (low : exc (g + grid Q s s 0) ↓A ↓P ≤ r) (high : ∀ t, Sits (g + grid Q s s 0 + t) ↓P ↓B)
    (h : ∀ a ≤ Q, ∀ b ≤ Q, letI o := g + grid Q a b 0; (a + F.r₁ < Q → fault (W.vertex F.first (1 / Q)) o A ⊤ ≤ r) ∧ (b + F.r₂ < Q → fault (W.vertex F.second (1 / (2 * Q))) o A ⊤ ≤ r) ∧
      torsion (vertices W F.first (s / Q)) o B ≤ r ∧ torsion (vertices W F.second (s / (2 * Q))) o B ≤ r ∧ exc o ↓B ↓A ≤ r) {a b} (la : a ≤ Q) (lb : b + s ≤ Q) :
    gap (g + grid Q a b 0) ↓(divide F.second (s / (2 * Q)) (divide F.first (s / Q) P)) ↓A ≤ (F.r₂ + 3 + (F.r₂ + 2) ^ (Q + 1) * (F.r₁ + 2) ^ (Q + 1)) * r := by
  have left (a b : ℕ) : g + grid Q 0 b 0 + a • F.first.i.by (1 / Q) = g + grid Q a b 0 := by ext1 i; cases i <;> simp [grid, div_eq_mul_inv]
  have right (a b : ℕ) : g + grid Q a 0 0 + b • F.second.i.by (1 / (2 * Q)) = g + grid Q a b 0 := by ext1 i; cases i <;> simp [grid, div_eq_mul_inv]
  have le : r ≤ (F.r₁ + 2) ^ (Q + 1) * r := le_mul_of_one_le_left r0 (one_le_pow₀ (by norm_cast; omega))
  have one := (excess_divide_le_pow_mul F.first (1 / Q) (g := g + grid Q 0 s 0) (s := s) (show F.r₁ ≤ s by omega) r0 (fun a l => (left ..).symm ▸ (h a (by omega) _ (by omega)).1 l) ((left ..).symm ▸ low) la big.2)
  have two := (excess_divide_le_pow_mul F.second (1 / (2 * Q)) (g := g + grid Q a 0 0) (s := s) (show F.r₂ ≤ s by omega) (r0.trans le) (fun b l => (right ..).symm ▸ ((h a la b (by omega)).2.1 l).trans le)
    (by rw [right, ← left]; exact one) (le_of_add_le_left lb) big.2)
  rw [right, mul_one_div, mul_one_div] at two
  obtain ⟨-, -, -, x, y⟩ := h a la b (by omega)
  grw [gap, two, excess_triangle₃ _ _ ↓B, y, excess_divide_le₂, x, excess_divide_le₂,
    show g + grid Q a b 0 + F.second.i.by (s / (2 * Q)) = g + grid Q a (b + s) 0 by ext1 i; cases i <;> simp [grid]; ring, (h a la _ lb).2.2.1,
    show g + grid Q a (b + s) 0 + F.first.i.by (s / Q) = g + grid Q s s 0 + grid Q a b 0 by ext1 i; cases i <;> simp [grid] <;> ring, (high _).eq]
  linarith

theorem _root_.FormsAsCovers.Summit.Products.Steps.Matches.torsion_beyond {e I J I' k} {u : W.Endo e} (h : Matches g u N I J r) {t} (s : Finset (W.Scalar (Dir.one.by t))) (card : #s ≤ k)
    (l : exc (g + e + Dir.one.by t) (u.map ↓N) I' ≤ r) : torsion s g N ≤ killed s (g + e) I J I' + (k + 2) * r := by
  have lin : IsLinear g (s.inf (·.endo.pull N)) := inf_induction (.top h.linear.pos) (fun _ a _ b => a.inf b) fun z _ => (h.linear.add _).pull h.linear.pos _ rfl
  have a := (excess_inf_comap_le (s := s) (K := u.map ↓(s.inf (·.endo.pull N))) (I := u.map ↓N) (fun z m => by
    rw [← Scalar.map_comm z u, principal_pulls]; exact u.gc.monotone_l (z.endo.gc.l_le (Finset.inf_le m))) (g + e) I').trans
      (mul_le_mul (Nat.cast_le.2 card) l (excess_nonneg₃ ..) k.cast_nonneg)
  have b := (excess_mono₂ (le_sup_of_le_left (u.gc.monotone_l (down_mono (le_top (a := s.inf (·.endo.pull N)))))) le_rfl _).trans ((excess_le_gap₂ ..).trans h.onto)
  grw [torsion, excess_triangle₃ _ _ (u.comap I), (excess_swap_le_gap ..).trans h.ker, ← h.excess_map_eq_excess_comap₄ lin, excess_triangle₃ _ _ (J ⊓ s.inf (·.endo.comap I')), excess_inf_right_le₂, a, b, killed]
  linarith

variable (F) in
theorem exists_beyond [NeZero d] (c : Lat.Bounds d) {s : ℕ} (s0 : 0 < s) : ∃ C ≥ (0 : ℝ), ∀ᶠ Q : ℕ in atTop, ∀ {W : Lat.Stage F} {𝒟 : Lat.Family W} {p : Presented W} {L : Leg ι} {g z m e τ a b} {R : ℕ}
    {S : Stairs 𝒟 (g + p.e none) L.f R}, 𝒟.IsGood F.first c → Level z S (grid Q a b 0) τ → Covering S (grid Q (a + s) b 0) τ → S.IsRegular z Q m e τ → a ≤ Q → b ≤ Q →
    0 ≤ τ → R * ((R + 20) * τ) ≤ e → ∑ n ∈ range R, torsion (vertices W F.first (s / Q)) (g + L.up (n + 1) + grid Q a b 0) (p.ker ⊔ z.endo.push ⊤) ≤ C * e := by
  let μ : ℝ := (3 * (d + 1))⁻¹
  have μ0 : 0 < μ := by positivity
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (tsub_pos_of_lt (c.last μ).2.1) (F.r₁ + 1)
  refine ⟨3 * 2 ^ (F.r₁ + 1) * ((F.r₁ + 2) * (|c.C (c.last μ)| * (2 / μ))) + (F.r₁ + 3), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (s / δ)] with Q Q0 big W 𝒟 p L g z m e τ a b R S good level cover regular la lb τ0 tiny
  have fine := level.fine; have flat : grid Q 0 b 0 .slow = 0 := by simp [grid]
  obtain ⟨mono, isDef⟩ := chain_spec z S fine flat
  obtain ⟨u, sum, lasts⟩ := regular.lasts b lb
  obtain ⟨reg⟩ := good.reg (one_pos.trans (c.last μ).2.1) (c.last μ).2.2
  have last : S.chain z (grid Q 0 b 0) (R + 1) = ⊤ := ite_eq_right (by simp)
  have fit : a / Q + (F.r₁ + 1) * (s / Q) ≤ (c.last μ).1 := by
    grw [tick_le la, (div_le_comm₀ δ0 (by positivity)).1 big]; exact (lt_tsub_iff_left.1 small).le
  have irr i (m : i ∈ range (F.r₁ + 2)) := (reg.chain (t := a / Q + i * (s / Q)) (R + 1) (fit.trans' (by gcongr; exact mod_cast mem_range_succ_iff.1 m)) mono isDef).trans
    (mul_le_mul (le_abs_self _) (add_le_of_le_of_nonpos ((good.small_chain_kernels μ0 _ mono isDef last fun n l => lasts n (by omega)).trans (mul_le_mul_of_nonneg_left sum (by positivity)))
      ((𝒟.kernel_le _ _ _ ∅).trans (excess_eq_zero_of_le (le_top.trans last.ge) _).le)) (add_nonneg (sum_nonneg fun _ _ => 𝒟.kernel_nonneg ..) (𝒟.kernel_nonneg ..)) (abs_nonneg _))
  have step n (m : n ∈ range R) : torsion (vertices W F.first (s / Q)) (g + L.up (n + 1) + grid Q a b 0) (p.ker ⊔ z.endo.push ⊤) ≤ 3 * 2 ^ (F.r₁ + 1) * ∑ i ∈ range (F.r₁ + 2),
      reg.irr (g + p.e none + (L.up R + grid Q 0 b 0)) (a / Q + i * (s / Q)) (S.chain z (grid Q 0 b 0) n) (S.chain z (grid Q 0 b 0) (n + 1)) + (F.r₁ + 3) * ((R + 20) * τ) := by
    have l := mem_range.1 m
    have eq a : grid Q a b 0 = grid Q 0 b 0 + tick .one Q a := by simp [grid, add_comm]
    have h := (eq a ▸ level).spans l
    have next : g + (L.up n + grid Q (a + s) b 0) + Dir.fast.by L.f = g + (L.up (n + 1) + grid Q (a + s) b 0) := by rw [add_assoc, up_succ]
    have far := ((raised z (R - (n + 1))).excess_scalar_map_le ..).trans ((cover n (by omega)).step (next ▸ cover (n + 1) (by omega)) z rfl (map_spans fine z (up_succ L n _) _)
      (map_spans fine z (up_succ L n _) _)).excess_map_principal_le
    replace far := (excess_mono₂ le_rfl (le_sup_left.trans (step_lower z S fine l _).le) _).trans far
    rw [next, ← add_assoc g, add_assoc _ (p.e none), mover_row L l, ← Endo.map_comp, eq, ← add_assoc (L.up R), ← add_assoc,
      ← excess_congr_of_gap_eq_zero gap_self (gap_step z S fine flat l.le _), ← show S.chain z _ n = S.step z _ n from ite_eq_left l.le, tick, Nat.cast_add, add_div] at far
    have dead := reg.killed_le fine (isDef n) (isDef _) (mono n.le_succ) (div_pos (Nat.cast_pos.2 s0) (Nat.cast_pos.2 Q0)) fit (vertices_spec (W := W) F.first _).2.1
    rw [eq, ← add_assoc]; refine (h.torsion_beyond _ (vertices_spec F.first _).1 (by
      rw [add_right_comm _ (tick .one Q a), mover_row L l, add_assoc _ (tick .one Q a), ← Pi.single_add]; exact far.trans (by gcongr; norm_cast; omega))).trans ?_
    rw [add_right_comm _ (tick .one Q a), mover_row L l]; exact add_le_add dead (by push_cast; linarith only [])
  grw [sum_le_sum step, sum_add_distrib, ← mul_sum, sum_comm, sum_le_card_nsmul _ _ _ fun i m =>
    (sum_le_sum_of_subset_of_nonneg (range_mono R.le_succ) fun _ _ _ => reg.nonneg ..).trans (irr i m)]
  simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; linear_combination (F.r₁ + 3 : ℝ) * tiny

end FormsAsCovers.Summit.Products.Generic
