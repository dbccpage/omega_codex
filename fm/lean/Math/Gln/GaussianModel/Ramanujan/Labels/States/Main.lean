import Gln.GaussianModel.Ramanujan.Labels.States.Levels
import Gln.GaussianModel.Ramanujan.Labels.States.Defs

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass Lin.Sub MeasureTheory Finset

variable {L : Lin} [Tensor L] [Complete L] [IsRich L] {Γ Ω J ι κ : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Fintype J] [Finite ι] [Fintype κ]

structure IsLayer (π : L.Map ι ι) (ρ' ρ : L.Sub ι) : Prop where
  idem (v) : π (π v) = π v
  mem (v) : π v ∈ ρ
  zero : ∀ v ∈ ρ', π v = 0
  sub : ∀ v ∈ ρ, v - π v ∈ ρ'

theorem exists_layer (ρ' ρ : L.Sub ι) : ∃ π, IsLayer π ρ' ρ := by
  obtain ⟨C, -, l, zero, full, -⟩ := rich_top.exists_compl_in (X := ρ') (N := ρ) auxiliaryOperator_top trivial
  obtain ⟨π, i, rfl, one, zero⟩ := exists_proj ((inf_comm ..).trans zero)
  refine ⟨π, DFunLike.congr_fun i, fun v => l (by simp), zero, fun v m => ?_⟩
  obtain ⟨a, h, b, k, rfl⟩ := Lin.Sub.mem_sup.1 (full.ge m)
  simpa [zero a h.1, one b k] using (mem_inf.1 h).1

namespace IsLayer

variable {π : L.Map ι ι} {ρ' ρ X : L.Sub ι} (h : IsLayer π ρ' ρ)
include h

omit [Complete L] [IsRich L] in
theorem rk_image (l : X ≤ ρ) : rk (π.image X) = rk X - rk (X ⊓ ρ') := by
  rw [π.rk_image, excess_eq_rank_sub_rank_inf₂]; congr 2; ext v; have := h.zero v; have := fun m => h.sub v (l m); aesop

theorem exists_kill (l : X ≤ π.range) : ∃ y, Commute π y ∧ rk y.range ≤ rk X ∧ ∀ v w, v - w ∈ X → (1 - y) v = (1 - y) w := by
  obtain ⟨e, -, rfl, one, -⟩ := exists_proj (inf_bot_eq X)
  have fix (v) (m : v ∈ e.range) : π v = v := by obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 (l m); exact h.idem v
  refine ⟨e * π, Lin.Map.ext fun v => by simpa [h.idem] using fix _ (by simp), (endRank L ι).mul_le_left .., fun v w m => ?_⟩
  rw [← sub_eq_zero, ← map_sub]; simp [-map_sub, fix _ m, one _ m]

theorem exists_glue {σ σ' : κ → L.Sub ι} (l : ∀ A, σ' A ≤ σ A) (l' : ∀ A, σ' A ≤ ρ') (le : ∀ A, σ A ≤ ρ) (a : κ → L.Map ι ι) :
    ∃ x N, Commute π x ∧ N ≤ π.range ∧ (a = 1 → x = 1) ∧ (∀ A, ∀ v ∈ σ A, x (π v) - π (a A v) ∈ N) ∧
      ((∀ A, ∀ v ∈ σ' A, a A v ∈ ρ') → rk N ≤ defect ρ' σ σ') := by
  classical
  obtain ⟨K, mem, small⟩ := exists_kernel l l'
  by_cases one : a = 1
  · exact ⟨1, ⊥, by simp [one, (exc_nonneg ..).trans small]⟩
  let s (a : κ → L.Map ι ι) := π.comp (.cotuple a)
  have e (a u) : s a u = π (∑ A, a A (u ⟨A, ·⟩)) := congrArg π (by ext; simp)
  obtain ⟨r, m, inv⟩ := exists_section (s 1) (pi σ)
  refine ⟨(s a).comp (r.comp π), (s a).image K, by ext1; simp [s, h.idem], by simp only [s, Lin.Map.image_comp]; exact π.image_mono le_top,
    fun e => (one e).elim, fun A v i => ?_, fun k => ?_⟩
  · obtain ⟨u, hu, val⟩ : ∃ u ∈ pi σ, ∀ a, s a u = π (a A v) := ⟨fun x => if x.1 = A then v x.2 else 0,
      Lin.Sub.mem_pi.2 fun B => by by_cases h : B = A <;> simp [h, i], fun a => by rw [e, Fintype.sum_eq_single A] <;> simp +contextual⟩
    have d := sub_mem (m (s 1 u)) hu
    have z : s 1 (r (s 1 u) - u) = 0 := by rw [map_sub, inv u hu, sub_self]
    have := h.sub _ (sum_mem (t := univ) fun A _ => le A (Lin.Sub.mem_pi.1 d A))
    simp only [e 1 (_ - _), Pi.one_apply, Lin.Map.one_apply] at z; rw [z, sub_zero] at this
    exact Lin.Map.mem_image.2 ⟨_, (mem _).2 ⟨d, this⟩, by simp [val, h.idem]⟩
  rw [Lin.Map.rk_image]
  exact (excess_mono₃ le_rfl fun u m => Lin.Map.mem_preimage.2 ((e a u).trans (h.zero _ (sum_mem fun A _ => k A _ (Lin.Sub.mem_pi.1 m A))))).trans small

end IsLayer

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {P : SimpleFunc Ω κ} {ψ ψ' : SimpleFunc Ω (J → L.Sub ι)} {T : Finset Γ} {g : Γ → κ → L.Map ι ι} {m δ ε : ℝ}
  {n : ℕ} {t : ℕ → ℝ} {ρ : ℕ → L.Sub ι} {σ : ℕ → κ → L.Sub ι} {π : Fin n → L.Map ι ι}

variable (P ψ' σ π) in
def layers : SimpleFunc Ω (Fin n × J → L.Sub ι) := (P.pair ψ').map fun x q => (π q.1).image (x.2 q.2 ⊓ σ q.1 x.1)

theorem sum_fin_sub (f : ℕ → ℝ) (n : ℕ) : ∑ i : Fin n, (f i - f (i + 1)) = f 0 - f n := by rw [← sum_range_sub', sum_range]

namespace Levels

variable (V : Levels μ P ψ ψ' T g m ε n t ρ σ) (h : Densities μ P ψ ψ' T g m δ) (layer : ∀ i : Fin n, IsLayer (π i) (ρ (i + 1)) (ρ i))
include V h

theorem le (i A) : σ i A ≤ ρ i := fun v m => by simpa [h.one] using V.move 1 h.one_mem i A v m

include layer

theorem large : m - δ * m - 2 * ε * m ≤ ∫ ω, ∑ q, rk (layers P ψ' σ π ω q) ∂μ := by
  let f (A) := massOf (μ.restrict (P ⁻¹' {A})) ψ'
  have e : ∫ ω, ∑ q, rk (layers P ψ' σ π ω q) ∂μ = ∑ i : Fin n, ∑ A, (f A (σ i A) - f A (σ i A ⊓ ρ (i + 1))) := by
    simp only [Fintype.sum_prod_type, f, massOf_sub]
    rw [integral_finsetSum _ fun i _ => integrable_step μ (layers P ψ' σ π) fun X => ∑ r, rk (X (i, r))]; congr! 1 with i
    rw [sum_integral_parts μ P ψ' fun A X => ∑ r, (rk (X r ⊓ σ i A) - rk (X r ⊓ (σ i A ⊓ ρ (i + 1))))]; congr! 3 with ω r
    rw [← inf_assoc]; exact (layer i).rk_image (inf_le_right.trans (V.le h ..))
  have a (i : Fin n) : ∑ A, f A (σ i A) - ∑ A, f A (σ (i + 1) A) ≤
      ∑ A, (f A (σ i A) - f A (σ i A ⊓ ρ (i + 1))) + t (i + 1) * defect (ρ (i + 1)) (σ i) (σ (i + 1)) := by
    have := V.pos (i + 1)
    grw [← sum_le_defect (V.anti' i) (V.le h _), mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_le_sum fun A _ => ?_
    rw [excess_of_ge₂ (le_inf (V.anti' i A) (V.le h ..))]; linarith [V.slope' (i + 1) A (σ i A ⊓ ρ (i + 1))]
  have b (A) : f A ⊤ ≤ f A (σ 0 A) - f A (σ n A) + t 0 * Nat.card ι := by
    rw [le_bot_iff.1 ((V.le h n A).trans_eq V.last), show f A ⊥ = 0 from (isMass_massOf ..).bot, ← rk_top (L := L)]
    linarith [V.slope' 0 A ⊤, mul_nonneg (V.pos 0).le (rk_nonneg (σ 0 A))]
  have a := sum_le_sum (s := univ) fun i _ => a i
  have b := sum_le_sum (s := univ) fun A _ => b A
  rw [sum_fin_sub fun i => ∑ A, f A (σ i A), sum_add_distrib, ← e] at a
  rw [sum_massOf, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at b
  linarith [V.small, V.first, h.large]

theorem spread (Y : Fin n → L.Sub ι) : ∫ ω, ∑ q, rk (layers P ψ' σ π ω q ⊓ Y q.1) ∂μ ≤ ∑ i : Fin n, t (i + 1) * rk ((π i).range ⊓ Y i) := by
  have int (i) := integrable_step μ (layers P ψ' σ π) fun X => ∑ r, rk (X (i, r) ⊓ Y i)
  simp only [Fintype.sum_prod_type]; rw [integral_finsetSum _ fun i _ => int i]; refine sum_le_sum fun i _ => ?_
  have l : ρ (i + 1) ≤ ρ i ⊓ (π i).preimage (Y i) := le_inf (V.anti i) fun v m => by simp [(layer i).zero v m]
  have e (X) : rk (X ⊓ (ρ i ⊓ (π i).preimage (Y i))) - rk (X ⊓ ρ (i + 1)) = rk ((π i).image (X ⊓ ρ i) ⊓ Y i) := by
    rw [← Lin.Map.image_inf_preimage, (layer i).rk_image (by order), inf_assoc X, inf_assoc X, inf_eq_right.2 l]
  refine le_trans ?_ ((V.slope (i + 1) (ρ i ⊓ (π i).preimage (Y i))).trans (mul_le_mul_of_nonneg_left ?_ (V.pos _).le))
  · simp only [massOf_sub, e]
    exact integral_mono (int i) (integrable_step μ ψ fun X => ∑ r, rk ((π i).image (X r ⊓ ρ i) ⊓ Y i)) fun ω => sum_le_sum fun r _ =>
      rk_mono (inf_le_inf_right _ ((π i).image_mono (inf_le_inf (fun v m => by simpa [h.one] using h.move 1 h.one_mem ω r v m) (V.le h ..))))
  · simpa using (e ⊤).trans_le (rk_mono (inf_le_inf_right _ ((π i).image_mono le_top)))

theorem check {γ η} (a : γ ∈ T) (b : η ∈ T) (c : γ * η ∈ T) (ω : Ω) (x : Fin n → L.Map ι ι) (Y : Fin n × J → L.Sub ι)
    (H : ∀ (i : Fin n) r, ∀ v ∈ σ i (P ω), ∀ w ∈ ψ' (η • ω) r ⊓ σ i (P (η • ω)), π i (g η (P ω) v) = π i w →
      π i (g (γ * η) (P ω) v) = π i (g γ (P (η • ω)) w) → x i (π i v) ∈ Y (i, r)) :
    ∑ q, exc ((x q.1).image (layers P ψ' σ π ω q)) (Y q) ≤ m - ∑ q, rk (layers P ψ' σ π (η • ω) q) := by
  rw [le_sub_iff_add_le, ← sum_add_distrib, Fintype.sum_prod_type_right]
  refine (sum_le_sum fun r _ => ?_).trans (h.le (η • ω))
  let E (i) := ψ (η • ω) r ⊓ (ρ i ⊓ (g γ (P (η • ω))).preimage (ρ i))
  refine le_trans (sum_le_sum fun i _ => ?_) ((sum_fin_sub (rk <| E ·) n).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_mono inf_le_left)))
  let D (ω) := ψ' ω r ⊓ σ i (P ω)
  have l : D (η • ω) ⊔ E (i + 1) ≤ E i := sup_le (inf_le_inf (fun v m => by simpa [h.one] using h.move 1 h.one_mem _ r v m)
    (le_inf (V.le h ..) fun v m => Lin.Map.mem_preimage.2 (V.move γ a _ _ v m))) (by have := V.anti i; simp only [E]; gcongr)
  have first : exc (((x i).comp (π i)).image (D ω)) (Y (i, r)) ≤ exc (E i) (D (η • ω) ⊔ E (i + 1)) := by
    refine (excess_mono₃ le_rfl (d := ((x i).comp (π i)).image (D ω ⊓ (g η (P ω)).preimage (D (η • ω) ⊔ E (i + 1)))) (Lin.Map.image_le_iff.2 fun v m => ?_)).trans
      ((Lin.Map.excess_image_le₄ ..).trans (le_trans ?_ ((g η (P ω)).excess_preimage_le₄ ..)))
    · obtain ⟨w, hw, z, hz, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 (mem_inf.1 m).2)
      refine Lin.Map.mem_preimage.2 (H i r v m.1.2 w hw (by simp [← e, (layer i).zero z hz.2.1]) ?_)
      simp [← h.mul γ a η b c ω r v m.1.1, ← e, (layer i).zero _ (Lin.Map.mem_preimage.1 hz.2.2)]
    rw [excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂]
    refine excess_mono₃ (fun v m => ?_) le_rfl
    simpa [E, h.mul γ a η b c ω r v m.1] using ⟨h.move η b ω r v m.1, V.move η b _ _ v m.2, V.move _ c _ _ v m.2⟩
  have second : rk ((π i).image (D (η • ω))) ≤ exc (D (η • ω)) (E (i + 1)) :=
    ((π i).rk_image _).trans_le (excess_mono₃ le_rfl fun v m => Lin.Map.mem_preimage.2 ((layer i).zero v m.2.1))
  rw [excess_of_ge₂ l, Lin.Map.image_comp] at first
  exact (add_le_add first second).trans (by simp [exc])

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]

theorem stage (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 6) (δ1 : δ ≤ ε) {D : Finset (Set Ω)} (colours : ∀ C ∈ D, ∃ s, C = P ⁻¹' s) (room : m ≤ Nat.card ((Fin n × J) × ι)) :
    Nonempty (Stage L μ T D (6 * ε)) := by
  classical
  have m0 := h.pos
  have large : m - 3 * ε * m ≤ ∫ ω, ∑ q, rk (layers P ψ' σ π ω q) ∂μ := by nlinarith [V.large h layer]
  obtain ⟨τ, τ0, whole⟩ := V.whole
  choose k whole using whole
  have weight (f : Fin n → ℝ) : ∑ i, k i * f i = (∑ i : Fin n, t (i + 1) * f i) / τ := by simp [whole, mul_assoc, ← mul_sum, τ0.ne']
  have lower : m / 2 ≤ ∑ i : Fin n, t (i + 1) * rk (π i).range := by have := V.spread h layer fun _ => ⊤; simp only [inf_top_eq] at this; nlinarith
  have upper : ∑ i : Fin n, t (i + 1) * rk (π i).range ≤ (1 + ε) * m := by
    have f := isMass_massOf μ ψ
    grw [← h.mass_le, ← f.mono (le_top (a := ρ 0)), ← sub_le_self (massOf μ ψ (ρ 0)) (f.nonneg (ρ n)), ← sum_fin_sub fun i => massOf μ ψ (ρ i), mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : (π i).range = (π i).image (ρ i) := by ext; have := (layer i).idem; have := (layer i).mem; simp; grind
    grw [V.ratio, mul_assoc]; swap; · simp
    rw [this, (layer i).rk_image le_rfl, inf_eq_right.2 (V.anti i)]; gcongr; linarith [V.slope i (ρ (i + 1))]
  let Small (y : Fin n → L.Map ι ι) := Commute π y ∧ ∑ i : Fin n, t (i + 1) * rk (y i).range ≤ 3 * (ε * m)
  have kill (N : Fin n → L.Sub ι) (l : ∀ i, N i ≤ (π i).range) (r : ∀ i, rk (N i) ≤ 3 * defect (ρ (i + 1)) (σ i) (σ (i + 1))) :
      ∃ y, Small y ∧ ∀ i v w, v - w ∈ N i → (1 - y i) v = (1 - y i) w := by
    choose y c le e using fun i => (layer i).exists_kill (l i)
    refine ⟨y, ⟨funext c, ?_⟩, e⟩
    grw [← V.small, mul_sum]; exact sum_le_sum fun i _ => by nlinarith [le i, r i, V.pos (i + 1)]
  choose x N comm inside one rel bound using fun a (i : Fin n) => (layer i).exists_glue (V.anti' i) (V.le h _) (V.le h i) a
  have bound' {γ} (a : γ ∈ T) (i) := bound (g γ) i (V.move γ a _)
  have mean (η : Γ) {F : Ω → ℝ} (l : 0 ≤ F) (k : ∀ ω, F ω ≤ m - ∑ q, rk (layers P ψ' σ π (η • ω) q)) : ∫ ω, F ω ∂μ ≤ 6 * ε * m := by
    have i := integrable_step μ ((layers P ψ' σ π).comp (η • ·) (measurable_const_smul η)) fun X => m - ∑ q, rk (X q)
    simp only [SimpleFunc.coe_comp, Function.comp_apply] at i
    refine (integral_mono_of_nonneg (.of_forall l) i (.of_forall k)).trans ?_
    rw [integral_smul_eq_self (g := η) fun ω => m - ∑ q, rk (layers P ψ' σ π ω q)]
    rw [integral_sub (integrable_const m) (integrable_step μ (layers P ψ' σ π) fun X => ∑ q, rk (X q)), integral_const, probReal_univ, one_smul]; nlinarith
  refine States.stage (π := π) (n := k) (β := layers P ψ' σ π) (Small := Small) (ρ := fun γ => x (g γ))
    ⟨funext fun i => Lin.Map.ext (layer i).idem, ?_, fun s => ⟨s.1, ?_⟩, fun ω => ?_, fun y => ?_, fun C mem => ?_, fun γ => funext (comm _),
      funext fun i => one _ i h.one, fun γ a η b c => ?_, fun γ a => ?_⟩ m0 room
  · rw [weight]; exact div_pos (by linarith) τ0
  · rw [weight, weight, ← mul_div_assoc]; gcongr; nlinarith [s.2]
  · exact sub_nonneg.1 ((sum_nonneg fun _ _ => exc_nonneg ..).trans
      (V.check h layer h.one_mem h.one_mem (by simpa using h.one_mem) ω 1 (fun _ => ⊤) (by simp) |>.trans_eq (by rw [one_smul])))
  · have a := V.spread h layer fun i => (y i).ker
    have b : ∑ i : Fin n, t (i + 1) * rk (y i * π i).range ≤ ∑ i : Fin n, t (i + 1) * rk (π i).range :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((endRank L ι).mul_le_right ..) (V.pos _).le
    simp only [fun i X => eq_sub_of_add_eq ((y i).rk_exact X), mul_sub, sum_sub_distrib, ← image_mul (y _) (π _) ⊤] at a
    rw [integral_sub (integrable_step μ (layers P ψ' σ π) fun X => ∑ q, rk (X q)) (integrable_step μ (layers P ψ' σ π) fun X => ∑ q, rk ((y q.1).image (X q)))] at a
    have key {X Z B : ℝ} (_ : 0 ≤ X) (p : 0 < Z) (l : X ≤ Z) (u : Z ≤ (1 + ε) * m) (a : m - 3 * ε * m - B ≤ Z - X) : X / Z ≤ B / m + 6 * ε := by
      rw [← sub_le_iff_le_add, le_div_iff₀ m0]; nlinarith [div_mul_cancel₀ X p.ne', (div_le_one p).2 l, show 0 ≤ ε * m * (X / Z) by positivity]
    rw [weight, weight, div_div_div_cancel_right₀ τ0.ne']
    exact key (sum_nonneg fun _ _ => mul_nonneg (V.pos _).le (rk_nonneg _)) (by linarith) b upper (by linarith)
  · obtain ⟨s, rfl⟩ := colours C mem
    let a (A) : L.Map ι ι := if A ∈ s then 1 else 0
    obtain ⟨y, small, e⟩ := kill (N a) (inside a) fun i => by
      linarith [rk_nonneg (N a i), bound a i fun A v m => by simp only [a]; split_ifs; exacts [V.le h _ _ m, zero_mem _]]
    refine ⟨x a, y, funext (comm a), small, fun ω q v m => e _ _ _ ?_⟩
    obtain ⟨v, i, rfl⟩ := Lin.Map.mem_image.1 m
    by_cases c : P ω ∈ s <;> simpa [a, c] using rel a q.1 (P ω) v i.2
  · obtain ⟨y, small, e⟩ := kill (fun i => N (g (γ * η)) i ⊔ (x (g γ) i).image (N (g η) i) ⊔ N (g γ) i) (fun i => sup_le (sup_le (inside ..) (by
      grw [inside, ← image_mul, ← (comm ..).eq, image_mul]; exact (π i).image_mono le_top)) (inside ..)) fun i => by
        grw [rk_sup_le, rk_sup_le, Lin.Map.rk_image_le]; linarith [bound' a i, bound' b i, bound' c i]
    refine ⟨y, small, mean η (fun _ => sum_nonneg fun _ _ => rk_nonneg _) fun ω => ?_⟩
    simp only [← excess_bot₂ (Lin.Map.image ..)]
    refine V.check h layer a b c ω _ (fun _ => ⊥) fun i r v hv w hw p q => (map_sub (1 - y i) ..).trans (sub_eq_zero.2 (e _ _ _ ?_))
    refine Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_sup.2 ⟨_, rel _ i _ v hv, _, Lin.Map.mem_image.2 ⟨_, neg_mem (rel _ i _ v hv), rfl⟩, rfl⟩, _, neg_mem (rel _ i _ w hw.2), ?_⟩
    simp [p, q]; abel
  · obtain ⟨y, small, e⟩ := kill (N (g γ)) (inside _) fun i => by linarith [rk_nonneg (N (g γ) i), bound' a i]
    exact ⟨y, small, mean γ (fun _ => sum_nonneg fun _ _ => exc_nonneg ..) fun ω => V.check h layer h.one_mem a (by simpa) ω _ _ fun i r v hv w hw p _ =>
      Lin.Map.mem_image.2 ⟨π i w, Lin.Map.mem_image.2 ⟨w, hw, rfl⟩, (e _ _ _ (p ▸ rel _ i _ v hv)).symm⟩⟩

end Levels

end RamanujanBound.Labels
