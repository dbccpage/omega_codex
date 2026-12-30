import Gln.GaussianModel.SteinbergForms.Sheets.Lines.SheetOfGenerators
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Hensel

noncomputable section

namespace SteinbergForms.Sheets.Tight
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop SteinbergRankThree.Limit Lin.Sub Lines
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
open Fintype (card)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 𝒥 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)
  {α β : Type} [Fintype α] [Fintype β] {ε θ : ℝ}

theorem exists_harnack (p : 0 < ε) (l : ε ≤ 1) : ∃ C > 0, ∀ (A : Matrix α β (Form K)) (n), ∀ θ > 0,
    matLen (A.map (F.value.comp (freeze n))) θ / θ ≤ (1 + ε) * (matLen (A.map F.value) (C * θ) / (C * θ)) := by
  obtain ⟨d, pd, sp⟩ := F.spread
  obtain ⟨E, H, lE⟩ := ((exists_thick_spread pd).and (eventually_ge_atTop 4⁻¹)).exists
  refine ⟨128 * E / ε ^ 2, by positivity, fun A n θ q => (div_le_iff₀' (by positivity)).1 (le_of_forall_gt_imp_ge_of_dense fun r lt => (div_le_iff₀' (by positivity)).2 ?_)⟩
  refine le_of_tendsto (F.tendsto_len (A.map (freeze n)) q) (eventually_uiter.2 ?_)
  filter_upwards [P.free H, eventually_uiter.1 ((F.tendsto_len A (by positivity)).eventually_le_const lt), F.eventually_half] with k H b m
  exact .of_forall fun _ => Fibre.harnackProperty_forms A k (128 * E / ε ^ 2 * θ) q p l (by gcongr) (le_of_eq (by field_simp; ring)) (H (P.inner k) (fun j => F.pt (k, j)) _
    (fun _ => sp k _) (b.mono fun j b => ⟨by simpa using m _ 1 norm_one, b⟩)) _ (mem_half.2 (norm_root_sub (isPrimitiveRoot_level _).1 (k.sub_le n) 2))

theorem scale_pos (j : ℕ) : 0 < (ℓ : ℝ)⁻¹ ^ j := pow_pos (inv_pos.2 (one_pos.trans Bop.one_lt)) j

variable (W : ValuedProd 𝒥 (fun _ => P.V.K) ((ℓ : ℝ)⁻¹ ^ ·))

theorem exists_lim (a : ℕ → Form K) : ∃ b : Bop W.K, HasOperatorLimit₂ W (fun j => val (F.value (a j))) (val b) ∧ ‖b‖ ≤ 1 :=
  let ⟨_, s, o⟩ := exists_on_family fun j => (val (F.value (a j))).graph
  let ⟨b, h⟩ := exists_to_zero W (a := fun j => val (F.value (a j))) (.of_forall scale_pos) s (.of_forall o) fun _ p => .of_forall fun _ => (divisible_limOp ..).near p
  ⟨.mk b ⟨0, h.2⟩, h.1, norm_le_one_iff.2 h.2⟩

def lim : (ℕ → Form K) →+* Bop W.K :=
  have t (a) := (exists_lim F W a).choose_spec.1
  { toFun a := (exists_lim F W a).choose
    map_one' := Bop.ext ((t 1).unique .one (.of_forall fun _ => by simp))
    map_zero' := Bop.ext ((t 0).unique .zero (.of_forall fun _ => by simp))
    map_mul' a b := Bop.ext ((t _).unique ((t a).mul (t b)) (.of_forall fun _ => by simp))
    map_add' a b := Bop.ext ((t _).unique ((t a).add (t b)) (.of_forall fun _ => by simp)) }

theorem lim_spec (a) : HasOperatorLimit₂ W (fun j => val (F.value (a j))) (val (lim F W a)) ∧ ‖lim F W a‖ ≤ 1 := (exists_lim F W a).choose_spec

attribute [irreducible] lim

theorem graph_lim (a) : W.lim (fun j => (val (F.value (a j))).graph) = (val (lim F W a)).graph := (lim_spec F W a).1.lim_eq (.of_forall fun _ => rfl)

theorem lim_move (g a) : lim F W (fun j => Form.move g (a j)) = g • lim F W a := Bop.ext <| Lin.Map.graph_injective <| by
  have e {Ω : Lin} [Tensor Ω] [ValuedField Ω] (b : Bop Ω) : (val (g • b)).graph = perm g (val b).graph := by simp
  rw [e, ← graph_lim, ← graph_lim, ValuedLimit.lim, ValuedLimit.lim, ← W.point.map_perm]
  simp only [F.value_move, e, ultralimit_perm]

def frozen (n : ℕ) : (ℕ → Form K) →+* Bop W.K := (lim F W).comp ((freeze n).compLeft ℕ)

variable (A : Matrix α β (ℕ → Form K))

theorem act_le : (toMap (A.map (lim F W))).act (ball 0) ≤ ball 0 := act_toMap_le fun _ _ => by simpa using (lim_spec ..).2

theorem lim_matrix : W.lim (fun j => (Split.eval F (A.map (· j))).graph) = (toMap (A.map (lim F W))).graph := by
  have h (p : α × β) := Limit.hasValue_iff.2 (graph_lim F W (A p.1 p.2))
  simp only [Split.eval, Split.toMap_eq_block, Matrix.map_apply]
  refine .trans (congrArg (W.point ·) ?_) ((HasValue.ofMat _).comp ((HasValue.pi h).comp (.ofMat _)))
  simp only [Split.block, Lin.Map.pi, Lin.Map.graph_comp, Lin.Map.graph_tuple]; simp

theorem tendsto_len (Y : ℕ → P.V.K.Sub α) (p : 0 < θ) :
    Tendsto (fun j => ValuedField.len ((Split.eval F (A.map (· j))).act (ball 0)) (lat (Y j) ⊔ ball (θ * (ℓ : ℝ)⁻¹ ^ j)) / (ℓ : ℝ)⁻¹ ^ j) 𝒥
      (𝓝 (ValuedField.len ((toMap (A.map (lim F W))).act (ball 0)) (lat (W.lim Y) ⊔ ball θ))) := by
  simpa only [lim_matrix, Split.lat_graph (Split.eval_le ..), Split.lat_graph (act_le ..), Lin.Sub.map_one] using
    W.tendsto_len (.of_forall scale_pos) (fun j => (Split.eval F (A.map (· j))).graph) Y .snd 1 p

theorem tendsto_matLen (p : 0 < θ) :
    Tendsto (fun j => matLen ((A.map (· j)).map F.value) (θ * (ℓ : ℝ)⁻¹ ^ j) / (θ * (ℓ : ℝ)⁻¹ ^ j)) 𝒥 (𝓝 (matLen (A.map (lim F W)) θ / θ)) := by
  have := (tendsto_len F W A (fun _ => ⊥) p).div_const θ
  simp only [ValuedLimit.lim, ultralimit_bot, Lax.map_bot, lat_bot, bot_sup_eq, div_div, mul_comm _ θ] at this
  exact this

theorem range_eq {Y : ℕ → P.V.K.Sub α} (h : ∀ j, (Split.eval F (A.map (· j))).act (ball 0) = lat (Y j)) : (toMap (A.map (lim F W))).range = W.lim Y := by
  have le {M M' : W.K.Mod α} (l : M ≤ ball 0) (h : ∀ θ > 0, 0 = ValuedField.len M (M' ⊔ ball θ)) : M ≤ M' := le_of_forall_le_sup_ball fun t =>
    (le_of_len (by within) (h (max 1 t) (by positivity)).ge).trans (by gcongr; simp)
  have zero (M M' : P.V.K.Mod α) : ValuedField.len M (M ⊔ M') = 0 := len_of_le le_sup_left
  have := (le (M' := lat (W.lim Y)) (act_le F W A) fun θ p => by simpa only [h, zero, zero_div, tendsto_const_nhds_iff] using tendsto_len F W A Y p).antisymm
    (le (lat_le_ball _) fun θ p => by
      simpa only [lim_matrix, Split.lat_graph (Split.eval_le ..), Split.lat_graph (act_le ..), Lin.Sub.map_one, h, zero, zero_div, tendsto_const_nhds_iff] using
        W.tendsto_len (.of_forall scale_pos) Y (fun j => (Split.eval F (A.map (· j))).graph) 1 .snd p)
  simpa using congrArg (span ·) this

theorem rk_ker_le (n) : rk (toMap (A.map (lim F W))).ker ≤ rk (toMap (A.map (frozen F W n))).ker := by
  suffices rk (toMap (A.map (frozen F W n))).range ≤ rk (toMap (A.map (lim F W))).range by
    linarith [(toMap (A.map (lim F W))).rk_ker_add_range, (toMap (A.map (frozen F W n))).rk_ker_add_range]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (1 + ε) * rk (toMap (A.map (lim F W))).range)
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left inf_le_left) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun ε e => ?_)
  obtain ⟨C, c, h⟩ := exists_harnack (α := α) (β := β) F e.1 e.2
  refine le_of_tendsto (Zeros.tendsto_matLen _) ((eventually_gt_atTop 0).mono fun θ p => ?_)
  refine (le_of_tendsto_of_tendsto' (tendsto_matLen F W (A.map ((freeze n).compLeft ℕ)) p) ((tendsto_matLen F W A (mul_pos c p)).const_mul (1 + ε)) fun j => ?_).trans
    (mul_le_mul_of_nonneg_left (Zeros.matLen_div_le (fun _ _ => (lim_spec ..).2) (mul_pos c p)) (by linarith [e.1]))
  rw [mul_assoc]; exact h (A.map (· j)) n _ (mul_pos p (scale_pos j))

def Joins (n : ℕ) (ε : ℝ) (Z X : W.K.Sub Unit) : Prop := ∃ s : Problem (ℕ → Form K),
  s.count (frozen F W n) ≤ s.count (lim F W) + ε ∧ exc Z (s.value (frozen F W n)) ≤ ε ∧ exc (s.value (lim F W)) X ≤ 49 * ε

variable {F W} {n : ℕ}

theorem Joins.mono {Z X δ} (h : Joins F W n ε Z X) (l : ε ≤ δ) : Joins F W n δ Z X := h.imp fun _ ⟨_, _, _⟩ => ⟨by linarith, by linarith, by linarith⟩

theorem Joins.copy {Z X} (h : Joins F W n ε Z X) (g) : Joins F W n ε (perm g Z) (perm g X) := by
  obtain ⟨s, h⟩ := h
  let t : Problem (ℕ → Form K) := ⟨fun k j => (s.cond k j).move g, fun k j => (s.read k j).move g⟩
  have key {χ : (ℕ → Form K) → Bop W.K} (e : ∀ a : ℕ → Form K, χ (fun j => (a j).move g) = g • χ a) : t.count χ = s.count χ ∧ t.value χ = perm g (s.value χ) := by
    have : Lines.kernel (fun k => g • χ (s.cond k)) = perm g (Lines.kernel fun k => χ (s.cond k)) := by simp [Lines.kernel]
    simp [Problem.count, Problem.value, t, e, this]
  have one := key (lim_move F W g); have two := key (χ := frozen F W n) fun a => lim_move F W g fun j => freeze n (a j)
  exact ⟨t, by simpa only [one, two, Emb.excess_hom_eq] using h⟩

theorem excess_pi_le_of_joins {Z X : α → W.K.Sub Unit} (h : ∀ a, ∀ ε > 0, Joins F W n ε (Z a) (X a)) (Y : ℕ → K.Sub (α × Unit)) :
    exc (.pi Z) (W.lim fun j => P.diag (Y j)) ≤ exc (.pi X) (W.lim fun j => P.diag (Y j)) := le_of_forall_pos_le_add fun η p => by
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p (51 * card α)
  choose s count low high using (h · ε p)
  obtain ⟨β, γ, _, _, A, B, -, -, eq⟩ := Problem.exists_matrices s (p := ⊤) trivial (fun _ _ => trivial) fun _ _ => trivial
  choose f act using fun j => Split.exists_act_eq (lat (Y j))
  choose M e le using fun j => exists_toMap ((act j).trans_le (lat_le_ball _))
  let C : Matrix (α × Unit) (α × Unit) (ℕ → Form K) := .of fun u v j => .const _ (le j u v)
  have range := range_eq F W C (Y := fun j => P.diag (Y j)) fun j => by
    rw [← (P.V.isScalingEmbedding₂ one_pos).mod_lat, ← act, Split.mod_act, IsScalingEmbedding.mod_ball_zero, ← e]
    congr 1; ext; simp [C, Split.eval, toMap_apply, onMap_toMap_apply, Split.value_const]
  generalize (W.lim fun j => P.diag (Y j)) = U at range ⊢
  have key (χ : (ℕ → Form K) →+* Bop W.K) (r : (toMap (C.map χ)).range = U) :
      rk (toMap ((Matrix.fromBlocks A 0 B C).map χ)).ker + rk ((.pi fun a => (s a).value χ) ⊔ U) = ∑ a, (s a).count χ + Nat.card (α × Unit) := by
    have := ((toMap (B.map χ)).copair (toMap (C.map χ))).rk_exact ((toMap (A.map χ)).ker.prod ⊤)
    rw [rk_prod, rk_top, (eq χ).1] at this
    rw [← this, ← (eq χ).2, ← r]
    congr 2
    · ext; simp [funext_iff, toMap_apply]
    · simp [Lin.Map.copair, Lin.Sub.sup_eq_map]
  have one := (excess_triangle₄ (.pi Z) (.pi fun a => (s a).value (frozen F W n)) U); have two := excess_triangle₄ (.pi fun a => (s a).value (lim F W)) (.pi X) U
  grw [excess_pi₂, Finset.sum_le_card_nsmul _ _ _ fun a _ => low a] at one; grw [excess_pi₂, Finset.sum_le_card_nsmul _ _ _ fun a _ => high a] at two
  have three := Finset.sum_le_sum (s := .univ) fun a _ => count a
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, exc] at one two three ⊢
  linarith [key _ range, key (frozen F W n) range, rk_ker_le F W (.fromBlocks A 0 B C) n]

theorem rank_small {t : ℕ → ℝ} (p : ∀ j, 0 < t j) {C} (l : ∀ᶠ j in 𝒥, t j ≤ C * (ℓ : ℝ)⁻¹ ^ j) : (val (lim F W fun j => small (p j))).range = ⊤ := by
  refine rk_eq_card.1 ((rk_le_card _).antisymm ?_)
  have := le_of_tendsto_of_tendsto ((tendsto_id.const_div_atTop C).const_sub 1) (Zeros.tendsto_matLen ((Matrix.of fun _ _ : Unit => fun j => small (p j)).map (lim F W)))
    (((eventually_gt_atTop 0).and (eventually_ge_atTop C)).mono fun θ q => ge_of_tendsto (tendsto_matLen F W _ q.1) (l.mono fun j l => by
      have s := scale_pos j
      have e : (val (F.value (small (p j)))).act (ball 0) = ball (t j) := by
        rw [small, val_const, ← (P.V.isScalingEmbedding₂ one_pos).mod_ball_zero, ← Split.mod_act]; simp [Bop.val_power]
      rw [matLen, toMap_unit]
      simp only [Matrix.map_apply, Matrix.of_apply, e, id]
      rw [len_ball_ball (l.trans (by grw [q.2]))]; grw [l]
      exacts [le_of_eq (by field_simp [q.1.ne']; simp), (mul_pos q.1 s).le]))
  simpa using this

variable (F W) {Λ N : Type} [Fintype Λ] [Fintype N] (c : ℕ → Λ → Form K) (r : ℕ → N → Form K) {δ κ C : ℝ} {t : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → K.Sub Unit}

abbrev problem : Problem (ℕ → Form K) := ⟨fun k j => c j k, fun k j => r j k⟩

theorem ker_column {Ω : Lin} [Tensor Ω] [ValuedField Ω] {R : Type} (χ : R → Bop Ω) (a : Λ → R) :
    (toMap ((Matrix.of fun k (_ : Unit) => a k).map χ)).ker = Lines.kernel (χ <| a ·) := by ext; simp [funext_iff, toMap_apply, Unique.forall_iff]

theorem mem_lim {a : ℕ → Form K} {U Y : ℕ → P.V.K.Sub Unit} (k : ∀ j, (val (F.value (a j))).image (U j) ≤ Y j) {y} (m : y ∈ W.lim U) : val (lim F W a) y ∈ W.lim Y :=
  (Limit.hasValue_iff.2 (graph_lim F W a)).mem m fun y m =>
    ((ultralimit_image (fun j => val (F.value (a j))) U).ge.trans (ultralimit_mono₄ (.of_forall k))) (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)

theorem lim_kernel_le : (W.lim fun j => Lines.kernel (F.value <| c j ·)) ≤ Lines.kernel fun k => lim F W (c · k) := fun y m => mem_kernel.2 fun k => by
  simpa using mem_lim F W (a := (c · k)) (Y := fun _ => ⊥) (fun j => Lin.Map.image_le_iff.2 fun _ m => by simpa using mem_kernel.1 m k) m

theorem image_le_value {Ω : Lin} [Tensor Ω] [ValuedField Ω] (s : Problem (Form K)) (χ : Form K → Bop Ω) (m) :
    (val (χ (s.read m))).image (Lines.kernel (χ <| s.cond ·)) ≤ s.value χ := by
  classical
  refine Lin.Map.image_le_iff.2 fun y k => Lin.Map.mem_preimage.2 ((Problem.mem_value ..).2 ⟨Pi.single m (y ()), fun i a => ?_, ?_⟩)
  · by_cases e : i = m <;> simp [e, ← Pi.zero_def]; exact mem_kernel.1 k a
  · rw [Finset.sum_eq_single m] <;> simp +contextual [← Pi.zero_def]

theorem excess_value_lim_le_card_mul (l : rk (Lines.kernel fun k => lim F W (c · k)) - rk (W.lim fun j => Lines.kernel (F.value <| c j ·)) ≤ δ) :
    exc ((problem c r).value (lim F W)) (W.lim fun j => Problem.value ⟨c j, r j⟩ F.value) ≤ card N * δ := (problem c r).excess_value_le₃ _ fun m => by
  have : (val (lim F W (r · m))).image (W.lim fun j => Lines.kernel (F.value <| c j ·)) ≤ W.lim fun j => Problem.value ⟨c j, r j⟩ F.value :=
    Lin.Map.image_le_iff.2 fun y k => Lin.Map.mem_preimage.2 (mem_lim F W (a := (r · m)) (fun j => image_le_value ⟨c j, r j⟩ F.value m) k)
  grw [← this, Lin.Map.excess_image_le₄, exc, sup_eq_left.2 (lim_kernel_le F W c), l]

variable {c r}

theorem le_rk_kernel {s : Problem (Form K)} {t Z} (h : s.Solves δ κ t Z) : κ - δ ≤ rk (Lines.kernel (F.value <| s.cond ·)) := by
  rw [← ker_column]
  exact le_rk_ker F (fun k _ => h.cond k) (.of_forall fun i => (h.reads i).mono fun k h ζ z => by rw [ker_column]; exact (h ζ z).le_kernel)

theorem witness_lim {d p : ℕ → Form K} {G : ℕ → Λ → Form K} {x : ℕ → N → Form K}
    (w : ∀ j, Problem.Witness ⟨c j, r j⟩ (F.value.comp (freeze n)) δ κ (F.value (d j)) (F.value (p j)) (F.value <| G j ·) (F.value <| x j ·)) :
    (problem c r).Witness (frozen F W n) δ κ (lim F W d) (lim F W p) (fun k => lim F W (G · k)) fun m => lim F W (x · m) := by
  have rank (a : ℕ → Form K) {b} (l : ∀ j, (F.value (a j)).rank ≤ b) : (lim F W a).rank ≤ b := (lim_spec F W a).1.rk_le (.of_forall l)
  have inverse := rank (d - ∑ k, (fun j => G j k : ℕ → Form K) * (freeze n).compLeft ℕ (c · k)) fun j => by simpa using (w j).inverse
  have kills (m k) := rank ((freeze n).compLeft ℕ (c · k) * fun j => x j m) fun j => by simpa using (w j).kills m k
  have reads := rank ((∑ m, (freeze n).compLeft ℕ (r · m) * fun j => x j m) - p * d) (b := card N * δ) fun j => by simpa using (w j).reads
  simp only [map_sub, map_sum, map_mul] at inverse kills reads
  exact ⟨inverse, kills, reads⟩

theorem bounds_of_witness {Ω : Lin} [Tensor Ω] [ValuedField Ω] {R : Type} [Ring R] {s : Problem R} {χ : R → Bop Ω} {d p G x} (w : s.Witness χ δ κ d p G x)
    (onto : (val d).range = ⊤) : rk (Lines.kernel (χ <| s.cond ·)) ≤ κ + δ ∧ exc (val p).range (s.value χ) ≤ card s.N * δ + card s.N * (card s.Λ * δ) :=
  ⟨(Lin.Map.rk_image_eq _ _ ((Lin.Map.injective_iff_surjective _ rfl).2 ((Lin.Map.surjective_iff _).2 onto))).ge.trans
    (w.inverse.trans' (rk_mono (Lin.Map.image_le_iff.2 fun y m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨y, by simp at m; simp [m]⟩)))),
    le_trans (by rw [range_mul, onto]) (s.excess_range_value_le _ (fun m => excess_kernel_le₂ fun k => range_mul _ (x m) ▸ w.kills m k) w.reads)⟩

theorem range_lim {p : ℕ → Form K} {Y : ℕ → _} (h : ∀ j, (F.value (p j)).lattice = lat (Y j)) : (val (lim F W p)).range = W.lim Y := by
  rw [← range_eq F W (.of fun _ _ : Unit => p) fun j => by rw [Split.eval, toMap_unit]; exact h j, toMap_unit]; rfl

theorem joins (h : ∀ j, Problem.Solves ⟨c j, r j⟩ δ κ (t j) (Z j)) (l : ∀ᶠ j in 𝒥, t j n ≤ C * (ℓ : ℝ)⁻¹ ^ j) (err : card N * (3 * card Λ + 4) * δ ≤ ε)
    (real : ∀ j, Realisable (Z j)) : Joins F W n ε (W.lim fun j => P.diag (Z j n)) (W.lim fun j => generic F (Z j)) := by
  have δ0 := (h 0).pos
  have e₁ : 0 ≤ card N * δ := by positivity
  have e₂ : 0 ≤ card N * (card Λ * δ) := by positivity
  choose p np G x _ w using fun j => (h j).exists_witness n
  obtain ⟨upper, inside⟩ := bounds_of_witness (witness_lim F W fun j => (w j F).2) (rank_small (fun j => (h j).depth n) l)
  rw [range_lim F W fun j => (w j F).1] at inside
  have lower : κ - δ ≤ rk (W.lim fun j => Lines.kernel (F.value <| c j ·)) :=
    (ge_of_tendsto' (tendsto_rk_ultralimit (𝒰 := 𝒥) fun j => Lines.kernel (F.value <| c j ·)) fun j => le_rk_kernel F (h j)).trans (W.point.rk_eq _).ge
  have between := rk_ker_le F W (.of fun k (_ : Unit) => (c · k)) n
  rw [ker_column, ker_column] at between
  dsimp only at upper inside
  refine ⟨problem c r, ?_, inside.trans (by linarith), ?_⟩
  · dsimp only [Problem.count]; grw [upper, ← lim_kernel_le, ← lower]; linarith
  have two : exc (W.lim fun j => Problem.value ⟨c j, r j⟩ F.value) (W.lim fun j => generic F (Z j)) ≤ 48 * ε :=
    (excess_le_dist₂ ..).trans ((W.point.toSpec.dist_le ..).trans (le_of_tendsto' (tendsto_dist_ultralimit ..) fun j => (real j).dist_le F ((h j).follows.mono err)))
  exact (excess_triangle₄ ..).trans ((add_le_add (excess_value_lim_le_card_mul F W c r (δ := 2 * δ) (by linarith only [upper, lower, between])) two).trans (by linarith only [err, e₁, e₂]))

end SteinbergForms.Sheets.Tight
