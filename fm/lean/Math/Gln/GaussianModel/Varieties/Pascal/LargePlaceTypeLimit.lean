import Gln.GaussianModel.Varieties.Pascal.LineCongruence
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Filter Topology Finset RankTwoForms.Planes Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {η ε a b c d : ℝ} {α : Type} [Finite α]

def primeIntervalProduct (a b : ℝ) (i : τ) : ℕ := ∏ p ∈ Ioc ⌊a * τ.N i⌋₊ ⌊b * τ.N i⌋₊ with p.Prime, p

theorem exists_moduli (s : Finset (ℝ × Mark)) (small : η ∈ Set.Ioo 0 1) : ∃ m : ℝ → τ → ℕ, ∃ β > 0, (∀ x > 0, ∀ᶠ y in atTop, ∀ i, (m x i).Coprime (m y i)) ∧
    ∀ᶠ x in atTop, (∃ b ≥ β, EventuallyCoprime (m x) b) ∧ (∃ t > 0, ∃ l, ∀ i, m x i ∣ primeIntervalProduct t 2⁻¹ i ^ l) ∧ ∀ ξ ∈ s.image Prod.fst, 1 ≤ η * ⌈exp ξ * x⌉₊ ∧
      ∀ {M : Width τ} [M.Linear] (F : Frame W M), M.scale = exp ξ → ∀ d {α : Type} (k : α → Mark), (∀ j, (ξ, k j) ∈ s) →
        Congruent W (m x) η F.sites (fun j => project F (enlargeStep η (k j))) fun j => packing F d (matrixOf ⌈exp ξ * x⌉₊ (check (k j).1 ⌈clamp (k j).2 * ⌈exp ξ * x⌉₊⌉₊)) := by
  classical
  obtain ⟨h, h0, wide⟩ := (continuousAt_const.eventually_lt (x₀ := 0) (f := fun _ => 1 - η) (g := fun h => exp (-(2 * h))) (by fun_prop) (by simpa using small.1)).exists_gt
  obtain ⟨c, c0, shallow⟩ := ((s.image Prod.fst).eventually_all.2 fun ξ _ => eventually_le_nhds (mul_pos small.1 (exp_pos ξ))).exists_gt
  obtain ⟨ρ, ρ0, dense⟩ := exists_density (s.image (·.2.1.getD 0)) h0
  let S (x : ℝ) (i : τ) := splitPrimes (s.image (·.2.1.getD 0)) h (exp (-(2 * h)) / x * τ.N i)
  have mem {x i p} (m : p ∈ S x i) : p ≤ exp (-h) / x * τ.N i ∧ p.Prime ∧ exp (-(2 * h)) / x * τ.N i < p :=
    have m := mem_splitPrimes.1 m; ⟨m.1.trans_eq (by rw [← mul_assoc, ← mul_div_assoc, ← exp_add]; ring_nf), m.2.1, m.2.2.1⟩
  have lim := tendsto_id.const_div_atTop (exp (-h))
  refine ⟨fun x i => ∏ p ∈ S x i, p ^ ⌊c * x⌋₊, c / 2 * (ρ * exp (-(2 * h))), by positivity, fun x pos => ?_, ?_⟩
  · refine (lim.eventually_le_const (u := exp (-(2 * h)) / x) (by positivity)).mono fun y l i => .prod_left fun p a => .prod_right fun q b =>
      ((Nat.coprime_primes (mem a).2.1 (mem b).2.1).2 (Nat.cast_lt.1 (((mem b).1.trans ?_).trans_lt (mem a).2.2)).ne').pow ..
    exact mul_le_mul_of_nonneg_right l (by simp)
  have fits ξ : ∀ᶠ x in atTop, 1 ≤ η * (exp ξ * x) ∧ exp (-h) * (⌈exp ξ * x⌉₊ / x) < exp ξ :=
    (((tendsto_id.const_mul_atTop (exp_pos ξ)).const_mul_atTop small.1).eventually_ge_atTop 1).and
      (((tendsto_nat_ceil_mul_div_atTop (exp_pos ξ).le).const_mul _).eventually_lt_const (by simpa [exp_pos]))
  filter_upwards [eventually_gt_atTop 0, lim.eventually_le_const (inv_pos.2 two_pos), (tendsto_nat_floor_mul_div_atTop c0.le).eventually_const_le (half_lt_self c0),
    (s.image Prod.fst).eventually_all.2 fun ξ _ => fits ξ] with x pos half deep fits
  have t0 : 0 < exp (-(2 * h)) / x := by positivity
  obtain ⟨b, giant, size⟩ := exists_giant (S := S x) t0 ⌊c * x⌋₊ (by positivity) fun _ _ => mem
  have : ρ * (exp (-(2 * h)) / x) ≤ b := ge_of_tendsto size <| (((Width.N τ).tendsto_cast.const_mul_atTop t0).eventually dense).mono fun i l =>
    (le_div_iff₀ (mod_cast τ.N_pos i)).2 ((mul_assoc ..).trans_le l)
  refine ⟨⟨_, by grw [← this, deep]; exact le_of_eq (by ring), giant⟩, ⟨_, t0, ⌊c * x⌋₊, fun i => ?_⟩, fun ξ m => ?_⟩
  · rw [prod_pow]; refine pow_dvd_pow_of_dvd (prod_dvd_prod_of_subset _ _ _ fun p m => ?_) _
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨(Nat.floor_lt (by positivity)).2 (mem m).2.2, Nat.le_floor ((mem m).1.trans (mul_le_mul_of_nonneg_right half (by simp)))⟩, (mem m).2.1⟩
  have e := small.1
  have large : 1 ≤ η * ⌈exp ξ * x⌉₊ := by grw [← Nat.le_ceil, ← (fits ξ m).1]
  refine ⟨large, fun {M} _ F scale d _ k ks => congruent_packing F giant.1 (fun _ _ m => (mem m).2.1) d (Set.Ioo_subset_Icc_self small)
    (by grw [Nat.floor_le (by positivity), shallow ξ m, ← Nat.le_ceil, mul_assoc]) large ?_ k
    fun j y e i p m => (mem_splitPrimes.1 m).2.2.2 y (mem_image.2 ⟨_, ks j, by simp [Option.mem_def.1 e]⟩)⟩
  have r := scale ▸ M.ratio_scale
  filter_upwards [r.eventually_const_le (fits ξ m).2, (r.const_mul (1 - η)).eventually_le_const (mul_lt_mul_of_pos_right wide (exp_pos ξ))] with i a b p m
  rw [le_div_iff₀ (Width.cast_pos _ i), Width.N_val] at a; rw [← mul_div_assoc, div_le_iff₀ (Width.cast_pos _ i), Width.N_val] at b
  constructor
  · grw [b, ← (mem m).2.2, ← Nat.le_ceil]; exact le_of_eq (by field_simp)
  · rify; grw [← a, (mem m).1]; exact le_of_eq (by ring)

theorem Alike.lines {Ω : Lin} [Tensor Ω] {μ : Type} {A B : Site → μ → Ω.Sub Unit} (l : α → Site) (m : α → μ)
    (h : ∀ k, Alike ε (fun a : {a // l a = k} => A k (m a)) (B k <| m ·)) (K) : dist (meet l (fun a => A (l a) (m a)) K) (meet l (fun a => B (l a) (m a)) K) ≤ Nat.card α * ε :=
  Alike.legs (fun k => by convert h k <;> grind) K

theorem Alike.meet_eq {Ω : Lin} [Tensor Ω] {μ : Type} {A B : Site → μ → Ω.Sub Unit} (h : ∀ k, Alike 0 (A k) (B k)) (l : α → Site) (m : α → μ) (K) :
    meet l (fun a => A (l a) (m a)) K = meet l (fun a => B (l a) (m a)) K := by simpa using Alike.lines l m (fun k => (h k).comp _) K

theorem exists_range_eq [Large L] {K : L.Sub α} (k : Neutral K) : ∃ e : L.Map α α, Neutral e.graph ∧ e.range = K := by
  obtain ⟨C, n, h⟩ := (rich (le_refl (constants L))).exists_isCompl (X := K) (Nullstellensatz.Constants.le_baseConstantPart (k := constants L) k)
  have g := Lin.Map.graph_ofGraph (K.comap .snd ⊓ C.comap (.fst - .snd))
    (top_unique fun x _ => by obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 (h.sup_eq_top.ge (Lin.Sub.mem_top (x := x))); exact Lin.Sub.mem_map_fst.2 ⟨a, by simpa [Lin.Sub.Rel, -Pi.add_apply, p]⟩)
    (bot_unique fun x m => (show K ⊓ C ≤ ⊥ from h.inf_eq_bot.le) (by simpa [← Pi.zero_def] using m))
  refine ⟨_, g ▸ Neutral.inf (Neutral.comap k) (Neutral.comap n), ?_⟩
  ext x; rw [Lin.Map.range, Lin.Map.image, g, Lin.Sub.mem_relImage]
  exact ⟨by simp +contextual [Lin.Sub.Rel], fun m => ⟨x, by simpa [Lin.Sub.Rel]⟩⟩

theorem eventually_meet_le [Large L] (l : α → Site) (ξ : Site → ℝ) (m : α → Mark) {K : L.Sub α} (k : Neutral K) (pos : 0 < ε) :
    ∀ᶠ x in atTop, meet l (fun a => finiteLine W ⌈exp (ξ (l a)) * x⌉₊ (m a)) K ≤ meet l (fun a => line W (ξ (l a)) (m a)) K + ε := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨η, η0, η1, small⟩ := ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => #(univ.image l) * (Nat.card α * η) + Nat.card α * (2 * η))
    (g := fun _ => ε / 2) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  choose M _ scale dvd using fun j => exists_width τ (exp_pos (ξ j))
  choose F sites _ using fun j : Site => exists_along_frame (anyFrame W (M j)) (part j)
  obtain ⟨e, const, on, range⟩ : ∃ e : L.Map α α, Neutral e.graph ∧ On (.range (part none)) e.graph ∧ e.range = base K := by
    obtain ⟨e, n, rfl⟩ := exists_range_eq k
    exact ⟨base.onMap e, by rw [← Hom.map_graph]; exact ⟨(along_mem (N := constants L)).2 n, on_along, by simp [Hom.map_image]⟩⟩
  have rank (a : α → L.Map Unit Unit) (o : ∀ j, On (F (l j)).sites (a j).graph) : rk (diag a * e).range = rk K - meet l (a · |>.ker) K := by
    rw [meet_eq_along (fun k => k.elim (part none) fun _ => .refl _) (fun k => k.elim .univ fun k => .range (part k))
      (by rintro (_ | i) (_ | j) n <;> simpa using disjoint_part n) (fun j => On.mono (Class.HasMap.preimage (o j) (Class.bot _)) (sites _)) (by simp)]
    have := (diag a).rk_exact (base K)
    rw [show (diag a).ker = Sheaf.box (a · |>.ker) by ext; simp [funext_iff, diag_apply, Unique.forall_iff], Emb.rk_eq, inf_comm] at this
    simp [Lin.Map.mul_eq_comp, range, ← this]
  let a j := project (F (l j)) (enlargeStep η (m j))
  have adm j := step_eq_check (F (l j)) (m j).1 (Width.ratio_len _ (enlargeStep_nonneg η0.le (m j)))
  obtain ⟨C, bound⟩ := liouville (f := diag a * e) ((Tame.diag fun j => .act _ (adm j).1).mul (.of_neutral const))
  obtain ⟨μ, β, β0, coprime, late⟩ := exists_moduli W (univ.image fun j => (ξ (l j), m j)) ⟨η0, η1⟩
  by_contra! often
  replace often : ∃ᶠ x in atTop, 0 < x ∧ ∃ b ≥ β, EventuallyCoprime (μ x) b ∧ RankMod W (μ x) (diag a * e) (rk (diag a * e).range - ε / 2) := often.mp <| by
    filter_upwards [late, eventually_gt_atTop 0] with x ⟨⟨b, large, giant⟩, _, cong⟩ x0 bad
    have n0 j : 0 < ⌈exp (ξ j) * x⌉₊ := by positivity
    let a' j := packing (F (l j)) (dvd _ _ (n0 (l j))) (matrixOf _ (check (m j).1 ⌈clamp (m j).2 * ⌈exp (ξ (l j)) * x⌉₊⌉₊))
    have key (s) (le : s ⊆ univ.image l) : RankMod W (μ x) (diag (fun j => if l j ∈ s then a j else a' j) * e) (#s * (Nat.card α * η) + rk (diag a' * e).range) := by
      induction s using Finset.induction with
      | empty => exact ⟨0, .zero, by simp⟩
      | insert i s n ih =>
        obtain ⟨mem, le⟩ := insert_subset_iff.1 le
        rw [card_insert_of_notMem n, Nat.cast_succ, add_comm _ (1 : ℝ), one_add_mul, add_assoc]
        refine Congruent.rankMod (T := (F i).sites) (P := (l · = i)) ?_ giant.adm (fun j => ?_) (.of_neutral const)
          (On.compl on ((disjoint_part (by simp)).mono_left (sites i))) (fun j ne => ⟨by simp [ne], ?_⟩) (ih le)
        · convert (cong (ξ i) (by obtain ⟨j, -, rfl⟩ := mem_image.1 mem; simp)).2 (F i) (scale i) (dvd _ _ (n0 i)) (fun j : {j // l j = i} => m j) (fun j => mem_image.2 ⟨j, by simp [j.2]⟩) using 2 with j j <;>
            obtain ⟨j, rfl⟩ := j <;> simp [n, a, a']
        · split; exacts [.act _ (adm j).1, .of_neutral (neutral_packing ..)]
        refine On.compl ?_ ((disjoint_part (by simpa using Ne.symm ne)).mono (sites i) (sites (l j)))
        split; exacts [Frame.on_act _ (adm j).1, on_packing ..]
    obtain ⟨c, t, le⟩ := key _ le_rfl
    simp only [mem_image_of_mem l (mem_univ _), ↓reduceIte] at le
    refine ⟨x0, b, large, giant, c, t, le.trans ?_⟩
    have near : meet l (a · |>.ker) K ≤ _ := meet_le_add fun j => (excess_le_dist₂ ..).trans ((congrArg (dist · _) (adm j).2).ge.trans (dist_enlargeStep (F (l j)) η0.le (m j)))
    rw [rank a' fun _ => on_packing .., rank a fun j => Frame.on_act _ (adm j).1,
      show meet l (a' · |>.ker) K = _ from Alike.meet_eq (fun j => alike_finiteLine (F j) (n0 j) (dvd _ _ (n0 j))) l m K]
    linarith [Alike.meet_eq (fun j => alike_line (F j) (scale j)) l m K]
  have : Std.Symm fun x y => ∀ i, (μ x i).Coprime (μ y i) := ⟨fun _ _ h i => (h i).symm⟩
  obtain ⟨x, h, apart⟩ := exists_seq_of_forall_finset_exists' _ (fun x y => ∀ i, (μ x i).Coprime (μ y i)) fun s h =>
    (often.and_eventually (s.eventually_all.2 fun x m => coprime x (And.left (h x m)))).exists
  choose _ b large h using h
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos β0 (half_pos pos)) C
  have := bound (Finset.range n) (μ <| x ·) b _ (fun j _ => h j) fun _ _ _ _ n => .of_forall (apart n)
  grw [sub_sub_cancel, ← sum_le_sum fun j _ => large j] at this
  simp at this big; linarith

variable [Sheaves L] [Places L] {v : L.Place}

theorem admissible_primeIntervalProduct : Adm fun i : τ => (primeIntervalProduct a b i : Qbar) := by
  refine (Adm.int (n := (primeIntervalProduct a b ·)) (C := log 4 * |b|) (.of_forall fun i => ?_)).congr (by simp)
  have : primeIntervalProduct a b i ≤ 4 ^ ⌊b * τ.N i⌋₊ := (Nat.le_of_dvd (primorial_pos _) (prod_dvd_prod_of_subset _ _ _ (by grind))).trans (primorial_le_four_pow _)
  grw [Int.cast_natCast, Nat.abs_cast, this, mul_assoc, exp_mul, exp_log four_pos, Nat.cast_pow, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by simp) ((Nat.floor_le (a := |b| * τ.N i) (by positivity)).trans' (by grw [← le_abs_self]))

def Between (v : L.Place) (a b : ℝ) : Prop := HasValue (val v) (num W (primeIntervalProduct a b ·)) 0

variable {W}

theorem Remote.of_dvd (r : Remote W v) {m n : τ → ℕ} (h : HasValue (val v) (num W (m ·)) 0) (a : Adm fun i => (m i : Qbar)) (b : Adm fun i => (n i : Qbar))
    (pos : ∀ i, 0 < m i) {l} (d : ∀ i, m i ∣ n i ^ l) : HasValue (val v) (num W (n ·)) 0 := by
  have pow (l : ℕ) : Adm fun i => (n i : Qbar) ^ l := l.rec (by simpa using Adm.const 1) fun _ h => by simpa only [pow_succ] using h.mul b
  have := (r.zero_mul a (adm_div (pow (l + 1)) pos (.of_forall fun i _ _ _ => by
    rw [← Nat.cast_pow, ← Nat.cast_div_charZero (pow_succ (n i) l ▸ (d i).mul_right _)]; exact natCast_mem ..))).2 (.inl h)
  simp only [mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := Qbar)).2 (pos _).ne')] at this
  clear d; induction l with
  | zero => simpa using this
  | succ l ih => exact ((r.zero_mul (pow (l + 1)) b).1 (by simpa only [← pow_succ])).elim ih id

theorem Between.mono (h : Between W v a b) (r : Remote W v) (k : c ≤ a) (l : b ≤ d) : Between W v c d :=
  r.of_dvd (l := 1) h admissible_primeIntervalProduct admissible_primeIntervalProduct (fun _ => prod_pos fun _ m => (mem_filter.1 m).2.pos) fun i => by rw [pow_one]; apply prod_dvd_prod_of_subset; gcongr

theorem Between.exists_ratio (h : Between W v a b) (r : Remote W v) : ∃ t ∈ Set.Icc a b, ∀ δ > 0, Between W v (t - δ) (t + δ) := by
  have le : b ∈ upperBounds {c | Between W v c b} := fun c h => le_of_not_ge fun l => by
    have (i : τ) : primeIntervalProduct c b i = 1 := by rw [primeIntervalProduct, Ioc_eq_empty_of_le (by gcongr)]; rfl
    simp only [Set.mem_ofPred, Between, this, Nat.cast_one, num_one] at h
    simpa using congr(rk (Lin.Map.range $(h.unique .one)))
  refine ⟨_, ⟨le_csSup ⟨b, le⟩ h, csSup_le ⟨a, h⟩ le⟩, fun δ pos => ?_⟩
  obtain ⟨c, h, l⟩ := exists_lt_of_lt_csSup (s := {c | Between W v c b}) ⟨a, h⟩ (sub_lt_self _ pos)
  have not : ¬Between W v _ b := notMem_of_csSup_lt (s := {c | Between W v c b}) (lt_add_of_pos_right _ pos) ⟨b, le⟩
  refine Between.mono (((r.zero_mul admissible_primeIntervalProduct admissible_primeIntervalProduct).1 ?_).resolve_right not) r l.le le_rfl
  simp only [← Nat.cast_mul]
  refine r.of_dvd (l := 1) h admissible_primeIntervalProduct (by simpa using admissible_primeIntervalProduct.mul admissible_primeIntervalProduct) (fun _ => prod_pos fun _ m => (mem_filter.1 m).2.pos) fun i => ?_
  unfold primeIntervalProduct; rw [pow_one, ← prod_union_inter]; exact (prod_dvd_prod_of_subset _ _ _ (by grind)).mul_right _

variable (W)

theorem alike_value {M : Width τ} [M.Linear] (F : Frame W M) {n : ℕ} {ξ μ} (m : α → Mark) (scale : M.scale = exp ξ) (d) (z : 0 ≤ η) (big : 1 ≤ η * n) (remote : Remote W v)
    (cong : Congruent W μ η F.sites (fun j => project F (enlargeStep η (m j))) fun j => packing F d (matrixOf n (check (m j).1 ⌈clamp (m j).2 * n⌉₊)))
    (zero : HasValue (val v) (num W (μ ·)) 0) : Alike (7 * η) (fun j => val v (packed (packing F d) (m j))) fun j => val v (line W ξ (m j)) := by
  have n0 : (0 : ℝ) < n := by nlinarith
  have h (m : Mark) := step_eq_check F (enlargeStep η m).1 (M.ratio_len (enlargeStep_nonneg z m))
  have near m : dist (project F (enlargeStep η m)).ker (step F.toActs m) ≤ 2 * η := by rw [project, ← (h m).2]; exact dist_enlargeStep F z m
  have := cong.alike (r := 3 * η) remote zero (fun a => ⟨.act _ (h _).1, project_mul _ (enlargeStep_nonneg z _)⟩) (fun _ => .of_neutral (neutral_packing ..)) fun a => by
    rw [← packed.eq_1 (packing F d) (m a), rk_packed F (Nat.cast_pos.1 n0)]
    have round := dist_step F (m a).1 (s := clamp (m a).2) (t := ⌈clamp (m a).2 * n⌉₊ / n)
    rw [step_clamp_eq_step, abs_of_nonpos (sub_nonpos.2 ((le_div_iff₀ n0).2 (Nat.le_ceil _)))] at round
    have : ⌈clamp (m a).2 * n⌉₊ / n ≤ clamp (m a).2 + η := (div_le_iff₀ n0).2 (by linarith [Nat.ceil_lt_add_one (mul_nonneg (clamp_mem (m a).2).1 n0.le)])
    linarith [(abs_le.1 ((abs_rk_sub_le _ _).trans ((dist_triangle _ _ _).trans (add_le_add (near (m a)) round)))).2]
  have last := (alike_line_point F (point v) (exact_val v) scale).comp m
  simp only [point_apply] at last
  exact ((this.trans (.of_dist fun a => ((val v).dist_le _ _).trans (near (m a)))).trans last).mono (by linarith)

theorem eventually_place (s : Finset (ℝ × Mark)) (pos : 0 < ε) : ∀ᶠ x in atTop, ∃ v, Remote W v ∧ (∃ t > 0, Between W v t 2⁻¹) ∧
    ∀ ⦃α : Type⦄ [Finite α] (l : α → Site) (ξ : Site → ℝ) (m : α → Mark) ⦃K⦄, Neutral K → (∀ a, (ξ (l a), m a) ∈ s) →
      dist (meet l (fun a => finiteLine W ⌈exp (ξ (l a)) * x⌉₊ (m a)) K) (meet l (fun a => val v (line W (ξ (l a)) (m a))) (val v K)) ≤ Nat.card α * ε := by
  obtain ⟨η, η0, η1, small⟩ := ((eventually_lt_nhds one_pos).and (eventually_lt_nhds (div_pos pos (show 0 < 7 by simp)))).exists_gt
  obtain ⟨μ, β, β0, -, late⟩ := exists_moduli W s ⟨η0, η1⟩
  filter_upwards [late, eventually_gt_atTop 0] with x ⟨⟨b, large, giant⟩, ⟨t, t0, _, d⟩, cong⟩ x0
  obtain ⟨v, remote, zero⟩ := giant.exists_place (W := W) (β0.trans_le large)
  refine ⟨v, remote, ⟨t, t0, remote.of_dvd zero giant.adm admissible_primeIntervalProduct giant.pos d⟩, fun α _ l ξ m K k mem => ?_⟩
  choose M _ scale dvd using fun j => exists_width τ (exp_pos (ξ j))
  have n0 j : 0 < ⌈exp (ξ j) * x⌉₊ := by positivity
  let F j := anyFrame W (M j)
  let B j := packed (packing (F j) (dvd j _ (n0 j)))
  have const : Neutral (Sheaf.box fun a => leg (l a) (B (l a) (m a))) :=
    box_mem fun _ => (along_mem (N := constants L)).2 (Class.HasMap.preimage (neutral_packing ..) (Class.bot _))
  rw [← Alike.meet_eq (fun j => alike_finiteLine (F j) (n0 j) (dvd j _ (n0 j))), meet, ← (val v).rk_eq, val_inf v const ((along_mem (N := constants L)).2 k)]
  have e := meet_point (l := l) (A := fun a => B (l a) (m a)) (K := K) (point v)
  simp only [point_apply] at e; rw [← e]
  refine Alike.lines (A := fun j m => val v (B j m)) (B := fun j m => val v (line W (ξ j) m)) l m (fun j => ?_) _
  obtain _ | ⟨⟨a, e⟩⟩ := isEmpty_or_nonempty {a // l a = j}
  · exact .of_dist isEmptyElim
  obtain ⟨big, cong⟩ := cong (ξ j) (mem_image.2 ⟨_, mem a, by rw [e]⟩)
  exact (alike_value W (F j) _ (scale j) _ η0.le big remote (cong (F j) (scale j) (dvd j _ (n0 j)) (fun a : {a // l a = j} => m a) fun ⟨a, e⟩ => e ▸ mem a) zero).mono (by linarith)

theorem tendsto_finiteLine [Large L] (l : α → Site) (ξ : Site → ℝ) (m : α → Mark) {K : L.Sub α} (k : Neutral K) :
    Tendsto (fun x => meet l (fun a => finiteLine W ⌈exp (ξ (l a)) * x⌉₊ (m a)) K) atTop (𝓝 (meet l (fun a => line W (ξ (l a)) (m a)) K)) := by
  refine tendsto_order.2 ⟨fun t p => ?_, fun t p => (eventually_meet_le W l ξ m k (half_pos (sub_pos.2 p))).mono fun _ _ => by linarith⟩
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 p) (Nat.card α)
  filter_upwards [eventually_place W (Set.finite_range fun a => (ξ (l a), m a)).toFinset pos] with x ⟨v, _, _, h⟩
  linarith! [(abs_le.1 (h l ξ m k (by simp [-Prod.mk.injEq]))).1, meet_le_point (l := l) (A := fun a => line W (ξ (l a)) (m a)) (K := K) (point v)]

end GaussianVarieties.Pascal
