import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Free Finset
open Grand.Limit (Divisors)
open Products.Lat (Divides conv)
open scoped ENNReal
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c u v : Deg H} {M : Y.Mod H} {ε : ℝ} {s : Y.Ring} {m n : ℕ}
local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Tests Tests.Sec in
theorem exists_system [Fintype ι] {R} {D : ι → P → ℝ} (c : ∀ j, Cvx (D j)) (r : Cvx R) (big : 0 < X.vol R) (p : 0 ≤ ε) {g : ι → Y.Ring}
    (l : Rk ((Free.Γ Y R).map (Free.op Y s)) (⨆ j, (Free.Γ Y (D j)).map (Free.op Y (g j))) ≤ .ofReal (X.vol R * ε)) :
    ∃ τ ∈ Y.all.sec R, ∃ b : ι → Y.Ring, (∀ j, b j ∈ Y.all.sec (D j)) ∧ 1 - ε ≤ ‖Y.fn τ‖ ∧ s * τ = ∑ j, g j * b j := by
  have stage {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] (X : Variety K E d) (N) (Q : ι → _) (s) (g : ι → X.Lim) : ∃ τ ∈ X.𝒜 N, ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (Q j)) ∧
      s * τ = ∑ j, g j * b j ∧ .ofReal (X.vol N * (1 - ‖τ‖)) ≤ Rk ((X.Γ N).map (X.act s)) (⨆ j, (X.Γ (Q j)).map (X.act (g j))) := by
    classical
    obtain ⟨b, q, m, e, r, z⟩ := Sec.exists_greatest (X := X) (fun (_ : Unit) (o : Option ι) => o.elim (-s) g) (·.elim N Q) none
    refine ⟨_, m none, _, (m <| some ·), by simpa [neg_add_eq_zero] using e (), ?_⟩
    have k := Sheaf.Ring.Rk_ker_le X q N
    rw [r, sub_sub_cancel] at k
    grw [mul_one_sub, ENNReal.ofReal_sub _ (mul_nonneg (by simp) (norm_nonneg _)), tsub_le_iff_right, ← k, ← X.Rk_Γ, Rk.triangle _ (X.Γ N ⊓ (X.act q).ker), Rk.map_left,
      ← Rk.self_inf _ (.comap ..)]
    gcongr Rk _ ?_ + _
    rintro ξ ⟨m, k : X.act s ξ ∈ ⨆ j, (X.Γ (Q j)).map (X.act (g j))⟩
    simp only [Submodule.mem_iSup_iff_exists_finsupp, Finsupp.sum_fintype, implies_true] at k
    obtain ⟨w, n, e⟩ := k
    choose η n k using n
    exact ⟨m, z (·.elim ξ η) (Option.rec m n) fun _ => by simpa [neg_add_eq_zero, ← k] using e.symm⟩
  choose Q q using fun j => X.exists_near (c j)
  obtain ⟨N, n⟩ := X.exists_near r
  choose τ mτ b mb e k using fun i => stage (Y.variety i) (N i) (Q · i) (s i) (g · i)
  refine ⟨τ, (Tower.mem_sec (T := Y.tower) n).2 (.of_mem mτ), fun j i => b i j, fun j => (Tower.mem_sec (T := Y.tower) (q j)).2 (.of_mem (mb · j)), ?_,
    funext fun i => (e i).trans (Finset.sum_apply i _ fun j => g j * (b · j)).symm⟩
  have lim {ι : Type} [Fintype ι] {D : ι → P → ℝ} {Q : ι → _} (q : ∀ j : ι, X.Near (D j) (Q j)) (g : ι → Y.Ring) :
      ⨆ j, (Free.Γ Y (D j)).map (Free.op Y (g j)) = ModuleUltraproduct.lim fun n => ⨆ j, ((Y.tower.X n).Γ (Q j n)).map ((Y.tower.X n).act (g j n)) := by
    simp only [Free.Γ, fun j => Tower.Γ_eq (T := Y.tower) (q j)]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, fun n => Submodule.mem_iSup_of_mem j ⟨_, m n, rfl⟩, rfl⟩
    rintro _ ⟨y, m, rfl⟩
    simp only [Submodule.mem_iSup_iff_exists_finsupp, Finsupp.sum_fintype, implies_true] at m
    choose w m e using m
    choose x m k using m
    rw [← funext e, ← Finset.sum_fn, map_sum]
    exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨_, (m · j), rfl⟩, congrArg (ModuleUltraproduct.mk _) (funext (k · j))⟩
  have one := lim (fun _ : Unit => n) fun _ => s
  simp only [ciSup_unique] at one
  rw [one, lim q] at l
  obtain ⟨B, lt⟩ := exists_nat_gt (X.vol R)
  have := (le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal ((Y.tower.tendsto n).mul ((UltraPower.tendsto_rank (F := UltraPower Y.F late) late τ).const_sub 1)))
    (ModuleUltraproduct.tendsto_Rk (k := B) (X := fun n => ((Y.tower.X n).Γ (N n)).map ((Y.tower.X n).act (s n)))
      (Y := fun n => ⨆ j, ((Y.tower.X n).Γ (Q j n)).map ((Y.tower.X n).act (g j n))) (fun n => ((Y.tower.X n).fg_Γ _).map _) (((Y.tower.tendsto n).eventually_le_const lt).mono
        fun n l => (Rk.map_bot ..).trans_le ((Sheaf.Ring.Rk_le_vol _ le_rfl _).trans (ENNReal.ofReal_le_natCast.2 l)))).2 k).trans l
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  exact sub_le_comm.1 (le_of_mul_le_mul_left this big)

variable (M a b n) in
def Reach : Prop := ∃ t : Finset Y.Ring, #t ≤ n ∧ (∀ s ∈ t, s ∈ Y.all.sec ↑(b - a)) ∧ ⊤ ≤ t.sup fun s => (mul M a b s).hom.range

theorem range_le {t : Finset Y.Ring} {W} (mem : ∀ s ∈ t, s ∈ Y.all.sec ↑(b - a)) (onto : ⊤ ≤ t.sup fun s => (mul M a b s).hom.range) (m : s ∈ Y.all.sec ↑(c - b))
    (l : ∀ x ∈ t, (mul M a c (s * x)).hom.range ≤ W) : (mul M b c s).hom.range ≤ W := by
  rw [← Submodule.map_top, Submodule.map_le_iff_le_comap]
  exact onto.trans (Finset.sup_le fun x k _ ⟨v, e⟩ => l x k ⟨v, e ▸ (mul_mul (mem x k) m v).symm⟩)

theorem Reach.trans : Reach a b M m → Reach b c M n → Reach a c M (n * m) := fun ⟨t, x, mem, onto⟩ ⟨r, y, k, top⟩ => by
  classical
  exact ⟨image₂ (· * ·) r t, (card_image₂_le ..).trans (Nat.mul_le_mul y x), forall_mem_image₂.2 fun _ i _ j => Y.all.mul_mem_sub (mem _ j) (k _ i),
    top.trans (Finset.sup_le fun s i => range_le mem onto (k s i) fun _ j => le_sup (f := fun s => (mul M a c s).hom.range) (mem_image₂_of_mem i j))⟩

theorem Reach.dim_le (fin : RamanujanBound.elen (M.obj a) ≠ ∞) : Reach a b M n → dim M b ≤ n * dim M a := fun ⟨t, x, _, onto⟩ =>
  (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) fin) ((Rk.mono_left onto).trans ((Rk.finsetSup_le ..).trans ((sum_le_card_nsmul _ _ (RamanujanBound.elen (M.obj a))
    fun _ _ => (Rk.range_left ..).trans_le (Rk.anti_right bot_le)).trans (by rw [nsmul_eq_mul]; gcongr))))).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl)

variable (Y u) in
def IsPencil : Prop := Cvx u.1 ∧ ∃ (x : _) (δ : Deg H), Divides Y ![1, x] u δ

theorem IsPencil.reach (h : IsPencil Y u) (reg : IsRegular M) (c : Cvx (a - u).1) (k : ℕ) : Reach a (a + k • u) M (k + 1) := by
  classical
  obtain ⟨cu, x, δ, div⟩ := h
  have step (j) (k : ℕ) : (![1, x] j).1 ∈ Y.all.sec ↑(a + (k + 1) • u - (a + k • u)) := by rw [show a + (k + 1) • u - _ = u by module]; exact div.mem j
  refine ⟨(range (k + 1)).image (x.1 ^ ·), card_image_le.trans (card_range _).le, ?_⟩
  induction k with
  | zero =>
    rw [zero_smul, add_zero]
    exact ⟨by simpa using Y.all.one_mem_sub a, fun v _ => by simpa using ⟨v, by rw [Model.Over.mul, sub_self, show Y.all.of (0 : Deg H) 1 = 1 from Tests.Filtration.of_one ..]; simp⟩⟩
  | succ k ih =>
    have le {i} (l : i ≤ k + 1) := le_sup (f := fun s => (mul M a (a + (k + 1) • u) s).hom.range) (mem_image_of_mem (x.1 ^ ·) (mem_range_succ_iff.2 l))
    have mem {i} (l : i ≤ k) := ih.1 _ (mem_image_of_mem _ (mem_range_succ_iff.2 l))
    have onto : ⨆ j, (mul M (a + k • u) (a + (k + 1) • u) (![1, x] j).1).hom.range = ⊤ := by
      simp only [Over.mul]; rw [show a + (k + 1) • u - _ = u by module]; exact div.spans reg (conv (c.add ((convex P).Convex.nsmul_mem cu k)) (by ext; simp; ring)) cu (by module)
    refine ⟨forall_mem_image.2 fun i m => ?_, onto.ge.trans (iSup_le fun j => range_le ih.1 ih.2 (step j k) (forall_mem_image.2 fun i m => ?_))⟩ <;> rw [mem_range] at m
    · obtain _ | i := i
      exacts [one_mul (x.1 ^ 0) ▸ Y.all.mul_mem_sub (mem k.zero_le) (step 0 k), pow_succ' x.1 i ▸ Y.all.mul_mem_sub (mem (by omega)) (step 1 k)]
    fin_cases j; exacts [by simpa using le (i := i) (by omega), by simpa [pow_succ'] using le (i := i + 1) m]

theorem IsPencil.reach_sq (h : IsPencil Y u) (k : IsPencil Y v) (reg : IsRegular M) (c : Cvx (a - (u + v)).1) (n : ℕ) : Reach a (a + n • (u + v)) M ((n + 1) ^ 2) := by
  rw [smul_add, ← add_assoc, sq]
  exact (h.reach reg (conv (c.add k.1) (by ext; simp; ring)) n).trans (k.reach reg (conv ((c.add h.1).add ((convex P).Convex.nsmul_mem h.1 n)) (by ext; simp; ring)) n)

theorem coker_eq (fin : RamanujanBound.elen (M.obj b) ≠ ∞) : Rk ⊤ (mul M a b s).hom.range = .ofReal (dim M b - Model.reach M a b s) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (Rk.anti_right bot_le))).symm.trans (congrArg _ (eq_sub_of_add_eq (Rk.real_add_of_le le_top bot_le fin)))

set_option maxHeartbeats 800000 in
theorem Reach.coker_le {E : Y.Sheaf H} {r D F : Deg H} {ω k : ℝ} (h : Reach (a + r) (a + F) E.M n) (cr : Cvx r.1) (cD : Cvx D.1) (cF : Cvx F.1) (big : 0 < X.vol r) (pos : 0 < ε)
    (k0 : 0 ≤ k) (ω0 : 0 ≤ ω) (thin : |dim E.M a - dim E.M (a + r)| ≤ ω ∧ Kernels E.M a r ω) (m : s ∈ Y.all.sec ↑(F - D)) (unit : IsUnit s)
    (vol : X.vol F - X.vol D ≤ k * (X.vol r * ε)) : Rk ⊤ (mul E.M (a + D) (a + F) s).hom.range ≤ .ofReal (k * dim E.M (a + r) + n * (2 * ω + dim E.M a * ε)) := by
  classical
  obtain ⟨t, few, mem, onto⟩ := h
  let W (x) := (Free.Γ Y r).map (Free.op Y x)
  have inside {x} (i : x ∈ t) : W x ≤ Free.Γ Y F := by simpa using map_Γ_le (mem x i) r
  obtain ⟨J, good, max⟩ := exists_max_image {J ∈ t.powerset | #J * .ofReal (X.vol r * ε) + Rk (Free.Γ Y F) (J.sup W ⊔ (Free.Γ Y D).map (Free.op Y s)) ≤ .ofReal (k * (X.vol r * ε))} card
    ⟨∅, mem_filter.2 ⟨by simp, by
      have := Rk.add_of_le (show _ ≤ Free.Γ Y F by simpa using map_Γ_le m D) bot_le
      rw [Rk.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map (Free.op Y))).1, Rk_Γ Y cD, Rk_Γ Y cF] at this
      grw [← vol, ENNReal.ofReal_sub _ (vol_nonneg X cD), ← this]; simp⟩⟩
  rw [mem_filter, mem_powerset] at good
  have near {x} (i : x ∈ t) : Rk (W x) (J.sup W ⊔ (Free.Γ Y D).map (Free.op Y s)) ≤ .ofReal (X.vol r * ε) := not_lt.1 fun l => by
    have new : x ∉ J := fun m => l.ne_bot (Rk.eq_zero (le_sup_of_le_left (le_sup m)))
    refine (max (insert x J) (mem_filter.2 ⟨mem_powerset.2 (insert_subset i good.1), le_trans ?_ good.2⟩)).not_gt (by simp [new])
    grw [card_insert_of_notMem new, sup_insert, sup_assoc, Nat.cast_succ, add_one_mul (#J : ℝ≥0∞), add_assoc,
      ← Rk.add_of_le (sup_le (inside i) (sup_le (Finset.sup_le fun _ m => inside (good.1 m)) (show (Free.Γ Y D).map (Free.op Y s) ≤ _ by simpa using map_Γ_le m D))) le_sup_right,
      Rk.sup_self, ← l, add_comm (ENNReal.ofReal _)]
  let Z := J.sup (fun x => (mul E.M (a + r) (a + F) x).hom.range) ⊔ (mul E.M (a + D) (a + F) s).hom.range
  have each (x) (i : x ∈ t) : Rk (mul E.M (a + r) (a + F) x).hom.range Z ≤ .ofReal (2 * ω + dim E.M a * ε) := by
    obtain ⟨τ, mτ, b, mb, large, e⟩ := exists_system (s := x) (D := fun o : Option J => o.elim D fun _ => r) (g := (·.elim s Subtype.val)) (Option.rec cD fun _ => cr) cr big pos.le
      ((Rk.anti_right (sup_le (Finset.sup_le fun y m => le_iSup_of_le (some ⟨y, m⟩) le_rfl) (le_iSup_of_le none le_rfl))).trans (near i))
    refine (Rk.range_left ..).trans_le ((Rk.anti_right ?_).trans ((coker_eq (a := a) (s := τ) (E.finite _)).trans_le (ENNReal.ofReal_le_ofReal (by
      linarith only [(abs_le.1 thin.1).1, thin.2.le (E.plain.isOver a) cr mτ, mul_le_mul_of_nonneg_left large (dim_nonneg (M := E.M) (a := a))]))))
    rintro _ ⟨v, rfl⟩
    have ms : s ∈ Y.all.sec ↑(a + F - (a + D)) := by rwa [add_sub_add_left_eq_sub]
    refine Set.mem_of_eq_of_mem (s := Z) ((mul_mul (mem_step mτ a) (mem x i) v).trans (congrArg (mul E.M a (a + F) · v) e)) (sum_induction _
      (fun y => y ∈ Y.all.sec ↑(a + F - a) ∧ mul E.M a (a + F) y v ∈ Z) (fun _ _ p q => ⟨add_mem p.1 q.1, Set.mem_of_eq_of_mem congr($(mul_add_hom (M := E.M) p.1 q.1) v) (add_mem p.2 q.2)⟩)
      ⟨zero_mem _, Set.mem_of_eq_of_mem congr($(left_eq_add.1 (add_zero (0 : Y.Ring) ▸ mul_add_hom (M := E.M) (a := a) (b := a + F) (zero_mem _) (zero_mem _) :)) v) Z.zero_mem⟩ fun o _ => ?_).2
    obtain _ | y := o
    · exact ⟨Y.all.mul_mem_sub (mem_step (mb none) a) ms, Submodule.mem_sup_right ⟨_, mul_mul (mem_step (mb none) a) ms v⟩⟩
    have p := mem_step (u := r) (mb (some y)) a; have q := mem _ (good.1 y.2)
    exact ⟨Y.all.mul_mem_sub p q, Submodule.mem_sup_left (le_sup (f := fun x => (mul E.M (a + r) (a + F) x).hom.range) y.2 ⟨_, mul_mul p q v⟩)⟩
  have small : (#J : ℝ≥0∞) ≤ .ofReal k := (ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.ofReal_ne_top).1 (le_self_add.trans (good.2.trans_eq (ENNReal.ofReal_mul k0)))
  have := dim_nonneg (M := E.M) (a := a)
  rw [ENNReal.ofReal_add (mul_nonneg k0 dim_nonneg) (by positivity), ENNReal.ofReal_mul k0, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, add_comm (_ * _)]
  refine (Rk.triangle _ Z _).trans (add_le_add ((Rk.mono_left onto).trans ((Rk.finsetSup_le ..).trans ((sum_le_card_nsmul _ _ _ each).trans (by rw [nsmul_eq_mul]; gcongr))))
    ((Rk.sup_self ..).trans_le ((Rk.finsetSup_le ..).trans ((sum_le_card_nsmul _ _ (.ofReal (dim E.M (a + r))) fun _ _ =>
      (Rk.range_left ..).trans_le ((Rk.anti_right bot_le).trans (ENNReal.ofReal_toReal (E.finite _)).ge)).trans (by rw [nsmul_eq_mul]; gcongr)))))

variable [NeZero d] (hu : IsPencil Y u) (hv : IsPencil Y v) {E : Y.Sheaf H} (tidy : E.IsTidy (𝟙 E.M)) (big : X.IsBig H) (eff : 0 ≤ (u + v).1)
  (flat : IsPencil Y.flat u ∧ IsPencil Y.flat v)

include flat eff in
theorem vol_le_sq (c : Cvx b.1) (n : ℕ) : X.vol ↑(b + n • (u + v)) ≤ (n + 1) ^ 2 * X.vol ↑(b + (u + v)) := by
  have w : Cvx (u + v).1 := flat.1.1.add flat.2.1
  have k := (convex P).Convex.nsmul_mem w n
  obtain ⟨O, size⟩ : ∃ O : Y.flat.Sheaf H, ∀ a : Deg H, Cvx a.1 → dim O.M a = X.vol a := ⟨Free.sheaf Y one_pos H, fun _ c => (dim_module c).trans (one_mul _)⟩
  have l := (flat.1.reach_sq (a := b + (u + v)) flat.2 O.regular (by simpa using c) n).dim_le (O.finite _)
  rw [size _ ((c.add w).add k), size _ (c.add w)] at l
  exact (Free.vol_mono X (c.add k) ((c.add w).add k) (add_le_add (le_add_of_nonneg_right eff) le_rfl : b.1 + n • (u + v).1 ≤ _)).trans (l.trans_eq (by simp))

include hu hv tidy big eff flat in
theorem eventually_corank_mul_unit_le (c : Cvx (a - (u + v)).1) (pos : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ t > (0 : ℝ), ∀ θ ∈ Set.Ioo 0 t, ∀ n k : ℕ, k ≤ t * n →
    ∀ b c, b = a + δ • 𝐡 + n • (u + v) → c = b + θ • 𝐡 + k • (u + v) → ∀ s ∈ Y.all.sec ↑(c - b), IsUnit s → Rk ⊤ (mul E.M b c s).hom.range ≤ .ofReal (ε * (n + 1) ^ 2) := by
  have w : Cvx (u + v).1 := hu.1.add hv.1
  have cv {x : ℝ} (p : 0 < x) (n : ℕ) : Cvx (x • 𝐡 + n • (u + v)).1 := (big.smul p).1.add ((convex P).Convex.nsmul_mem w n)
  have m0 := dim_nonneg (M := E.M) (a := a)
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (show 0 < ε / 16 by positivity) (dim E.M a + ε / 16)
  obtain ⟨D, (p : 0 < D), near⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Prime.Yoneda.eventually_close (e := a) tidy (conv (c.add w) (by ext; simp)) (show 0 < ε / 16 by positivity))
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with δ ⟨δ0, lt⟩
  have vol : 0 < X.vol (δ • 𝐡).1 := (big.smul δ0).3
  obtain ⟨l, ⟨l0, l1⟩, small⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds ((show ContinuousAt (fun l : ℝ => ((1 + l) ^ d - 1) * X.vol ↑(δ • 𝐡 + (u + v))) 0 by
    fun_prop).eventually_le_const (u := η * (X.vol (δ • 𝐡).1 * η)) (by simp only [add_zero, one_pow, sub_self, zero_mul]; positivity)))).exists
  refine ⟨min l (l * δ), by positivity, fun θ ⟨θ0, low⟩ n k few b e eb ec s mem unit => ?_⟩
  replace low : θ ≤ l * δ := low.le.trans (min_le_right ..)
  replace few : k ≤ l * n := by grw [few, min_le_left]
  have y0 := add_pos δ0 θ0
  obtain rfl : e = a + ((δ + θ) • 𝐡 + (n + k) • (u + v)) := by rw [ec, eb]; module
  obtain rfl := eb.trans (add_assoc ..)
  have thin := near (a := δ + θ) ⟨y0, by nlinarith⟩ a _ (.inl rfl) rfl
  refine ((add_assoc a _ _ ▸ hu.reach_sq (a := a + (δ + θ) • 𝐡) hv E.regular (add_sub_right_comm a .. ▸ c.add (big.smul y0).1) (n + k)).coker_le (k := η * (n + 1) ^ 2)
    (big.smul y0).1 (cv δ0 n) (cv y0 _) (big.smul y0).3 η0 (by positivity) (by positivity) thin (by rwa [add_sub_add_left_eq_sub] at mem) unit ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have le : X.vol ↑((δ + θ) • 𝐡 + (n + k) • (u + v)) ≤ (1 + l) ^ d * X.vol ↑(δ • 𝐡 + n • (u + v)) := by
      rw [← Free.vol_smul X (cv δ0 n) (by positivity)]
      refine Free.vol_mono X (cv y0 _) (Divisors.smul_mem (by positivity) (cv δ0 n)) fun p => ?_
      change (δ + θ) * H.1 p + (n + k) • (u + v).1 p ≤ (1 + l) * (δ * H.1 p + n • (u + v).1 p)
      simp only [nsmul_eq_mul, Nat.cast_add]; linarith only [mul_le_mul_of_nonneg_right low (big.nonneg p), mul_le_mul_of_nonneg_right few (eff p)]
    have := mul_le_mul_of_nonneg_left (vol_le_sq eff flat (b := δ • 𝐡) (big.smul δ0).1 n) (sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right l0.le)))
    grw [le, ← show X.vol (δ • 𝐡).1 ≤ X.vol ((δ + θ) • 𝐡).1 from Free.vol_mono X (big.smul δ0).1 (big.smul y0).1 (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)]
    linarith only [this, mul_le_mul_of_nonneg_right small (sq_nonneg (n + 1 : ℝ))]
  push_cast
  grw [show dim E.M (a + (δ + θ) • 𝐡) ≤ dim E.M a + ε / 16 by linarith [(abs_le.1 thin.1).1], show (n + k + 1 : ℝ) ≤ 2 * (n + 1) by grw [few, l1]; linarith,
    show dim E.M a * η ≤ ε / 16 by nlinarith]
  linarith only [mul_le_mul_of_nonneg_right tiny.le (sq_nonneg (n + 1 : ℝ)), show 0 ≤ ε * (n + 1) ^ 2 by positivity]

omit [NeZero d] in
theorem flat_le (L : Flat fun _ => E.M) {s : ℕ × ℕ × ℕ → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (v : Cvx (b - a).1) (unit : IsUnit (Y.seq s)) (pos : 0 ≤ ε)
    (h : ∀ s ∈ Y.all.sec ↑(b - a), IsUnit s → Rk ⊤ (mul E.M a b s).hom.range ≤ .ofReal ε) : Rk ⊤ (act L a b (Y.seq s)).range ≤ .ofReal ε := by
  have := E.plain.space a
  have k : Kernels E.M a (b - a) (ε + dim E.M a - dim E.M b) := fun s m u => by
    rw [add_sub_cancel]; linarith [(ENNReal.ofReal_le_ofReal_iff pos).1 ((coker_eq (E.finite b)).ge.trans (h s m u))]
  have l := Free.le_Rk_of_lim L (ρ := dim E.M b - ε) (W := (act L a b (Y.seq s)).range) (fun q => Submodule.fg_range (mul E.M a b (s q)).hom)
    (fun y h => by choose x e using h; exact ⟨_, (act_lim L m (Free.seq_mem m v) x).trans (congrArg _ (funext e))⟩) fun x l =>
      ((((tendsto_mk₃ (Y.fn <| s ·)).const_mul (dim E.M a)).sub_const (ε + dim E.M a - dim E.M b)).eventually_const_le (u := x)
        (by rw [← seq_apply, isUnit_iff_rank.1 unit]; linarith)).mono fun q l =>
          l.trans (sub_le_iff_le_add.2 (add_sub_cancel a b ▸ k.le (E.plain.isOver a) v (m q) :))
  have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (act L a b (Y.seq s)).range)) bot_le)
  have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
  rw [ENNReal.toReal_add fin fin] at e
  replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [ENNReal.le_ofReal_iff_toReal_le fin pos]; linarith

end FormsAsCovers.Summit.Generic
