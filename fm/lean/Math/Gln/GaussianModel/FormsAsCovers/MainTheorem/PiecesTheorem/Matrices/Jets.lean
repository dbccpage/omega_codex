import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act act_act act_lim)
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b a' b' e : Deg H} {M : Y.Mod H}
  {u v w : ℝ × ℝ} {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {x : AmbientSpace Y.C F} {y z : Up F} {s : I → Y.Ring}

local notation "𝐂" => (Up (Over.C Y))ᵐᵒᵖ

variable (M) in
structure Endo (e : Deg H) where
  app : I → ∀ a b, M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b
  comm (q : I) {a b a' b' : Deg H} {s : Y.Ring} : a + e = a' → b + e = b' → s ∈ Y.all.sec ↑(b - a) → Lies T.reserved s → ∀ x, app q b b' (mul M a b s x) = mul M a' b' s (app q a a' x)

namespace Endo

variable (M) in
def ofSeq (m : ∀ q, s q ∈ Y.all.sec e) (o : Lies T.reservedᶜ s) : T.Endo M e := ⟨fun q a b => (mul M a b (s q)).hom, by
  rintro q a b _ _ t rfl rfl k p x
  have high (a) : s q ∈ Y.all.sec ↑(a + e - a) := by rw [add_sub_cancel_left]; exact m q
  refine (Over.mul_mul k (high b) x).trans (.trans ?_ (Over.mul_mul (high a) (by rwa [add_sub_add_right_eq_sub]) x).symm)
  rw [show t * s q = s q * t from funext fun n => (Apart.commute ⟨_, p.apply n, (o.apply q).apply n⟩).eq]⟩

variable {T} (t : T.Endo M e)

def lim (a b : Deg H) := (exists_limMap L (t.app · a b)).choose

theorem lim_lim (x) : t.lim L a b (L.lim _ x) = L.lim _ fun q => t.app q a b (x q) := (exists_limMap L (t.app · a b)).choose_spec x

theorem lim_ofSeq (m o) (c : IsConvex e.1) (h : a + e = b) (x) : (ofSeq (s := s) (e := e) M T m o).lim L a b x = act L a b (Y.seq s) x := by
  obtain ⟨⟨x, rfl⟩, rfl⟩ := And.intro (L.lim_surjective x) (eq_sub_of_add_eq' h)
  rw [lim_lim, act_lim L m (Free.seq_mem m c)]; rfl

def maps (h : a + e = b) : T.Maps M a b := ⟨fun q _ => t.app q _ _, fun q _ _ _ _ l m => t.comm q (by rw [add_right_comm, h]) (by rw [add_right_comm, h]) (Y.sec_le (T.step l) m)⟩

theorem lim_one (h : a + e = a') (k : b + e = b') (l : a.1 ≤ b.1) (x) : t.lim L b b' (act L a b 1 x) = act L a' b' 1 (t.lim L a a' x) := by
  obtain ⟨x, rfl⟩ := L.lim_surjective x
  have one {a b : Deg H} (l : a.1 ≤ b.1) (x) : act L a b 1 (L.lim a x) = _ :=
    (congrArg (act L a b · _) Y.seq.map_one.symm).trans (act_lim L (s := 1) (fun _ => Y.all.one (sub_nonneg.2 l)) (Y.seq.map_one.symm ▸ one_mem l) x)
  rw [one l, lim_lim, lim_lim, one (h ▸ k ▸ add_le_add l le_rfl)]
  exact congrArg _ (funext fun q => t.comm q h k (Y.all.one (sub_nonneg.2 l)) (.of_fixed smul_one) _)

end Endo

structure Trivial where
  order : Order Y.C F
  g : T.Seed M → Up F
  κ (v : ℝ × ℝ) : PermutationTwist S.γ (L.mod.obj (T.deg v)) →ₗ[𝐂] AmbientSpace Y.C F
  lies (s : T.Seed M) : Lies T.reserved (g s)
  injective {v : ℝ × ℝ} : 0 ≤ v → Function.Injective (κ v)
  range {v : ℝ × ℝ} : 0 ≤ v → (κ v).range = S.upTo v
  val {v : ℝ × ℝ} (s : T.Seed M) {x} : 0 ≤ v → x ∈ S.O (v - (s.δ, s.δ)) → κ v (s.val L v x) = g s • x
  dense {v : ℝ × ℝ} : 0 ≤ v → Rk ⊤ (span 𝐂 {m | ∃ (s : T.Seed M) (x : _), x ∈ S.O (v - (s.δ, s.δ)) ∧ s.val L v x = m}) = 0
  coords {u : ℝ × ℝ} (l : 1 ≤ u) : ∃ (A : T.Frame L order (T.deg u) 1) (a : (Up F)ˣ), ∀ s : T.Seed M, A.G (s.letter l) 0 = a * g s

variable {T L} [Serves Y.C F]

theorem IsLine.nonempty_frame (h : T.IsLine L) (𝒪) (l : 1 ≤ u) : Nonempty (T.Frame L 𝒪 (T.deg u) 1) := by
  have p : 0 < u.1 := one_pos.trans_le l.1
  have q : 0 < u.2 := one_pos.trans_le l.2
  refine (h.generates p q).nonempty_frame 𝒪 fun r k => ?_
  obtain ⟨δ, z, k⟩ := ((Continuous.tendsto (f := fun δ : ℝ => (δ + 1) ^ 2) (by fun_prop) 0).eventually_le_const (by simpa using k)).exists_gt
  refine ⟨(u.1 / δ, u.2 / δ), by unfold area; positivity, ?_⟩
  rw [h.dim_add (by constructor <;> dsimp <;> positivity)]
  simp (disch := positivity) only [area, Prod.fst_add, Prod.snd_add, max_eq_left]
  grw [← k]; exact le_of_eq (by field_simp)

theorem IsLine.nonempty_trivial (h : T.IsLine L) (𝒪 : Order Y.C F) : Nonempty (T.Trivial L) := by
  obtain ⟨A⟩ := nonempty_sited (h.nonempty_frame 𝒪 le_rfl).some
  obtain ⟨y, lies, k⟩ := h.exists_unit le_rfl A
  have inj (y : (Up F)ˣ) : Function.Injective (times Y.C y.1) := MulAction.injective y
  have size (v) : Rk ((S.upTo v).map (times _ y.1)) ⊥ = .ofReal (area v) := by rw [← S.Rk_upTo, ← Rk.map_eq (inj y) (S.upTo v), Submodule.map_bot]
  have dense (v p) := (Pads.Rk_sub (k v p).1 (size v).le (area_nonneg v) (k v p).2).trans (by rw [sub_self, ENNReal.ofReal_zero])
  choose! f injective range val using fun v p => exists_iso ((S.upTo_fg v).map _) S.saturated_bot (fun _ => graph_zero le_rfl A.1) (k v p).1 (bot_unique (dense v p))
    (by rw [size, Rk_row, h.dim p])
  refine ⟨𝒪, fun s => y⁻¹.1 * A.G (s.letter le_rfl) 0, fun v => times _ y⁻¹.1 ∘ₗ f v, fun s => (lying _ _).mul_mem (lies.of fun g e => y.eq_inv_of_mul_eq_one_left (by
    rw [← e, ← smul_mul', y.mul_inv, smul_one])) (A.lies (s.isOdd _) 0), fun p => (inj _).comp (injective _ p), fun p => ?_,
    fun s x p m => (congrArg _ (val _ p _ (Submodule.subset_span ⟨s, x, m, rfl⟩))).trans (mul_smul ..).symm, fun {v} p => bot_unique ?_, fun {u} l => ?_⟩
  · rw [LinearMap.range_comp, range _ p, ← Submodule.map_comp, show times Y.C y⁻¹.1 ∘ₗ times _ y.1 = .id from LinearMap.ext (inv_smul_smul y), Submodule.map_id]
  · rw [← Rk.map_eq (injective v p), Submodule.map_top, range v p]
    refine le_trans (Rk.anti_right ((Submodule.map_span_le ..).2 ?_)) (dense v p)
    rintro _ ⟨s, x, m, rfl⟩; exact ⟨_, Submodule.subset_span ⟨s, x, m, rfl⟩, val _ p _ (Submodule.subset_span ⟨s, x, m, rfl⟩)⟩
  obtain ⟨B⟩ := h.nonempty_frame 𝒪 l
  obtain ⟨Z, e⟩ : ∃ Z : Matrix (Fin 1) (Fin 1) (Up F), ∀ s : T.Seed M, Z *ᵥ A.G (s.letter le_rfl) = B.G (s.letter l) :=
    ⟨mat A.1 B ((T.isFree_one (T.mono l)).maps M), fun s => (mat_G ..).trans <| funext fun i => (_root_.mul_one _).symm.trans <| G_eq B .one (fun v x m => by
      rw [one_smul, ψ_map L _ _ m]
      exact (T.lim_one L (T.mono l) v _).trans <| (congrArg _ (Letter.val_ψ L _ m)).trans <|
        ((s.isOdd le_rfl (S.Θ_mem m)).eq_one s.good (add_le_add (T.mono l) le_rfl) (s.isOdd l (S.Θ_mem m))).symm.trans (Letter.val_ψ L _ m).symm) i⟩
  have unit : IsUnit (Z 0 0) := isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| le_of_forall_sub_le fun ε p => by
    obtain ⟨r, s, -, large⟩ := h.exists_seeds l B.coords ⟨one_pos, le_rfl⟩ p
    rw [← show Z * mx A.G (fun j => (s j).letter le_rfl) = mx B.G fun j => (s j).letter l from Matrix.ext fun i j => congrFun (e _) i] at large
    exact large.trans ((Mx.rk_mul_le_left ..).trans ((Mx.rk_le_sum _).trans (by simp only [Fin.sum_univ_one]; rfl)))
  exact ⟨B, unit.unit * y, fun s => by simp [← e, mulVec, dotProduct, mul_assoc]⟩

namespace Trivial
variable (R : T.Trivial L) {f f' : ∀ a b : Deg H, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj b}

omit [Serves Y.C F] in
theorem poly (s : T.Seed M) : S.IsPoly (s.δ, s.δ) (R.g s) := Pads.isPoly_of fun w x m => by
  by_cases p : 0 ≤ w
  · replace p : 0 ≤ (s.δ, s.δ) + w := add_nonneg (Prod.mk_le_mk.2 ⟨s.mem.1.le, s.mem.1.le⟩) p
    exact (R.range p).le ⟨_, R.val s p (by rwa [add_sub_cancel_left])⟩
  rw [show x = 0 from S.saturated_bot ((S.Rk_O w).trans (by rcases not_and_or.1 p with l | l <;> simp [area, show _ ≤ (0 : ℝ) from (not_le.1 l).le])) m, smul_zero]
  exact Submodule.zero_mem _

omit [Serves Y.C F] in
include R in
theorem induction (p : 0 ≤ v) {N : Submodule 𝐂 (PermutationTwist S.γ (L.mod.obj (T.deg v)))} (c : Saturated N) (h : ∀ s : T.Seed M, ∀ x ∈ S.O (v - (s.δ, s.δ)), s.val L v x ∈ N) (m) : m ∈ N :=
  c (bot_unique ((Rk.anti_right (Submodule.span_le.2 (by rintro _ ⟨s, x, m, rfl⟩; exact h s x m))).trans (R.dense p).le)) trivial

omit [Serves Y.C F] in
theorem ext (p : 0 ≤ v) (f : L.mod.obj (T.deg v) →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj (T.deg w))
    (h : ∀ s : T.Seed M, ∀ x ∈ S.O (v - (s.δ, s.δ)), R.κ w (PermutationTwist.map _ f (s.val L v x)) = z • R.g s • x) (m) : R.κ w (PermutationTwist.map _ f m) = z • R.κ v m :=
  sub_eq_zero.1 ((Submodule.mem_bot 𝐂).1 (R.induction p (S.saturated_bot.comap (R.κ w ∘ₗ PermutationTwist.map (K := Up Y.C) S.γ f - times Y.C z ∘ₗ R.κ v))
    (fun s x m => (Submodule.mem_bot 𝐂).2 (sub_eq_zero.2 ((h s x m).trans (congrArg _ (R.val s p m).symm)))) m))

def Jets (u : ℝ × ℝ) (f : ∀ a b : Deg H, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj b) (z : Up F) : Prop :=
  0 ≤ u ∧ ∀ ⦃v w⦄, 0 ≤ v → v + u = w → ∀ m, R.κ w (PermutationTwist.map _ (f (T.deg v) (T.deg w)) m) = z • R.κ v m

theorem exists_jets (t : T.Endo M (T.deg u)) (p : 0 ≤ u) : ∃ z, R.Jets u (t.lim L) z := by
  have l := le_add_of_nonneg_right (a := 1) p
  obtain ⟨⟨A, a, ea⟩, B, b, eb⟩ := And.intro (R.coords le_rfl) (R.coords l)
  let f := t.maps (map_add T.deg 1 u).symm
  refine ⟨b⁻¹.1 * (mat A B f 0 0 * a), p, fun v w z e => ?_⟩
  have big := e ▸ add_nonneg z p
  have le : v ≤ w := e ▸ le_add_of_nonneg_right p
  let G := span 𝐂 {p | ∃ (e : T.Letter M (T.deg (1 + u))) (x : _), x ∈ S.O w ∧ (e.ψ L w x, B.G e 0 • x) = p}
  have zero {p} (m : p ∈ G) (z : p.1 = 0) : p.2 = 0 := by
    obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 m
    choose s x m e using fun i => (y i).2
    simp only [← e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, ← LinearMap.map_smul] at z ⊢
    exact .trans (Finset.sum_congr rfl fun i _ => (smul_comm ..).symm) (congrFun (B.coords.obeys.eq_zero (T.isRow L _) (v := w) (e := s) (x := fun i => c i • x i)
      (fun i _ => Submodule.smul_mem _ _ (m i)) ((Letters.sum_apply ..).trans z)) 0)
  have all := R.induction big ((Rk.closed_closure G).comap ((PermutationTwist.map (K := Up Y.C) S.γ (act L (T.deg w) (T.deg (1 + u) + T.deg w) 1)).prod (times _ b.1 ∘ₗ R.κ w))) fun s x m =>
    Rk.le_closure G (Submodule.subset_span ⟨s.letter l, x, s.low m, Prod.ext (s.ψ_letter l m) (by rw [eb, mul_smul, ← R.val s big m]; rfl)⟩)
  refine R.ext z _ fun s x m => ?_
  have high := S.O_mono (sub_le_sub_right le _) m
  have one {u} (p : 0 ≤ u) : (T.deg w).1 ≤ ↑(T.deg u + T.deg w) := le_add_of_nonneg_left (T.nonneg p)
  have same : ((s.letter le_rfl).map f).ψ L w x = PermutationTwist.map _ (act L (T.deg w) (T.deg (1 + u) + T.deg w) 1) (PermutationTwist.map _ (t.lim L _ (T.deg w)) (s.val L v x)) :=
    (ψ_map L _ f (s.low high)).trans <| .trans (congrArg (t.lim L _ _) <| (Letter.val_ψ L _ (s.low high)).trans <|
      (s.sends_low (S.Θ_mem m)).eq_one s.good ((T.mono le).trans (one zero_le_one)) (s.isOdd le_rfl (S.Θ_mem (s.low high))))
        (t.lim_one L (by rw [← map_add, e]) (by rw [map_add, add_right_comm]) ((T.mono le).trans (one zero_le_one)) _)
  have k := (Rk.closure G).sub_mem (Submodule.mem_comap.1 (all (PermutationTwist.map _ (t.lim L _ (T.deg w)) (s.val L v x))))
    (Rk.le_closure G (Submodule.subset_span ⟨(s.letter le_rfl).map f, x, s.low high, rfl⟩))
  rw [← Submodule.span_singleton_le_iff_mem, Rk.le_closure_iff] at k
  replace k := (Rk.map_le (.snd ..) ..).trans (Rk.inf_eq_zero.2 ⟨k, bot_unique ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem _ (LinearMap.fst ..).ker).2
    (sub_eq_zero.2 same.symm))).trans (Rk.self _).le)⟩).le
  replace k : b.1 • R.κ w _ = B.G _ 0 • x := sub_eq_zero.1 <| S.saturated_bot (bot_unique (le_trans (Rk.anti_right (by rintro _ ⟨p, m, rfl⟩; exact zero m.1 m.2)) k))
    ⟨_, Submodule.mem_span_singleton_self _, rfl⟩
  refine ((inv_smul_smul b _).symm.trans (congrArg (b⁻¹.1 • ·) k)).trans ?_
  rw [← mat_G A, mulVec, dotProduct, Fin.sum_univ_one, ea]; simp only [mul_smul]

omit [Serves Y.C F] in
theorem act_val (s : T.Seed M) (p : 0 ≤ w) (h : S.IsPoly u z) (k : up T.ι z ∈ Y.wideSec (T.deg u)) (l : v + u ≤ w) (m : x ∈ S.O (v - (s.δ, s.δ))) :
    R.κ w (PermutationTwist.map _ (act L (T.deg v) (T.deg w) (up T.ι z)) (s.val L v x)) = R.g s • S.Θ (z • S.Θ x) := by
  have n : z • S.Θ x ∈ S.O (w - (s.δ, s.δ)) := S.O_mono (by rwa [← add_sub_assoc, sub_le_sub_iff_right, add_comm]) (h.mem (S.Θ_mem m))
  rw [← R.val s p (S.Θ_mem n), Seed.val.eq_1 _ _ w, S.Θ_Θ n]
  exact congrArg _ ((s.sends_low (S.Θ_mem m)).eq_act s.good (wideSec_mono (by simpa using T.step (a := 0) l) k) (s.sends_low n)).symm

theorem jets_const {c : Up Y.C} (o : Lies T.reservedᶜ c) : R.Jets 0 (act L · · (emb Y.flat.C Y.flat.Fn c)) (emb _ _ c) := by
  obtain ⟨c, off, rfl⟩ := exists_rep T.off_free.subset_compl_right o
  replace off (q) : Lies (S.A ∪ S.B)ᶜ (c q) := (off.apply q).mono (Set.compl_subset_compl.2 Set.subset_union_left)
  refine ⟨le_rfl, fun v w p e m => ?_⟩
  obtain rfl := (add_zero v).symm.trans e
  refine R.ext p _ (fun s x m => ?_) m
  beta_reduce
  rw [← T.up_emb]
  refine (R.act_val s p (S.isPoly_const fun q => (off q).mono (by simp)) (T.up_emb _ ▸ T.emb_mem _) e.le m).trans ?_
  rw [S.Θ_eq ((S.Θ_spec m).1.symm.const off), ← mul_smul, ← mul_smul, (commute_off o (R.lies s)).eq]

namespace Jets
variable {R}
omit [Serves Y.C F]

theorem poly (h : R.Jets u f z) : S.IsPoly u z := fun w x m => by
  by_cases p : 0 ≤ w
  · obtain ⟨x, rfl⟩ := (R.range p).ge m
    exact (R.range (add_nonneg h.1 p)).le ⟨_, h.2 p (add_comm ..) x⟩
  rw [show x = 0 from S.saturated_bot ((S.Rk_upTo w).trans (by rcases not_and_or.1 p with l | l <;> simp [area, show _ ≤ (0 : ℝ) from (not_le.1 l).le])) m, smul_zero]
  exact Submodule.zero_mem _

theorem congr (h : R.Jets u f z) (e : ∀ v, 0 ≤ v → f (T.deg v) (T.deg (v + u)) = f' _ _) : R.Jets u f' z := ⟨h.1, fun v _ p k => k ▸ e v p ▸ h.2 p rfl⟩

theorem unique (h : R.Jets u f y) (k : R.Jets u f z) : y = z := by
  obtain ⟨r, e⟩ := OpField.regular (y - z)
  have l := S.even (v := 1) le_rfl (y := 1 - r * (y - z)) fun x m => ⟨x, by
    obtain ⟨x, rfl⟩ := (R.range zero_le_one).ge m
    rw [sub_smul, mul_smul, sub_smul, ← h.2 zero_le_one rfl, ← k.2 zero_le_one rfl, sub_self, smul_zero, sub_zero, one_smul]⟩
  rw [S.Rk_upTo, rank_one_sub (by rw [mul_assoc, ← mul_assoc (y - z), e])] at l
  rw [← sub_eq_zero, ← e, mul_assoc, show r * (y - z) = 0 by simpa [area] using l, mul_zero]

theorem add (h : R.Jets u f y) (k : R.Jets u f' z) : R.Jets u (f + f') (y + z) := ⟨h.1, fun _ _ p e m => by rw [add_smul, ← h.2 p e, ← k.2 p e]; exact LinearMap.map_add ..⟩

theorem mul (k : R.Jets w f' z) (h : R.Jets u f y) : R.Jets (u + w) (fun a b => f' (a + T.deg u) b ∘ₗ f a _) (z * y) := ⟨add_nonneg h.1 k.1, fun v x p e m => by
  beta_reduce; rw [mul_smul, ← h.2 p rfl, ← k.2 (add_nonneg p h.1) ((add_assoc ..).trans e), ← map_add T.deg]; rfl⟩

theorem commute (h : R.Jets u f y) (k : R.Jets w f' z) (e : ∀ a b, a + T.deg u + T.deg w = b → ∀ x, f' (a + T.deg u) b (f a _ x) = f (a + T.deg w) b (f' a _ x)) : Commute y z :=
  (add_comm w u ▸ h.mul k).unique ((k.mul h).congr fun _ _ => LinearMap.ext (e _ _ (by simp only [map_add, add_assoc])))

theorem lies [Serves Y.C F] (h : R.Jets u f z) {Z : Set Site} {J : Site ↪ Site} (d : Disjoint (.range J) Z) (sub : T.reserved ⊆ Z)
    (e : ∀ c : Y.flat.C, Lies Zᶜ c → ∀ a b, a + T.deg u = b → ∀ x, act L b b (emb _ _ c) (f a b x) = f a b (act L a a (emb _ _ c) x)) : Lies Z z :=
  lies_of_const (K := Up Y.C) d fun c o => .symm <| h.commute (R.jets_const (o.mono (Set.compl_subset_compl.2 sub))) fun a b => by
    rw [show a + T.deg 0 = a by simp, map_zero, add_zero]; rintro rfl; exact e c o _ _ rfl

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Trivial.Jets
