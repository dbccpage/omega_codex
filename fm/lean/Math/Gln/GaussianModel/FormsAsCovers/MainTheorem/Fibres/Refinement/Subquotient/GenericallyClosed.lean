import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.FlatSheafTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetDegree
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Model Model.Over Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves)

variable {P F : Type} [OpField F] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b g z z' : Deg H} {ε : ℝ} {E : Y.Sheaf H}
  {L : Flat fun _ => E.M} {s t : Y.flat.Fn}

local instance (a) : IsLat Y.C (E.M.obj a) := E.plain.space a

theorem Fills.coker_le {n} (h : Fills E.M (a + g) (b + g) n) (pos : 0 ≤ g.1) : dim E.M (b + g) - reach E.M b (b + g) 1 ≤ n * (dim E.M (a + g) - reach E.M a (a + g) 1) := by
  obtain ⟨x, m, e⟩ := h
  rw [← coker_eq (E.finite _), ← coker_eq (E.finite _)]
  refine (excess_top_le_card_mul_of_range e fun i => ?_).trans_eq (by rw [Fintype.card_fin]; rfl)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨mul E.M a b (x i) v, (Over.mul_mul (add_sub_add_right_eq_sub b a g ▸ m i) (sec_step (Y.all.one pos) b) v).trans
    (.trans (by rw [one_mul, _root_.mul_one]) (Over.mul_mul (sec_step (Y.all.one pos) a) (m i) v).symm)⟩

theorem ker_le_higher (p : IsConvex a.1) (c : IsConvex (b - a).1) (pos : 0 ≤ g.1) : dim E.M a - reach E.M a (a + g) 1 ≤ (d + 1) * (dim E.M b - reach E.M b (b + g) 1) := by
  rw [← ker_eq (E.finite _), ← ker_eq (E.finite _), add_sub_cancel_left, add_sub_cancel_left]
  exact Lat.relLength_bot_le_succ_mul (N := fun a => (E.M.act a (a + g) (Y.all.of g 1)).hom.ker) E.regular (fun a b x _ v (m : _ = _) =>
    ((Shifted.central E.M g (Y.all.cen g 1)).comm rfl rfl x v).trans ((congrArg _ m).trans (map_zero _))) p c

variable (E) in
theorem eventually_narrow (x : IsLeg X z.1) (y : IsLeg X z'.1) (p : IsConvex a.1) (c : IsConvex g.1) (g0 : 0 ≤ g.1) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ n > 0,
    letI b := a + n • (z + z'); dim E.M b - reach E.M b (b + θ • g) 1 ≤ ε * (n : ℕ) ^ 2 := by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos ((d + 1) * 40)
  have legs (i j : ℕ) : IsConvex (i • z + j • z').1 := Divisors.add_mem (x.nsmul i).isConvex (y.nsmul j).isConvex
  have near (i j : ℕ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, letI b := a + (i • z + j • z'); dim E.M (b + θ • g) - reach E.M b (b + θ • g) 1 ≤ η ∧ |dim E.M b - dim E.M (b + θ • g)| ≤ η := by
    filter_upwards [(E.tendsto_thin (a := a + (i • z + j • z')) (Divisors.add_mem p (legs i j)) c).eventually_le_const η0, self_mem_nhdsWithin] with θ l (o : 0 < θ)
    generalize a + (i • z + j • z') = b at l
    replace l := (loss_le_thin (v := θ • g) (E.finite b) (E.finite _) (Y.all.one (smul_nonneg o.le g0)) isUnit_one).trans l
    rw [loss_eq (E.finite _) (E.finite _)] at l
    refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [reach_le_left (b := b + θ • g) (s := 1) (E.finite b), reach_le_right (a := b) (s := 1) (E.finite (b + θ • g))]
  filter_upwards [near 0 0, near 1 0, near 0 1, near 1 1, self_mem_nhdsWithin] with θ ⟨_, h₀⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨onto, h₃⟩ (o : 0 < θ) n n0
  have q : IsConvex (a + θ • g).1 := Divisors.add_mem p (Divisors.smul_mem o.le c)
  obtain ⟨⟨A₀, A₁, A₂, A, old⟩, B₀, B₁, B₂, B, new⟩ := And.intro (exists_affine E.regular x y p) (exists_affine E.regular x y q)
  simp only [add_right_comm a (θ • g)] at new
  simp only [old, new, abs_le, Nat.cast_zero, Nat.cast_one] at h₀ h₁ h₂ h₃
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near n0 Nat.one_lt_two
  have far : dim E.M (a + 2 ^ (j + 1) • (z + z')) - reach E.M (a + 2 ^ (j + 1) • (z + z')) (a + 2 ^ (j + 1) • (z + z') + θ • g) 1 ≤ 10 * η * (2 ^ (j + 1) : ℕ) ^ 2 := by
    have fill := fills_legs E.regular x y q (j + 1)
    rw [add_right_comm a, add_right_comm a (θ • g), show 4 ^ (j + 1) = (2 ^ (j + 1)) ^ 2 from pow_right_comm 2 2 _] at fill
    have one : (1 : ℝ) ≤ (2 ^ (j + 1) : ℕ) := mod_cast Nat.one_le_two_pow
    generalize 2 ^ (j + 1) = m at fill one
    rw [one_nsmul, one_nsmul] at onto
    replace fill := (fill.coker_le (smul_nonneg o.le g0)).trans (mul_le_mul_of_nonneg_left onto (Nat.cast_nonneg _))
    replace old := old m m; replace new := new m m
    rw [← nsmul_add] at old new; push_cast at fill
    nlinarith only [fill, old, new, h₀.2, mul_le_mul_of_nonneg_right (show A - B ≤ 4 * η by linarith) (sq_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_right (show A₁ + A₂ - B₁ - B₂ ≤ 4 * η by linarith) m.cast_nonneg, mul_nonneg η0.le (sub_nonneg.2 one), mul_nonneg η0.le (sq_nonneg (m - 1 : ℝ))]
  refine (ker_le_higher (a := a + n • (z + z')) (b := a + 2 ^ (j + 1) • (z + z')) (g := θ • g) (Divisors.add_mem p (nsmul_add z z' n ▸ legs n n))
    (by rw [add_sub_add_left_eq_sub, sub_eq_add_neg, ← sub_nsmul _ hi.le, nsmul_add]; exact legs ..) (smul_nonneg o.le g0)).trans ?_
  grw [far, show 2 ^ (j + 1) ≤ 2 * n by omega, ← lt]; exact le_of_eq (by push_cast; ring)

theorem dim_ker_act_one (c : IsConvex g.1) (pos : 0 ≤ g.1) (a) : dm (act L a (a + g) 1).ker = dim E.M a - reach E.M a (a + g) 1 := by
  have := (congrArg (fun f => dm (LinearMap.ker f)) (moved_act (.refl _) L (Y.all.one pos) rfl)).symm.trans (dim_ker_act_moved (.refl _) L c (Y.all.one pos) a)
  rwa [map_one, map_one] at this

variable {N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)}

theorem preserves_mul (p : Preserves N a s) (q : Preserves N b t) : Preserves N (a + b) (s * t) := ⟨Y.wide.mul p.1 q.1, fun u v e x m => by
  have k : v - (u + b) = a := by rw [← sub_sub, e, add_sub_cancel_right]
  rw [Submodule.mem_comap, ← Free.act_act L (b := u + b) (by rw [add_sub_cancel_left]; exact q.1) (k ▸ p.1)]; exact p.2 k (q.2 (add_sub_cancel_left ..) m)⟩

theorem act_add (p : s ∈ Y.wideSec ↑(b - a)) (q : t ∈ Y.wideSec ↑(b - a)) (x) : act L a b (s + t) x = act L a b s x + act L a b t x := by
  simpa only [Fin.sum_univ_two] using! act_sum L (s := ![s, t]) (Fin.forall_fin_two.2 ⟨p, q⟩) x

theorem preserves_sub (p : Preserves N g s) (q : Preserves N g t) : Preserves N g (s - t) := ⟨sub_mem p.1 q.1, fun a b e x m =>
  (Submodule.add_mem_iff_left (x := act L a b (s - t) x) (y := act L a b t x) (N b) (q.2 e m)).1 (by rw [← act_add (e ▸ sub_mem p.1 q.1) (e ▸ q.1), sub_add_cancel]; exact p.2 e m)⟩

variable (N) in
def Scalars : Prop := ∀ ⦃g : Deg H⦄ ⦃x : Subring.center Y.Ring⦄, x.1 ∈ Y.all.sec g → Preserves N g (Y.steady x)

theorem Scalars.one (h : Scalars N) (p : 0 ≤ g.1) : Preserves N g 1 := by simpa using h (x := 1) (Y.all.one p)

theorem wide_step (m : s ∈ Y.wideSec g) (a) : s ∈ Y.wideSec ↑(a + g - a) := by rwa [add_sub_cancel_left]

theorem act_swap (p : s ∈ Y.wideSec g) (q : t ∈ Y.wideSec ↑(b - a)) (c : Commute s t) (x) : act L b (b + g) s (act L a b t x) = act L _ _ t (act L a (a + g) s x) := by
  rw [Free.act_act L q (wide_step p _), Free.act_act L (wide_step p _) (by rwa [add_sub_add_right_eq_sub]), c.eq]

theorem Scalars.comap (h : Scalars N) (m : s ∈ Y.wideSec g) : Scalars fun a => (N (a + g)).comap (act L a _ s) := fun _ x k => ⟨(h k).1, fun a b e v o =>
  (congrArg (· ∈ N _) (act_swap m (e ▸ (h k).1) (NearSectionPair.commute_steady x s).symm v)).mpr ((h k).2 (by rwa [add_sub_add_right_eq_sub]) o)⟩

theorem excess_le (h : Preserves N g s) : ex ((N (a + g)).comap (act L a _ s)) (N a) ≤ dm (act L a (a + g) s).ker + (dm (N (a + g)) - dm (N a)) := by
  have := dim_submodule_mono (Submodule.map_comap_le (act L a (a + g) s) (N _))
  rw [dim_map_eq_sub_dim_inf_ker, inf_eq_right.2 (LinearMap.ker_le_comap _)] at this
  rw [ex_of_le (h.2 (add_sub_cancel_left ..))]; linarith

variable (N) in
structure IsGenericallyClosed (ℓ a : Deg H) : Prop where
  round : IsConvex a.1
  rate : ∃ r, Tendsto (fun n : ℕ => dm (N (a + n • ℓ)) / n ^ 2) atTop (𝓝 r)
  top ⦃V : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)⦄ : Scalars V → (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ex (V (a + n • ℓ)) (N _) ≤ ε * n ^ 2) → V a ≤ N a

variable (L) in
def IsGenericUnit (ℓ a : Deg H) (s : Y.flat.Fn) : Prop := ∀ᶠ k : ℕ in atTop, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, dm (act L (a + n • ℓ) (a + n • ℓ + k • ℓ) s).ker ≤ ε * n ^ 2

theorem le_square {f : ℕ → ℝ} {r} (t : Tendsto (fun n => f n / n ^ 2) atTop (𝓝 r)) (l : r < ε) : ∀ᶠ n in atTop, f n ≤ ε * n ^ 2 := by
  filter_upwards [t.eventually_le_const l, eventually_gt_atTop 0] with n l _ using (div_le_iff₀ (by positivity)).1 l

theorem square_shift {f : ℕ → ℝ} {r} (t : Tendsto (fun n => f n / n ^ 2) atTop (𝓝 r)) (k) : Tendsto (fun n => f (n + k) / n ^ 2) atTop (𝓝 r) := by
  refine (((t.comp (tendsto_add_atTop_nat k)).div ((tendsto_natCast_div_add_atTop (k : ℝ)).pow 2) (by simp)).congr' ?_).mono_right (by simp)
  filter_upwards [eventually_gt_atTop 0] with n _; simp; field_simp

theorem IsGenericallyClosed.divide {ℓ} (h : IsGenericallyClosed N ℓ a) (kept : Scalars N) (inj : IsGenericUnit L ℓ a s) :
    ∀ᶠ k : ℕ in atTop, Preserves N (k • ℓ) s → (N (a + k • ℓ)).comap (act L a _ s) ≤ N a := Eventually.mono inj fun k ker p => h.top (kept.comap p.1) fun ε pos => by
  obtain ⟨r, t⟩ := h.rate
  filter_upwards [ker _ (half_pos pos), le_square (((square_shift t k).sub t).congr fun _ => (sub_div ..).symm) ((sub_self r).trans_lt (half_pos pos))] with n x y
  rw [add_nsmul, ← add_assoc] at y
  exact (excess_le p).trans (by linarith)

theorem IsGenericallyClosed.tendsto (h : IsGenericallyClosed N (z + z') a) (x : IsLeg X z.1) (y : IsLeg X z'.1) (kept : Scalars N) (sat : ∀ a, Saturated (N a)) (c : IsConvex g.1) (g0 : 0 ≤ g.1)
    (slow : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, dm (N (a + n • (z + z') + θ • g)) - dm (N (a + n • (z + z'))) ≤ ε * n ^ 2) (pos : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ex ((N (a + θ • g)).comap (act L a _ 1)) (N a) ≤ ε := by
  let V (θ : ℝ) (a) := (N (a + θ • g)).comap (act L a _ 1)
  have one {θ : ℝ} (p : 0 ≤ θ) := kept.one (g := θ • g) (smul_nonneg p g0)
  have mono {s t} (p : 0 ≤ s) (l : s ≤ t) (a) : V s a ≤ V t a := fun v m => by
    have e : a + t • g - (a + s • g) = (t - s) • g := by module
    have := (one (sub_nonneg.2 l)).2 e m
    rwa [Submodule.mem_comap, Free.act_act L (wide_step (one p).1 a) (e ▸ (one (sub_nonneg.2 l)).1), one_mul] at this
  have z (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have le : ⨅ n : ℕ, V (1 / (n + 1)) a ≤ N a := h.top (V := fun a => ⨅ n : ℕ, V (1 / (n + 1)) a)
    (fun _ _ m => ⟨(kept m).1, fun a b e => (Submodule.comap_iInf ..).ge.trans' (iInf_mono fun n => (kept.comap (one (z n).le).1 m).2 e)⟩) fun ε pos => by
      obtain ⟨θ, (o : 0 < θ), ker, slow⟩ := (eventually_mem_nhdsWithin.and ((eventually_narrow E x y h.round c g0 (half_pos pos)).and (slow _ (half_pos pos)))).exists
      obtain ⟨j, l⟩ := exists_nat_one_div_lt o
      filter_upwards [slow, eventually_gt_atTop 0] with n slow n0
      refine (ex_mono ((iInf_le _ j).trans (mono (z j).le l.le _)) le_rfl).trans ((excess_le (one o.le)).trans ?_)
      rw [dim_ker_act_one (g := θ • g) (Divisors.smul_mem o.le c) (smul_nonneg o.le g0)]; linarith [ker n n0]
  have anti : Antitone fun n : ℕ => V (1 / (n + 1)) a := fun i j l => mono (z j).le (by gcongr) a
  obtain ⟨n, lt⟩ := ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top (Rk.ne_top (⊤ : Submodule _ (L.mod.obj a)) ⊥) (iSup_le fun _ => Rk.anti_right bot_le))).comp
    (tendsto_atTop_iSup fun i j l => Rk.anti_right (X := ⊤) (anti l))).eventually_const_lt (sub_lt_self _ pos) |>.exists
  have top := ENNReal.toReal_mono (ne_top_of_le_ne_top (Rk.ne_top (⊤ : Submodule _ (L.mod.obj a)) ⊥) (iSup_le fun _ => Rk.anti_right bot_le))
    ((Rk.anti_right le).trans (QuaternionForms.Global.rk_iInf (fun _ => (sat _).comap _) anti ⊤))
  filter_upwards [Ioc_mem_nhdsGT (z n)] with θ o
  have last : ex ⊤ (N a) - ε ≤ ex ⊤ (V θ a) := ((sub_le_sub_right top ε).trans lt.le).trans (ex_mono le_rfl (mono o.1.le o.2 a))
  rw [ex_of_le le_top, ex_of_le le_top] at last
  rw [ex_of_le ((one o.1.le).2 (add_sub_cancel_left ..))]; linarith

section
variable [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S}

theorem IsGenericallyClosed.pure (h : IsGenericallyClosed N (T.deg 1) a) (legs : IsLeg X (T.deg (1, 0)).1 ∧ IsLeg X (T.deg (0, 1)).1) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => E.M) (big : X.IsBig H)
    (fresh : ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec g → Preserves N g (left Y J s)) {j : ℕ} {s} (c : IsConvex (j • T.deg 1 - g).1) (m : s ∈ Y.all.sec g) (unit : IsUnit s) :
    (N (a + g)).comap (act L a _ (left Y J s)) ≤ N a := by
  obtain ⟨y, n, inv⟩ := Y.exists_central c
  have sum : T.deg (1, 0) + T.deg (0, 1) = T.deg 1 := by rw [← map_add]; exact congrArg _ (by ext <;> simp)
  have mem : ∀ᶠ k : ℕ in atTop, y * s ∈ Y.all.sec ↑(k • T.deg 1) := (eventually_ge_atTop j).mono fun k l =>
    Y.sec_le ((sub_add_cancel _ g.1).trans_le (nsmul_le_nsmul_left (T.nonneg zero_le_one) l)) (Y.all.mul n m)
  obtain ⟨k, l, p, key⟩ := ((eventually_ge_atTop j).and (mem.and (h.divide (s := left Y J (y * s)) (fun _ x m => left_central J x ▸ fresh m) (mem.mono fun k mem ε pos => by
    filter_upwards [sum ▸ eventually_kernels E.regular legs.1 legs.2 h.round thick big k pos] with n h
    exact ((congrArg (fun f => dm (LinearMap.ker f)) (moved_act J L mem rfl)).symm.trans (dim_ker_act_moved J L (nsmul_mem (S := cone H) (T.isConvex zero_le_one) k) mem _)).trans_le
      (sub_le_iff_le_add'.2 (h _ (mover_mem J mem) ((inv.mul unit).map _))))))).exists
  have q := fresh (g := k • T.deg 1 - g) (Y.sec_le (sub_le_sub_right (nsmul_le_nsmul_left (T.nonneg zero_le_one) l) _) n)
  refine fun v o => key (fresh p) ?_
  rw [Submodule.mem_comap, map_mul, ← Free.act_act L (wide_step (fresh m).1 a) (add_sub_add_left_eq_sub _ g a ▸ q.1)]; exact q.2 (add_sub_add_left_eq_sub ..) o

end

theorem IsGenericallyClosed.keeps [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} (h : ∀ k : ℕ, IsGenericallyClosed N (T.deg 1) (b + k • T.deg 1)) (legs : IsLeg X (T.deg (1, 0)).1 ∧ IsLeg X (T.deg (0, 1)).1)
    (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => E.M) (big : X.IsBig H) (fresh : ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec g → Preserves N g (left Y J s)) {Z : Subring Y.flat.Fn}
    (comm : ∀ s, ∀ z ∈ Z, Commute (left Y J s) z) (jets : ∀ z ∈ Z, ∀ᶠ k : ℕ in atTop, Preserves N (k • T.deg 1) z)
    (inj : ∀ z ∈ Z, IsUnit z → ∀ a : Deg H, IsConvex (a - b).1 → IsGenericUnit L (T.deg 1) a z)
    (m : s ∈ nearSec (left Y J) Z ((Deg H).subtype ∘ₗ T.deg) ↑(b - a)) : N a ≤ (N b).comap (act L a b s) := by
  have kept : Scalars N := fun _ x m => left_central J x ▸ fresh m
  have above (v : ℝ × ℝ) : ∀ᶠ k : ℕ in atTop, (T.deg v).1 ≤ (k • T.deg 1).1 := (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max v.1 v.2)).mono fun k l => by
    rw [← map_nsmul]; exact T.mono (by simpa [Prod.le_def] using l)
  let Far (g : Deg H) (s) := ∀ᶠ k : ℕ in atTop, Preserves N (g + k • T.deg 1) s
  have mul {g s t} (p : Far 0 s) (q : Far g t) : Far g (s * t) := let ⟨j, p⟩ := Eventually.exists p; (map_add_atTop_eq_nat j).ge <|
    Eventually.mono (f := atTop) q fun k q => (congrArg (Preserves N · _) (by dsimp only; module)).mp (preserves_mul p q)
  have far {z} (m : z ∈ Z) : Far 0 z := by simpa only [Far, zero_add] using jets z m
  have old {g : Deg H} {s v} (m : s ∈ Y.all.sec (g.1 + T.deg v)) : Far g (left Y J s) := (above v).mono fun _ l => fresh (Y.sec_le (add_le_add le_rfl l) m)
  let Den (w) := ∃ (x : Subring.center Y.Ring) (u : ℝ × ℝ), IsUnit x.1 ∧ x.1 ∈ Y.all.sec (T.deg u) ∧ ∃ t ∈ dens Z, t * left Y J x = w
  have den {w} : Den w → Far 0 w := fun ⟨x, u, _, m, t, k, e⟩ => e ▸ mul (far k.1.1) (old (v := u) (by simpa))
  have both {v w} : Den v → Den w → Den (v * w) ∧ Commute v w := by
    rintro ⟨x, u, i, m, t, k, rfl⟩ ⟨x', u', i', m', t', k', rfl⟩
    exact ⟨⟨x * x', u + u', i.mul i', by rw [map_add]; exact Y.all.mul m m', _, mul_mem k k', by rw [Subring.coe_mul, map_mul, (comm x t' k'.1.1).mul_mul_mul_comm]⟩,
      (Commute.mul_right (k'.2 t k.1.1) (comm x' t k.1.1).symm).mul_left ((comm x t' k'.1.1).mul_right (Commute.map (Subring.mem_center_iff.1 x'.2 x) _))⟩
  let G : AddSubgroup Y.flat.Fn := .ofSub {s | ∃ w, Den w ∧ Far (b - a) (w * s)}
    ⟨0, _, ⟨1, 0, isUnit_one, Y.all.one (by simp), 1, one_mem _, rfl⟩, by simpa using old (g := b - a) (v := 0) (zero_mem _)⟩ fun s ⟨v, p, x⟩ t ⟨w, q, y⟩ =>
      ⟨_, (both p q).1, by
        rw [← sub_eq_add_neg, mul_sub, mul_assoc v w t, (both p q).2.eq, mul_assoc]
        exact (Eventually.and (mul (den q) x) (mul (den p) y)).mono fun _ h => preserves_sub h.1 h.2⟩
  obtain ⟨_, ⟨x, u, unit, mem, t, k, rfl⟩, keeps⟩ : s ∈ G := (AddSubgroup.closure_le G).2 (by
    rintro _ ⟨s, ⟨x, u, v, i, m, o⟩, z, ⟨t, k, j⟩, rfl⟩
    refine ⟨_, ⟨x, u, i, m, t, k, rfl⟩, (congrArg (Far _) ?_).mp (mul (far j) (old o))⟩
    rw [mul_assoc, ← (commute_of_den k j (comm _)).eq, map_mul]; simp only [mul_assoc]) m.2
  have start : IsGenericallyClosed N (T.deg 1) b := by simpa using h 0
  obtain ⟨i, le⟩ := (above u).exists
  obtain ⟨j, p, second, keeps⟩ := ((jets t k.1.1).and (((h i).divide kept (inj t k.1.1 k.1.2 _
    (by rw [add_sub_cancel_left]; exact nsmul_mem (S := cone H) (T.isConvex zero_le_one) i))).and ((tendsto_add_atTop_nat i).eventually keeps))).exists
  have q := fresh (Y.sec_le le mem)
  refine fun v o => start.pure (j := i) legs thick big fresh (by rw [sub_self]; exact Grand.Limit.IsConvex.zero) (Y.sec_le le mem) unit (second p ?_)
  rw [Submodule.mem_comap, Free.act_act L (wide_step q.1 _) (wide_step p.1 _), Free.act_act L m.1 (Y.wide.mul_mem_sub (wide_step q.1 _) (wide_step p.1 _))]
  exact keeps.2 (by module) o

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
