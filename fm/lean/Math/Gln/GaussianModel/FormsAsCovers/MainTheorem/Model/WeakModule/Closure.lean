import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Main
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

noncomputable section

namespace FormsAsCovers.Summit.Weak.Action
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Summit.Near
open scoped ENNReal

variable {P F : Type} [Divisors P] [OpField F] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} [Consts Y.C F] {G : Degrees H} (A : Action G (emb Y.C F))
  (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)) {θ η : ℝ} {s : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

def under (a : Deg H) (θ : ℝ) : Submodule Fᵐᵒᵖ (Fin (A.n a) → F) := Mx.img (A.R.act a a 1) ⊓ (Rk.closure (Z (a + θ • 𝐡))).comap (Mx.lin (A.R.act a _ 1))

def plus (a : Deg H) : Submodule Fᵐᵒᵖ (Fin (A.n a) → F) := ⨅ n : ℕ, A.under Z a (1 / (n + 1))

theorem saturated_under : Saturated (A.under Z a θ) := (saturated_iff_fg.2 (Mx.fg_img _)).inf ((Rk.closed_closure _).comap _)

variable {A Z} (k : A.R.Keeps Z) (big : X.IsBig H)
include k

theorem closure_mem (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ Y.all.sec ↑(b - a)) {v} (h : v ∈ Rk.closure (Z a)) : A.R.act a b s *ᵥ v ∈ Rk.closure (Z b) :=
  ((Rk.closure_mono fun _ => k.mem p q m).trans (Rk.closure_comap (f := Mx.lin (A.R.act a b s)) (Z b)).le) h

include big

omit k in
theorem one_mem (p : 0 < θ) (e : b = a + θ • 𝐡) : 1 ∈ Y.all.sec ↑(b - a) := e ▸ mem_step (u := θ • 𝐡) (Y.all.one (big.smul p).nonneg) a

theorem under_mono (c : IsConvex a.1) (p : 0 < θ) (l : θ ≤ η) : A.under Z a θ ≤ A.under Z a η := fun v h => by
  obtain rfl | l := l.eq_or_lt
  · exact h
  have m : 1 ∈ Y.all.sec ↑(a + η • 𝐡 - (a + θ • 𝐡)) := one_mem big (sub_pos.2 l) (by module)
  have := closure_mem k (isConvex_add c p.le rfl) (isConvex_add c (p.trans l).le rfl) m h.2
  rw [Mx.lin_apply, mulVec_mulVec, A.R.mul' (fun g _ => G.up g p) (one_mem big p rfl) m, _root_.mul_one] at this
  exact ⟨h.1, this⟩

theorem plus_le (c : IsConvex a.1) (p : 0 < θ) (e : b = a + θ • 𝐡) {v} (h : v ∈ A.plus Z a) : A.R.act a b 1 *ᵥ v ∈ Rk.closure (Z b) := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  subst e; exact (under_mono k big c Nat.one_div_pos_of_nat l.le ((Submodule.mem_iInf _).1 h n)).2

theorem le_plus (c : IsConvex a.1) : Z a ≤ A.plus Z a := le_iInf fun _ _ m =>
  ⟨⟨_, k.one c m⟩, Rk.le_closure _ (k.mem c (isConvex_add c Nat.one_div_pos_of_nat.le rfl) (one_mem big Nat.one_div_pos_of_nat rfl) m)⟩

theorem keeps_plus : A.R.Keeps (A.plus Z) := ⟨fun {a _} _ m => by obtain ⟨⟨v, rfl⟩, -⟩ := (Submodule.mem_iInf _).1 m 0; simp [A.R.mul_one (A.R.one a)],
  fun {a b s v} p q m h => (Submodule.mem_iInf _).2 fun n => ⟨⟨A.R.act a b s *ᵥ v, by simp [A.R.one_mul m]⟩, by
    have z : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    have := closure_mem k (isConvex_add p z.le rfl) (isConvex_add q z.le rfl) (mem_shift m _) (plus_le k big p z rfl h)
    rw [mulVec_mulVec, A.R.mul' (fun g _ => G.up g z) (one_mem big z rfl) (mem_shift m _), _root_.mul_one] at this
    change A.R.act _ _ _ *ᵥ A.R.act a b s *ᵥ v ∈ Rk.closure _
    by_cases g : G b; swap; rw [A.R.off _ (g ·.1), zero_mulVec]; exact zero_mem _
    rwa [mulVec_mulVec, A.R.mul g m (one_mem big z rfl), _root_.one_mul]⟩⟩

theorem eventually_plus (g : G a) (c : IsConvex a.1) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Rk (A.plus Z (a + θ • 𝐡)) ((A.plus Z a).map (Mx.lin (A.R.act a _ 1))) ≤ .ofReal (3 * ε) := by
  obtain ⟨n, near⟩ : ∃ n : ℕ, Rk (A.under Z a (1 / (n + 1))) (A.plus Z a) ≤ .ofReal ε := by
    by_contra! no
    refine (ENNReal.lt_add_right (Rk.ne_top ⊤ (A.plus Z a)) (ENNReal.ofReal_pos.2 p).ne').not_ge ((add_le_add (QuaternionForms.Global.rk_iInf (fun _ => A.saturated_under Z)
      (fun _ _ l => under_mono k big c Nat.one_div_pos_of_nat (by gcongr)) ⊤) le_rfl).trans ?_)
    rw [ENNReal.iSup_add]
    exact iSup_le fun n => (add_le_add le_rfl (no n).le).trans (Rk.add_of_le le_top (iInf_le (fun n : ℕ => A.under Z a (1 / (n + 1))) n)).le
  filter_upwards [A.upper g p, Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (α := ℝ) (n := n))] with θ ⟨grow, ker⟩ ⟨z, l⟩
  have m : 1 ∈ Y.all.sec ↑(a + θ • 𝐡 - a) := one_mem big z rfl
  rw [show 3 * ε = 2 * ε + ε by ring, ENNReal.ofReal_add (by positivity) p.le]
  refine (Rk.triangle _ (A.plus Z _ ⊓ Mx.img (A.R.act a (a + θ • 𝐡) 1)) _).trans (add_le_add ?_ (((Rk.mono_left ?_).trans (Rk.map_le ..)).trans near))
  · have := Rk.add_of_le (A.R.one_mul m ▸ Mx.img_mul_le (A.R.act _ (a + θ • 𝐡) 1) (A.R.act a (a + θ • 𝐡) 1)) bot_le
    rw [Mx.Rk_img, Mx.Rk_img] at this
    refine (Rk.self_inf ..).trans_le ((Rk.mono_left (iInf_le_of_le (f := fun n : ℕ => A.under Z (a + θ • 𝐡) (1 / (n + 1))) 0 inf_le_left)).trans ((ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top this).trans_le ?_))
    rw [← ENNReal.ofReal_sub _ (Mx.rk_nonneg _), ← Rows.dim]
    exact ENNReal.ofReal_le_ofReal (by linarith [ker 1 (Y.all.one (big.smul z).nonneg) isUnit_one])
  rintro _ ⟨h, v, rfl⟩
  have e : a + (1 / (n + 1) : ℝ) • 𝐡 = a + θ • 𝐡 + (1 / (n + 1) - θ) • 𝐡 := by module
  have := plus_le k big (isConvex_add c z.le rfl) (sub_pos.2 l) e h
  rw [Mx.lin_apply, mulVec_mulVec, A.R.mul (G.up g z) m (one_mem big (sub_pos.2 l) e), _root_.mul_one, ← A.R.mul_one (one_mem big (z.trans l) rfl), ← mulVec_mulVec] at this
  exact ⟨_, ⟨⟨v, rfl⟩, this⟩, by simp [A.R.mul_one m]⟩

theorem plus_mem (g : G a) (c : IsConvex a.1) (p : 0 < η) (ample : IsConvex (b - a - η • 𝐡).1) (m : s ∈ Y.all.sec ↑(b - a)) : Rk ((A.plus Z a).map (Mx.lin (A.R.act a b s))) (Z b) = 0 := by
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun e z _ => ?_)
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 z) ((d + 1) * 3)
  obtain ⟨θ, near, z, l⟩ := ((eventually_plus k big g c pos).and (Ioo_mem_nhdsGT (show 0 < η / (d + 1) by positivity))).exists
  obtain ⟨x, chart, -⟩ := exists_chart_eq Y ⟨_, (big.smul z).convex⟩
  rw [lt_div_iff₀ (by positivity)] at l
  obtain ⟨t, n, rfl⟩ := exists_sum_chart (s := s) chart (isConvex_add (b := b - a - (θ * (d + 1)) • 𝐡) ample (sub_nonneg.2 l.le) (by module))
    (Y.sec_le (le_of_eq (congrArg Subtype.val (by module : b - a = b - a - (θ * (d + 1)) • 𝐡 + (d + 1) • θ • 𝐡))) m)
  replace n i : t i ∈ Y.all.sec ↑(b - (a + θ • 𝐡)) := Y.sec_le (le_of_eq (congrArg Subtype.val (by module : b - a - (θ * (d + 1)) • 𝐡 + d • θ • 𝐡 = b - (a + θ • 𝐡)))) (n i)
  have o i := mem_step (u := θ • 𝐡) (Y.mem_of_isChart chart i) a
  have up := isConvex_add c z.le rfl
  rw [← Rk.closure_right, zero_add]
  refine (Rk.mono_left (X' := ⨆ i, (A.plus Z _).map (Mx.lin (A.R.act (a + θ • 𝐡) b (t i)))) ?_).trans <| (Rk.iSup_le_sum ..).trans <|
    (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (3 * ε)) fun i _ => ((Rk.anti_right ?_).trans (Rk.map_le ..)).trans near).trans ?_
  · rintro _ ⟨v, h, rfl⟩
    simp only [fun i => (Subring.mem_center_iff.1 (x i).2 (t i)).symm]
    rw [Mx.lin_apply, A.R.sum fun i => Y.all.mul_mem_sub (o i) (n i), sum_mulVec]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, (keeps_plus k big).mem c up (o i) h, by simp [A.R.mul (G.up g z) (o i) (n i)]⟩
  · rintro _ ⟨_, ⟨v, h, rfl⟩, rfl⟩
    exact closure_mem k up (isConvex_add (a := a + (b - a - η • 𝐡)) (Divisors.add_mem c ample) p.le (by abel)) (n i) (plus_le k big c z rfl h)
  rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)

omit k in
theorem exists_plus (inv : ∀ (a) (g : 𝔖), ∀ v ∈ Z a, TestsBoundedBy.spare g • v ∈ Z a) (a) : ∃ Q : Matrix _ (Fin (A.n a)) F, Mx.img (Q.map od) = A.plus Z a := by
  have cl a (g : 𝔖) v (m : v ∈ Rk.closure (Z a)) : TestsBoundedBy.spare g • v ∈ Rk.closure (Z a) := by
    obtain ⟨W, e⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure (Z a)))
    have turn (g : 𝔖) (W : Matrix (Fin (A.n a)) (Fin (A.n a)) F) u : (g • W) *ᵥ (g • u) = g • (W *ᵥ u) := funext fun _ => by simp [mulVec, dotProduct, Finset.smul_sum]
    obtain ⟨u, rfl⟩ := ((Rk.closure_mono (X := Z a) (Y := Mx.img ((TestsBoundedBy.spare g)⁻¹ • W)) fun v m => let ⟨u, q⟩ := e.le (Rk.le_closure _ (inv a g v m))
      ⟨_, (turn (TestsBoundedBy.spare g)⁻¹ W u).trans (inv_smul_eq_iff.2 q)⟩).trans (saturated_iff_fg.2 (Mx.fg_img ((TestsBoundedBy.spare g)⁻¹ • W))).closure_eq.le) m
    exact e.ge ⟨TestsBoundedBy.spare g • u, by rw [Mx.lin_apply, Mx.lin_apply, ← turn, smul_inv_smul]⟩
  refine exists_odd_img (Gauge.Closed.iInf fun _ => A.saturated_under Z) fun g v m => (Submodule.mem_iInf _).2 fun n => ?_
  obtain ⟨⟨u, e⟩, h⟩ := (Submodule.mem_iInf _).1 m n
  exact ⟨⟨_, (spare_mulVec g (A.odd_one (A.R.one a)) u).trans (congrArg _ e)⟩,
    (congrArg (· ∈ Rk.closure (Z _)) (spare_mulVec g (A.odd_one (one_mem big (Nat.one_div_pos_of_nat (n := n)) rfl)) v)).mpr (cl _ g _ h)⟩

theorem right_of_plus {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) F} (e : ∀ a : Deg H, IsConvex a.1 → Mx.img (W a) = A.plus Z a) ⦃b : Deg H⦄ (c : IsConvex b.1) (g : G b) :
    ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε := fun ε p => Eventually.frequently <| by
  filter_upwards [eventually_plus k big g c (div_pos p three_pos), self_mem_nhdsWithin] with θ l z
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) p.le), add_comm _ ε, ENNReal.ofReal_add p.le (Mx.rk_nonneg _), ← Mx.Rk_img, ← Mx.Rk_img, e _ c,
    e _ (isConvex_add c (le_of_lt z) rfl)]
  exact (Rk.triangle ..).trans (add_le_add (mul_div_cancel₀ ε three_ne_zero ▸ l) ((Rk.map_bot ..).trans_le (Rk.anti_right bot_le)))

end FormsAsCovers.Summit.Weak.Action
