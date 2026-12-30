import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Closure

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Summit.Near
open GaussianFoundations.TestsBoundedBy (odd spare)
open scoped ENNReal

theorem exists_near_uniformly_thick_quotient {φ : ℝ → ℝ} {B η s : ℝ} (mono : Monotone φ) (right : ∀ t, ∀ ε > 0, ∃ θ > t, φ θ ≤ φ t + ε) (bound : ∀ t, φ t ∈ Set.Icc 0 B) (p : 0 < η) (q : 0 < s) :
    ∃ t ∈ Set.Icc s (s * Real.exp (B / η)), ∀ θ ≥ 0, φ (t + θ) ≤ φ t + η * θ / t := by
  have usc : UpperSemicontinuous φ := fun t y l => let ⟨θ, a, b⟩ := right t _ (half_pos (sub_pos.2 l)); (eventually_le_nhds a).mono fun x k => by linarith [mono k]
  have le : s ≤ s * Real.exp (B / η) := le_mul_of_one_le_right q.le (Real.one_le_exp (div_nonneg ((bound 0).1.trans (bound 0).2) p.le))
  obtain ⟨t, m, best⟩ := ((usc.upperSemicontinuousOn _).add (ContinuousOn.upperSemicontinuousOn (f := fun t => -η * Real.log t)
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ m => (q.trans_le m.1).ne')))).exists_isMaxOn (Set.nonempty_Icc.2 le) isCompact_Icc
  have z := q.trans_le m.1
  refine ⟨t, m, fun θ o => ?_⟩
  have key : φ (t + θ) + -η * Real.log (t + θ) ≤ φ t + -η * Real.log t := by
    obtain l | l := le_total (t + θ) (s * Real.exp (B / η))
    · exact best ⟨by linarith [m.1], l⟩
    replace l := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) l) p.le
    rw [Real.log_mul q.ne' (by simp), Real.log_exp, mul_add, mul_div_cancel₀ _ p.ne'] at l
    exact le_trans (by dsimp only; linarith [(bound s).1, (bound (t + θ)).2]) (best ⟨le_rfl, le⟩)
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := (t + θ) / t) (by positivity)) p.le
  rw [Real.log_div (by positivity) z.ne', add_div, div_self z.ne'] at this
  rw [mul_div_assoc]; linarith

variable {P F α β : Type} [Divisors P] [OpField F] [Fintype α] [Fintype β] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c u Q : Deg H} {G : Degrees H}
  {θ η t : ℝ} {s : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

section
variable {U V : Submodule Fᵐᵒᵖ (α → F)}

variable (U) in
def length : ℝ := (Rk U ⊥).toReal

theorem length_nonneg : 0 ≤ length U := ENNReal.toReal_nonneg

theorem length_mono (l : U ≤ V) : length U ≤ length V := ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.mono_left l)

theorem Rk_eq_sub (l : U ≤ V) : Rk V U = .ofReal (length V - length U) := by
  rw [length, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _), length, add_sub_cancel_right, ENNReal.ofReal_toReal (Rk.ne_top _ _)]

theorem length_le {f : (α → F) →ₗ[Fᵐᵒᵖ] β → F} {W : Submodule Fᵐᵒᵖ (β → F)} (p : 0 ≤ η) (l : Rk W (U.map f) ≤ .ofReal η) : length W ≤ length U + η :=
  ENNReal.toReal_le_of_le_ofReal (add_nonneg length_nonneg p) <| by
    rw [add_comm, ENNReal.ofReal_add p length_nonneg, length, ENNReal.ofReal_toReal (Rk.ne_top _ _)]
    exact (Rk.triangle ..).trans (add_le_add l ((Rk.map_bot ..).trans_le (Rk.anti_right bot_le)))

theorem exists_near_iInf {U : ℕ → Submodule Fᵐᵒᵖ (α → F)} (s : ∀ n, Saturated (U n)) (anti : Antitone U) (p : 0 < η) : ∃ n, length (U n) ≤ length (⨅ n, U n) + η := by
  by_contra! no
  refine (ENNReal.lt_add_right (Rk.ne_top ⊤ (⨅ n, U n)) (ENNReal.ofReal_pos.2 p).ne').not_ge ((add_le_add (QuaternionForms.Global.rk_iInf s anti ⊤) le_rfl).trans ?_)
  rw [ENNReal.iSup_add]
  exact iSup_le fun n => (add_le_add le_rfl ((ENNReal.ofReal_le_ofReal (by linarith [no n])).trans (Rk_eq_sub (iInf_le U n)).ge)).trans (Rk.add_of_le le_top (iInf_le U n)).le

variable (U) in
def Invariant : Prop := ∀ g : 𝔖, ∀ v ∈ U, spare g • v ∈ U

variable {M : Matrix β α F} (o : ∀ i j, Lies (.range odd) (M i j))

include o in
theorem Invariant.map (h : Invariant U) : Invariant (U.map (Mx.lin M)) := fun g _ ⟨v, m, e⟩ => ⟨_, h g v m, (spare_mulVec g o v).trans (congrArg _ e)⟩

include o in
theorem Invariant.img : Invariant (Mx.img M) := fun g _ ⟨v, e⟩ => ⟨_, (spare_mulVec g o v).trans (congrArg _ e)⟩

include o in
theorem Invariant.comap {U : Submodule Fᵐᵒᵖ (β → F)} (h : Invariant U) : Invariant (U.comap (Mx.lin M)) := fun g v m => (congrArg (· ∈ U) (spare_mulVec g o v)).mpr (h g _ m)

end

namespace Rows
variable {n : Deg H → ℕ} (R : Rows F G n Y.all.sec) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (n a) → F))

def before (u a : Deg H) : Submodule Fᵐᵒᵖ (Fin (n a) → F) := Mx.img (R.act a a 1) ⊓ (Z (a + u)).comap (Mx.lin (R.act a _ 1))

def trim (Q : Deg H) (t : ℝ) (a : Deg H) : Submodule Fᵐᵒᵖ (Fin (n a) → F) := ⨅ θ : {θ // max t 0 < θ}, R.before Z (θ.1 • Q) a

variable {R Z}

theorem mem_trim {v} (p : 0 ≤ t) : v ∈ R.trim Z Q t a ↔ v ∈ Mx.img (R.act a a 1) ∧ ∀ ⦃θ b⦄, t < θ → b = a + θ • Q → R.act a b 1 *ᵥ v ∈ Z b := (Submodule.mem_iInf _).trans
  ⟨fun h => ⟨(h ⟨_, lt_add_one _⟩).1, fun θ _ l e => e ▸ (h ⟨θ, by rwa [max_eq_left p]⟩).2⟩, fun h θ => ⟨h.1, h.2 (max_lt_iff.1 θ.2).1 rfl⟩⟩

theorem trim_mono (l : t ≤ θ) : R.trim Z Q t a ≤ R.trim Z Q θ a := le_iInf fun x => iInf_le_of_le ⟨x, x.2.trans_le' (by gcongr)⟩ le_rfl

theorem saturated_before (s : ∀ a, Saturated (Z a)) : Saturated (R.before Z u a) := (saturated_iff_fg.2 (Mx.fg_img _)).inf ((s _).comap _)

theorem mulVec_mul {s t} (g : G a → G c → G b) (m : s ∈ Y.all.sec ↑(b - a)) (k : t ∈ Y.all.sec ↑(c - b)) (v) : R.act b c t *ᵥ R.act a b s *ᵥ v = R.act a c (t * s) *ᵥ v := by
  rw [mulVec_mulVec, R.mul' g m k]

theorem Keeps.skoda (k : R.Keeps Z) (g : G a) (c : IsConvex a.1) (p : IsConvex u.1) (room : IsConvex (b - a - (d + 1) • u).1) (m : s ∈ Y.all.sec ↑(b - a)) {U V}
    (h : ∀ t ∈ Y.all.sec ↑(b - (a + u)), Rk (Submodule.map (Mx.lin (R.act (a + u) b t)) U) V = 0) : Rk ((Z a).map (Mx.lin (R.act a b s))) V ≤ (d + 1) • Rk (Z (a + u)) U := by
  obtain ⟨x, chart, -⟩ := exists_chart_eq Y ⟨_, p⟩
  obtain ⟨t, n, rfl⟩ := exists_sum_chart (s := s) chart room (Y.sec_le (le_of_eq (congrArg Subtype.val (sub_add_cancel (b - a) ((d + 1) • u)).symm)) m)
  replace n i : t i ∈ Y.all.sec ↑(b - (a + u)) := Y.sec_le (le_of_eq (congrArg Subtype.val (by module : b - a - (d + 1) • u + d • u = b - (a + u)))) (n i)
  have o i := mem_step (u := u) (Y.mem_of_isChart chart i) a
  refine (Rk.mono_left (X' := ⨆ i, (Z _).map (Mx.lin (R.act (a + u) b (t i)))) ?_).trans <| (Rk.iSup_le_sum ..).trans <|
    (Finset.sum_le_card_nsmul _ _ (Rk (Z (a + u)) U) fun i _ => (Rk.triangle ..).trans ((add_le_add (Rk.map_le ..) (h _ (n i)).le).trans_eq (add_zero _))).trans (by simp)
  rintro _ ⟨v, h, rfl⟩
  simp only [fun i => (Subring.mem_center_iff.1 (x i).2 (t i)).symm]
  rw [Mx.lin_apply, R.sum fun i => Y.all.mul_mem_sub (o i) (n i), sum_mulVec]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, k.mem c (Divisors.add_mem c p) (o i) h, mulVec_mul (fun _ _ => G.add g p) (o i) (n i) v⟩

variable (k : R.Keeps Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig Q)

include big in
theorem one_mem (p : 0 ≤ θ) (e : b = a + θ • Q) : 1 ∈ Y.all.sec ↑(b - a) := e ▸ mem_step (u := θ • Q) (Y.all.one (smul_nonneg p big.nonneg)) a

include big in
theorem one_one (p : 0 ≤ θ) (q : 0 ≤ t) (e : c = a + θ • Q + t • Q) (v) : R.act _ c 1 *ᵥ R.act a (a + θ • Q) 1 *ᵥ v = R.act a c 1 *ᵥ v := by
  rw [mulVec_mul (fun g _ => G.add (v := θ • Q) g (Divisors.smul_mem p big.convex)) (one_mem big p rfl) (one_mem big q e), _root_.mul_one]

include k cv

theorem Keeps.all (m : s ∈ Y.all.sec ↑(b - a)) {v} (h : v ∈ Z a) : R.act a b s *ᵥ v ∈ Z b := by
  by_cases g : G a ∧ G b
  exacts [k.mem (cv g.1) (cv g.2) m h, by simp [R.off s g]]

include big

theorem Keeps.trim (p : 0 ≤ t) : R.Keeps (R.trim Z Q t) := ⟨fun {a _} _ m => by obtain ⟨v, rfl⟩ := ((mem_trim p).1 m).1; simp [R.mul_one (R.one a)],
  fun {a b s v} _ _ m h => (mem_trim p).2 ⟨⟨R.act a b s *ᵥ v, by simp [R.one_mul m]⟩, fun θ _ l e => by
    subst e
    by_cases g : G b; swap; simp [R.off s (g ·.2)]
    have z := p.trans l.le
    have := k.all cv (mem_shift m (θ • Q)) (((mem_trim p).1 h).2 l rfl)
    rw [mulVec_mul (fun g _ => G.add (v := θ • Q) g (Divisors.smul_mem z big.convex)) (one_mem big z rfl) (mem_shift m _), _root_.mul_one] at this
    rwa [mulVec_mul (fun _ _ => g) m (one_mem big z rfl), _root_.one_mul]⟩⟩

theorem Keeps.le_trim (p : 0 ≤ t) (c : IsConvex a.1) : Z a ≤ R.trim Z Q t a := fun _ m => (mem_trim p).2 ⟨⟨_, k.one c m⟩, fun _ _ l e => k.all cv (one_mem big (p.trans l.le) e) m⟩

theorem Keeps.right (s : ∀ a, Saturated (Z a)) (p : 0 < η) : ∀ᶠ θ in 𝓝[>] t, length (R.trim Z Q θ a) ≤ length (R.trim Z Q t a) + η := by
  have mono {θ t : ℝ} (z : 0 ≤ θ) (l : θ ≤ t) : R.before Z (θ • Q) a ≤ R.before Z (t • Q) a := fun v m =>
    have e : a + t • Q = a + θ • Q + (t - θ) • Q := by module
    ⟨m.1, (congrArg (· ∈ Z _) (one_one big z (sub_nonneg.2 l) e v)).mp (k.all cv (one_mem big (sub_nonneg.2 l) e) m.2)⟩
  obtain ⟨n, l⟩ := exists_near_iInf (U := fun n => R.before Z ((max t 0 + 1 / (n + 1)) • Q) a) (fun _ => saturated_before s) (fun _ _ l => mono (by positivity) (by gcongr)) p
  have z := lt_add_of_pos_right (max t 0) (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [Ioo_mem_nhdsGT (max_lt_iff.1 z).1] with θ m
  have le : R.trim Z Q θ a ≤ R.before Z ((max t 0 + 1 / (n + 1)) • Q) a := fun _ h => (Submodule.mem_iInf _).1 h ⟨max t 0 + 1 / (n + 1), max_lt m.2 (max_lt_iff.1 z).2⟩
  refine (length_mono le).trans (l.trans (add_le_add (length_mono (V := R.trim Z Q t a) (le_iInf fun x => ?_)) le_rfl))
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 x.2)
  exact iInf_le_of_le n (mono (by positivity) (by linarith))

theorem Keeps.exists_trim (sat : ∀ a, Saturated (Z a)) (S : Finset (Deg H)) {B s : ℝ} (size : ∑ a ∈ S, R.dim a ≤ B) (p : 0 < η) (q : 0 < s) :
    ∃ t ∈ Set.Icc s (s * Real.exp (B / η)), ∀ a ∈ S, ∀ θ ≥ (0 : ℝ), Rk (R.trim Z Q t (a + θ • Q)) ((R.trim Z Q t a).map (Mx.lin (R.act a _ 1))) ≤
      .ofReal (R.dim (a + θ • Q) - Mx.rk (R.act a (a + θ • Q) 1) + η * θ / t) := by
  obtain ⟨t, m, calm⟩ := exists_near_uniformly_thick_quotient (φ := fun t => ∑ a ∈ S, length (R.trim Z Q t a)) (B := B) (fun _ _ l => Finset.sum_le_sum fun _ _ => length_mono (trim_mono l))
    (fun t ε p => by
      obtain ⟨e, z, small⟩ := exists_pos_mul_lt p S.card
      obtain ⟨θ, l, o⟩ := (((eventually_all_finset S).2 fun a _ => k.right (a := a) (t := t) cv big sat z).and self_mem_nhdsWithin).exists
      exact ⟨θ, o, (Finset.sum_le_sum l).trans (by simpa [Finset.sum_add_distrib] using small.le)⟩)
    (fun t => ⟨Finset.sum_nonneg fun _ _ => length_nonneg, size.trans' (Finset.sum_le_sum fun a _ =>
      length_mono (V := Mx.img (R.act a a 1)) fun _ m => ((Submodule.mem_iInf _).1 m ⟨_, lt_add_one _⟩).1)⟩) p q
  have z := (q.trans_le m.1).le
  refine ⟨t, m, fun a mem θ o => ?_⟩
  have one : 1 ∈ Y.all.sec ↑(a + θ • Q - a) := one_mem big o rfl
  rw [ENNReal.ofReal_add (sub_nonneg.2 (R.rk_le_right one)) (by positivity)]
  refine (Rk.triangle _ (R.trim Z Q t _ ⊓ Mx.img (R.act a (a + θ • Q) 1)) _).trans (add_le_add ((Rk.self_inf ..).trans_le ((Rk.mono_left fun _ m => ((mem_trim z).1 m).1).trans
    (Rk_eq_sub (Mx.img_le_img.2 ⟨_, (R.one_mul one).symm⟩)).le)) (((Rk.mono_left ?_).trans (Rk.map_le ..)).trans
      ((Rk_eq_sub (trim_mono (le_add_of_nonneg_right o))).trans_le (ENNReal.ofReal_le_ofReal ?_))))
  · rintro _ ⟨h, v, rfl⟩
    refine ⟨_, (mem_trim (add_nonneg z o)).2 ⟨⟨v, rfl⟩, fun x b l e => ?_⟩, by simp [R.mul_one one]⟩
    have f : b = a + θ • Q + (x - θ) • Q := e.trans (by module)
    rw [Mx.lin_apply, mulVec_mulVec, R.mul_one (one_mem big (by linarith) e), ← one_one big o (by linarith) f]
    exact ((mem_trim z).1 h).2 (by linarith) f
  exact (Finset.single_le_sum (f := fun a => length (R.trim Z Q (t + θ) a) - length (R.trim Z Q t a)) (fun _ _ => sub_nonneg.2 (length_mono (trim_mono (by linarith)))) mem).trans
    (by rw [Finset.sum_sub_distrib]; linarith [calm θ o])

end Rows

namespace Action
variable [Consts Y.C F] {A : Action G (emb Y.C F)} {Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)}

variable (A Z) in
structure IsSub : Prop where
  keeps : A.R.Keeps Z
  saturated (a : Deg H) : Saturated (Z a)
  invariant (a : Deg H) : Invariant (Z a)

variable (k : A.IsSub Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig Q) (p : 0 < t)
include k cv big p

theorem IsSub.trim : A.IsSub (A.R.trim Z Q t) := ⟨k.1.trim cv big p.le, fun _ => .iInf fun _ => Rows.saturated_before k.2, fun a g v m => (Submodule.mem_iInf _).2 fun θ =>
  have m := (Submodule.mem_iInf _).1 m θ
  ⟨Invariant.img (A.odd_one (A.R.one a)) g v m.1, (k.3 _).comap (A.odd_one (Rows.one_mem big (max_lt_iff.1 θ.2).2.le rfl)) g v m.2⟩⟩

theorem IsSub.plus_trim (h : X.IsBig H) (z : 0 < η) (dom : η • H.1 ≤ Q) (c : IsConvex a.1) : A.plus (A.R.trim Z Q t) a = A.R.trim Z Q t a := by
  have s := k.trim cv big p
  refine le_antisymm (fun v m => (Rows.mem_trim p.le).2 ⟨⟨v, (keeps_plus s.1 h).one c m⟩, fun θ b l e => ?_⟩) (le_plus s.1 h c)
  obtain ⟨x, lo, hi⟩ := exists_between l
  have q := mul_pos (sub_pos.2 hi) z
  have one : 1 ∈ Y.all.sec ↑(b - (a + ((θ - x) * η) • 𝐡 + x • Q)) := Y.all.one <| (smul_nonneg (sub_pos.2 hi).le (sub_nonneg.2 dom)).trans_eq
    (congrArg Subtype.val (by rw [e]; module : (θ - x) • (Q - η • 𝐡) = b - (a + ((θ - x) * η) • 𝐡 + x • Q)))
  have two : 1 ∈ Y.all.sec ↑(a + ((θ - x) * η) • 𝐡 + x • Q - _) := Rows.one_mem big (p.trans lo).le rfl
  have := k.1.all cv one (((Rows.mem_trim p.le).1 ((s.2 _).closure_eq.le (plus_le s.1 h c q rfl m))).2 lo rfl)
  rwa [Rows.mulVec_mul (fun g _ => G.add (v := x • Q) g (big.smul (p.trans lo)).convex) two one,
    Rows.mulVec_mul (fun g _ => G.up g q) (one_mem h q rfl) (Y.all.mul_mem_sub two one), _root_.mul_one, _root_.mul_one] at this

theorem IsSub.trim_mem (g : G a) (room : IsConvex (b - a - (d + 1) • (2 * t) • Q).1) (m : s ∈ Y.all.sec ↑(b - a)) : Rk ((A.R.trim Z Q t a).map (Mx.lin (A.R.act a b s))) (Z b) ≤
    (d + 1) • Rk (A.R.trim Z Q t (a + (2 * t) • Q)) ((A.R.trim Z Q t a).map (Mx.lin (A.R.act a _ 1))) :=
  (k.trim cv big p).1.skoda g (cv g) (big.smul (by positivity)).convex room m fun _ n => Rk.eq_zero <| by
    rintro _ ⟨_, ⟨v, h, rfl⟩, rfl⟩; exact k.1.all cv n (((Rows.mem_trim p.le).1 h).2 (by linarith) rfl)

end Action

end FormsAsCovers.Summit.Weak
