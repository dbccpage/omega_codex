import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.GraphRanks
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.LineSpecialisation
import Gln.GaussianModel.SteinbergForms.Local.SequenceConfigurations
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.Defs

noncomputable section

namespace SteinbergForms.Local.Choice
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set Theta Sections Sheets
open GaussianFoundations.Motives (Qbar)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Shtuka Roots)

variable [Datum] [SteinbergRankThree.Datum] (c : Choice) {σ : Scale} {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K]

def label (l : CM.Label) : ConfigurationLabel n c.𝔭.Addrˣ := (c.away l.1, c.mat l.1, Real.log (c.ratio l.1), l.2)

theorem continuous_label : Continuous c.label := by unfold label; fun_prop (disch := exact fun _ => (c.ratio_pos _).ne')

def family {I : Type} {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 K) (g : I → c.𝔭.Addrˣ) (z : I → Shtuka Cl n) (l : CM.Label) : Family V.K Address :=
  (c.tame σ).family V g z (c.label l)

variable (o : Fin n) (B b : GL (Fin n) ℚ_[ℓ]) {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)

def OnLine (x : CM.Label → Family P.V.K Address) : Prop := ∃ y : (Full D)ˣ → Family P.V.K Address,
  (∀ h, (c.tame σ).Lies o B (b * c.mat h) (c.ratio h) F (c.away h) (y h)) ∧ x = fun l => (y l.1).scale l.2

variable {F} in
theorem _root_.SteinbergForms.Local.tame_fibre (off : Off (range F.pt) Roots.up) : Tame (range fun m => linePt o B b (F.pt m)) := range_comp' _ F.pt ▸ tame_line off o B b

instance : Unbounded (uiter 𝒦 P.inner) := ⟨_, tendsto_natCast_atTop_atTop.comp (P.tendsto_fst.mono_right P.free)⟩

variable {F} in
theorem onLine_family (off : Off (range F.pt) Roots.up) : c.OnLine o B b F (c.family P.V (fun _ => 1) fun m => linePt o B b (F.pt m)) :=
  ⟨_, fun h => ((c.tame σ).converges_limit P.V _ (tame_fibre o B _ off) (c.ratio_pos h)).lies (c.ratio_pos h) off,
    funext fun l => by simp only [family, Sections.family, label, one_mul, translate_linePt, Real.exp_log (c.ratio_pos _)]⟩

theorem tendsto_modulus : Tendsto (fun j : ℕ => modulus (c.adele (B * stretch o (ℓ ^ j) * b))) atTop atTop := by
  have := B.det_ne_zero; have := b.det_ne_zero
  simp only [map_mul, modulus_adele, fun j : ℕ => det_stretch o (NeZero.ne ((ℓ : ℚ_[ℓ]) ^ j)), norm_pow, Padic.norm_p, inv_pow, inv_inv]
  exact ((tendsto_pow_atTop_atTop_of_one_lt SteinbergRankThree.Bop.one_lt).const_mul_atTop (by positivity)).atTop_mul_const (by positivity)

variable {c o B b F} {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {e : Maass.PPoint N.field K} {φ : Z} {y : Sheet N e φ 𝒦} {V : GL (Fin n) Qbar}

namespace OnLine
variable {x : CM.Label → Family P.V.K Address} (h : c.OnLine o B b F x) (T : Test k CM.Label Address) {s : ℝ}

def _root_.SteinbergForms.Theta.Test.loweredOrder (η : ℝ) (a : Fin T.m) : ℝ := T.order a - (T.label (T.factor a)).2.exp⁻¹ * η

omit [Tensor k] in
theorem _root_.SteinbergForms.Theta.Test.tendsto_perturbedOrder (s) : Tendsto T.loweredOrder (𝓝[s] 0) (𝓝 T.order) :=
  (Continuous.tendsto' (by unfold Test.loweredOrder; fun_prop) _ _ (by unfold Test.loweredOrder; simp)).mono_left nhdsWithin_le_nhds

omit [Tensor k] in
theorem farCount_perturbedOrder (η α W) : c.farCount (K := K) (T.reorder (T.loweredOrder η)) (c.adele (B * b)) α W = 1 - (c.tame σ).farRank ((T.scale Prod.snd).split.lower η) W
    (fun j => c.away (T.label j).1) (fun j => B * (b * c.mat (T.label j).1)) (fun j => c.ratio (T.label j).1 / ‖(B * (b * c.mat (T.label j).1)).1.det‖) α := by
  simp only [farCount_adele, mul_assoc]
  exact congrArg (fun ν => 1 - (c.tame σ).farRank ((T.scale Prod.snd).split.reorder ν) W _ _ _ α) (by simp [Test.loweredOrder, mul_sub])

variable {κ : Fin T.m → Type} [∀ a, Finite (κ a)] (m : ∀ a, GaussianFoundations.Mat (κ a) Unit) (Y : ∀ a, K.Sub (κ a)) {X : ∀ a, L.Sub (κ a)}
include h

theorem lt_graph' (mem : ∀ a, N.field (X a)) (l : s < (T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a)) : ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ᶠ j : ℕ in atTop, ∀ W,
    s < c.farCount (T.reorder (T.loweredOrder η)) (c.adele (B * stretch o (ℓ ^ j) * b)) (B.1 · o) W + ∑ a, dist (W a) ((Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) := by
  obtain ⟨x, h, rfl⟩ := h
  simp only [farCount_perturbedOrder]
  exact Sections.lt_graph (T.scale Prod.snd).split (x := fun j => x (T.label j).1) (fun _ => h _) (fun _ => c.ratio_pos _) y m Y mem l

theorem lt_graph (mem : ∀ a, N.field (X a)) (l : s < (T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a)) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop, ∀ W,
    s < c.farCount (T.reorder (T.loweredOrder η)) (c.adele (B * stretch o (ℓ ^ j) * b)) (B.1 · o) W + ∑ a, dist (W a) ((Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) :=
  mem_of_superset (Ioc_mem_nhdsGT one_half_pos) (h.lt_graph' T m Y mem l)

variable [Integers.Large L] (lines : y.FromLines)
include lines

theorem graph_lt (mem : ∀ a, N.field (X a)) (l : ((T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a)) < s) : ∀ᶠ η in 𝓝[<] 0, ∀ᶠ j : ℕ in atTop, ∀ W,
    c.farCount (T.reorder (T.loweredOrder η)) (c.adele (B * stretch o (ℓ ^ j) * b)) (B.1 · o) W < s + ∑ a, dist (W a) ((Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) := by
  obtain ⟨x, h, rfl⟩ := h
  simp only [farCount_perturbedOrder]
  exact Sections.graph_lt (T.scale Prod.snd).split (x := fun j => x (T.label j).1) (fun _ => h _) (fun _ => c.ratio_pos _) y m Y mem lines l

variable (d : c.IsAlgebraicDirection (V.1 0) (B.1 · o))
include d

theorem tendsto (mem : ∀ a, N.field (X a)) :
    Tendsto (fun j : ℕ => (T.config (c.adic K (c.adele (B * stretch o (ℓ ^ j) * b)) V)).count fun a => (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) atTop
      (𝓝 ((T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a))) := by
  have big := (c.tendsto_modulus o B b).eventually (eventually_big T)
  refine tendsto_order.2 ⟨fun s l => ?_, fun s l => ?_⟩ <;> obtain ⟨t, p, q⟩ := exists_between l
  on_goal 1 => obtain ⟨η, k, near⟩ := ((h.lt_graph T m Y mem q).and ((T.tendsto_perturbedOrder _).eventually (c.adic_near K T (sub_pos.2 p)))).exists
  on_goal 2 => obtain ⟨η, k, near⟩ := ((h.graph_lt T m Y lines mem p).and ((T.tendsto_perturbedOrder _).eventually (c.adic_near K T (sub_pos.2 q)))).exists
  all_goals
    filter_upwards [k, big] with j k big
    specialize k fun a => (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)
    simp only [d.farCount_eq (T.reorder (T.loweredOrder η)) _ (big _ rfl), dist_self, Finset.sum_const_zero] at k
    linarith [abs_le.1 (near (c.adele (B * stretch o (ℓ ^ j) * b)) V fun a => (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a))]

theorem continuous : ∀ Y : Fin T.m → P.V.K.Sub Unit, Continuous fun ν => ((T.reorder ν).config x).count Y := T.continuous_of_bot fun T => continuous_iff_continuousAt.2 fun ν =>
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (c.adic_near K (T.reorder ν) p).mono fun ν' k => by
    have t (ν) := h.tendsto (T.reorder ν) (κ := fun _ => Unit) (fun _ => 1) (fun _ => ⊥) lines d fun _ => N.field.top
    simpa using! le_of_tendsto' ((t ν').dist (t ν)) fun _ => k ..

theorem equiv {x' : (Full D)ˣ → Family P.V.K Address}
    (h' : ∀ g, (c.tame σ).Converges P.V (fun _ => c.away g) (fun m => levels o B (b * c.mat g) (c.ratio g) m.1 (F.pt m)) (x' g)) (l) {w} (p : 0 < w) :
    (x l w).Equiv (Family.scale (x' l.1) l.2 w) := by
  have cont := fun T : Test P.V.K CM.Label Address => h.continuous T lines d
  obtain ⟨x, h, rfl⟩ := h
  suffices HaveSameType (.id _) (.id _) x x' from Config.Equiv.comap (this.sameCounts l.1 (mul_pos l.2.exp_pos p)) _
  intro T
  have t := ((cont (T.relabel (·, 0)) T.mark).tendsto _).comp (Continuous.tendsto' (f := fun η a => T.order a - η) (by fun_prop) 0 T.order (by simp))
  replace t : Tendsto (fun η => (T.config (lower η fun l => (x l).scale 0)).count T.mark) (𝓝 0) (𝓝 (T.count (.id _) fun l => (x l).scale 0)) := t
  rw [show (fun l => (x l).scale 0) = x by unfold Family.scale; simp] at t
  have k {u v} := below_levels (u := u) (v := v) T.split (x := (x <| T.label ·)) (x' := (x' <| T.label ·)) (fun _ => h _) fun _ => h' _
  rw [← lower_zero x']
  exact le_antisymm (le_of_tendsto (t.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ico_mem_nhdsLT neg_one_lt_zero) fun _ i => ((k i.1 i.2 zero_le_one).1 T.mark).trans (add_zero _).le))
    (ge_of_tendsto (t.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ i => ((k (by simp) i.1 i.2).2 T.mark).trans (add_zero _).le))

end OnLine

theorem iterate_eq (j : ℕ) : (fun l : CM.Label => (c.adele (B * stretch o ℓ * B⁻¹) * l.1, l.2))^[j] = fun l => (c.adele (B * stretch o (ℓ ^ j) * B⁻¹) * l.1, l.2) := by
  rw [stretch_pow, ← conj_pow, map_pow]; generalize c.adele _ = g
  induction j <;> simp [*, Function.comp_def, pow_succ, mul_assoc, Function.id_def]

omit [Datum] [SteinbergRankThree.Datum] [Tensor k] in
theorem config_comp {Ω : Lin} [Tensor Ω] {Λ A : Type} (T : Test k Λ A) (x : Λ → Family Ω A) (ρ) : T.config (x ∘ ρ) = (T.relabel ρ).config x := (rfl)

theorem adic_comp (g) : c.adic K 1 V ∘ (fun l : CM.Label => (g * l.1, l.2)) = c.adic K g V := by funext l; simp only [Function.comp, adic, one_mul]

omit [Tensor k] in
theorem IsAlgebraicDirection.near_graph (d : c.IsAlgebraicDirection (V.1 0) (B.1 · o)) {x : (Full D)ˣ → _} (h : ∀ g, (c.tame σ).IsSection o B (B⁻¹ * c.mat g) (c.ratio g) (c.away g) (x g))
    (T : Test k CM.Label Address) (big : ∀ a, 1 ≤ modulus (T.label a).1) (Y) {ε : ℝ} (p : 0 < ε) : ∃ θ > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M →
      ∀ (E : WeakValuedExtension P.V.K) Y', ((T.config fun l => (x l.1 F).scale l.2).map E.emb).count Y' ≤
        (T.config (c.adic K 1 V)).count Y + ∑ a, ValuedField.distMod θ (Y' a) (E.emb (P.diag (Y a))) + ε := by
  have e := d.farCount_eq (g := c.adele 1) T Y (by simpa only [map_one, one_mul])
  rw [farCount_adele, map_one] at e; simp only [one_mul] at e
  simp only [add_right_comm _ _ ε]
  exact Sections.near_graph (T.scale Prod.snd).split (x := fun a => x (T.label a).1) (fun _ => h _) (by simpa only [mul_inv_cancel_left, c.ratio_div] using! big)
    (by simp only [mul_inv_cancel_left]; exact e.trans_lt (lt_add_of_pos_right _ p))

theorem IsAlgebraicDirection.exists_follows [Integers.Large L] (d : c.IsAlgebraicDirection (V.1 0) (B.1 · o)) (lines : y.FromLines) :
    ∃ x, y.Follows (fun l : CM.Label => (c.adele (B * stretch o ℓ * B⁻¹) * l.1, l.2)) (c.adic K 1 V) x ∧ ∀ {P : Power K 𝒦} (F : Fibre P), Off (range F.pt) Roots.up →
      ∀ l, ∀ w > 0, (c.family P.V (fun _ => 1) (fun m => linePt o B B⁻¹ (F.pt m)) l w).Equiv (x F l w) := by
  choose x h using fun g => (c.tame σ).exists_isSection K 𝒦 o B (B⁻¹ * c.mat g) (c.away g) (c.ratio_pos g)
  refine ⟨fun _ F l => (x l.1 F).scale l.2, ⟨fun F T _ _ m Y X mem => ?_, fun T ε p => ?_⟩,
    fun F off l w => (c.onLine_family o B B⁻¹ off).equiv lines d (fun g => (h g).converges F) l⟩
  · simp only [iterate_eq, adic_comp]
    exact OnLine.tendsto ⟨_, fun g => ((h g).converges F).lies_levels (c.ratio_pos g), rfl⟩ T m Y lines d mem
  filter_upwards [(c.tendsto_modulus o B B⁻¹).eventually (eventually_big T)] with j big Y
  specialize big _ rfl
  rw [iterate_eq]; generalize c.adele _ = g at big
  simp only [config_comp]
  exact d.near_graph h (T.relabel fun l => (g * l.1, l.2)) big Y p

end SteinbergForms.Local.Choice
