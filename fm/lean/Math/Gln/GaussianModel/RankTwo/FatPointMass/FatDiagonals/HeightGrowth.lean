import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.RigidQuotients
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.SubmoduleFamily
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.Main

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} (T : MovingFatPoint₂ O B u) (Z : ℕ → (Fun K.k).Sub Unit) {X : ℕ → Sys (Fun K.k)} {S : ℕ → Set Site} {μ H x : ℝ}

def Light (v : ℝ) : Prop := ∀ᶠ n in hyperfilter ℕ, exc (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ Z n) ≤ v * (T.pt n).mass

def Low (H : ℝ) : Prop := ∀ i, ∀ Λ ≥ 0, ∀ᶠ n in hyperfilter ℕ,
  cost (K.S.V.height i) (Λ * (K.scaled u).unit n) ((T.pt n).value ⊤ ⊥ ⊔ Z n) ≤ H * ((T.pt n).mass * (K.scaled u).unit n)

def LowAt (S : ℕ → Set Site) (X : ℕ → Sys (Fun K.k)) (H : ℝ) : Prop := ∀ N A : ℕ → (Fun K.k).Sub Unit, (∀ n, sys (N n) (A n) = X n) →
  (∀ n, On ((T.pt n).sites ∪ S n)ᶜ (N n) ∧ On ((T.pt n).sites ∪ S n)ᶜ (A n)) → ∀ i, ∀ Λ ≥ 0, ∀ᶠ n in hyperfilter ℕ,
    cost (K.S.V.height i) (Λ * (K.scaled u).unit n) ((T.pt n).value (N n) (A n) ⊔ Z n ⊓ N n) ≤ H * ((T.pt n).mass * exc (N n) (A n) * (K.scaled u).unit n)

variable {T Z}

theorem exists_off (X : ℕ → Sys (Fun K.k)) (c : ∀ n, (S n).Countable) : ∃ N A : ℕ → _, (∀ n, sys (N n) (A n) = X n) ∧ ∀ n, On (S n)ᶜ (N n) ∧ On (S n)ᶜ (A n) := by
  choose N A T _ d a b e using fun n => (X n).exists_off (c n)
  exact ⟨N, A, e, fun n => ⟨On.compl (a n) (d n), On.compl (b n) (d n)⟩⟩

theorem Submod.eventually_preserves (M : Submod O B u) (x : Plain u X) :
    ∀ᶠ T in fatPointFilter O B u, ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, (T.pt n).Preserves ε (M.S n) (M.Z T n) (X n) := by
  filter_upwards [eventually_countable_forall.2 fun m : ℕ => eventually_curry_iff.1 (M.preserves x m.one_div_pos_of_nat)] with T h ε e
  obtain ⟨m, l⟩ := exists_nat_one_div_lt e
  exact (h m).mono fun _ h => h.mono l.le

theorem exists_mass (one : T.Line 1) (Z : ℕ → (Fun K.k).Sub Unit) :
    ∃ μ ∈ Set.Icc 0 2, Tendsto (fun n => exc (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ Z n) / (T.pt n).mass) (hyperfilter ℕ) (𝓝 μ) := by
  refine isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (mem_map.2 (mem_of_superset (one.good.gen 1 one_pos) fun n g => ?_))
  have := (Pt.Gen.bounds (p := T.pt n) (N := ⊤) (A := ⊥) g (Class.top _) le_rfl).1
  refine ⟨div_nonneg (exc_nonneg ..) (T.pt n).mass_pos.le, (div_le_iff₀ (T.pt n).mass_pos).2 ((excess_mono₃ le_rfl le_sup_left).trans ?_)⟩
  simpa [two_mul] using this

theorem eventually_abs_le {α : Type*} {f g : α → ℝ} {l : Filter α} (t : Tendsto (fun n => f n / g n) l (𝓝 μ)) (p : ∀ n, 0 < g n) {ε} (e : 0 < ε) :
    ∀ᶠ n in l, |f n - μ * g n| ≤ ε * g n := (Metric.tendsto_nhds.1 t ε e).mono fun n h => by
  rw [Real.dist_eq, div_sub' (p n).ne', abs_div, abs_of_pos (p n), div_lt_iff₀ (p n), mul_comm] at h; exact h.le

theorem lowAt_of_tendsto_zero (z : ∀ n, (T.pt n).Holds (S n) (Z n)) (x : T.Line X) (pos : 0 < H)
    (t : Tendsto (fun n => exc (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ Z n) / (T.pt n).mass) (hyperfilter ℕ) (𝓝 0)) : LowAt T Z S X H := fun N A eq o i Λ l => by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt pos (3 * Λ)
  filter_upwards [eventually_abs_le t (fun n => (T.pt n).mass_pos) e, x.good.gen ε e] with n m (g : (T.pt n).Gen ε _)
  have ⟨_, _⟩ := o n
  have ⟨c, _, _, le⟩ := z n
  rw [← eq] at g
  have := g.source; have := g.kernel
  obtain ⟨b, t, _⟩ := (T.pt n).exists_basis g.source g.kernel ((T.pt n).countable.union c)
  have l' := (K.scaled u).mul_unit_nonneg_for_price l n
  refine (cost_tiltedHeight_le_excess _ l' (Class.inf _ (T.pt n).part_mem g.source) (by member T.pt n) (sup_le (T.tight n g.source _) (inf_le_inf_right _ le))).trans ?_
  have up : exc ((T.pt n).part ⊓ b) ((T.pt n).value (N n) (A n) ⊔ Z n ⊓ N n) ≤ rk b * exc (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ Z n) := by
    refine excess_tensor_le (by apart) (by apart) le_rfl ?_
    rw [Indep.sup_inf (by apart) (by apart)]
    exact sup_le_sup ((T.pt n).value_one_le g.source g.kernel t.le) (inf_le_inf_left _ t.le)
  have := rk_nonneg b
  rw [zero_mul, sub_zero] at m
  grw [excess_le_excess_sup_add₂ _ ((T.pt n).part ⊓ b), up, le_of_abs_le m, t.rk, (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)).trans (g.spans g.source t.mem le_rfl t.le t.span)]
  linarith [mul_le_mul_of_nonneg_right lt.le (mul_pos (mul_pos (T.pt n).mass_pos g.pos) ((K.scaled u).unit_pos n)).le]

variable (z : ∀ n, (T.pt n).Holds (S n) (Z n)) (pos : 0 < μ)

def points : Points (K.scaled u) := ⟨fun n => (z n).divide pos, fun n => (exists_gives ((z n).divide pos)).choose, fun _ => Exists.choose_spec _⟩

theorem good_points (t : Tendsto (fun n => exc (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ Z n) / (T.pt n).mass) (hyperfilter ℕ) (𝓝 μ)) (low : Low T Z H) (one : T.Line 1)
    (s₁ : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, (T.pt n).Preserves ε (S n) (Z n) 1) (x : T.Line X) (s : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, (T.pt n).Preserves ε (S n) (Z n) (X n)) :
    letI φ := points z pos; φ.Good X ∧ ∀ i, (K.scaled u).deg (φ.jets 1) i ≤ H / μ ∧
      (K.scaled u).deg (φ.jets X) i ≤ (K.scaled u).deg (T.jets X) i / μ + (K.scaled u).deg (φ.jets 1) i := by
  have gen {X} (x : T.Line X) (s : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, (T.pt n).Preserves ε (S n) (Z n) (X n)) (ε) (e : ε > 0) :
      ∀ᶠ n in hyperfilter ℕ, ((z n).divide pos).Gen ε (X n) := by
    replace e := exists_split e (4 / μ); obtain ⟨ε, rfl, e⟩ := e
    filter_upwards [x.good.gen ε e, one.good.gen ε e, s ε e, eventually_abs_le t (fun n => (T.pt n).mass_pos) e] with n a b c d
    exact div_mul_eq_mul_div 4 μ ε ▸ Pt.Gen.divide (p := T.pt n) a b (z n) c pos d
  obtain ⟨o₁, t₁⟩ := cost_tendsto_tiltedHeight_jets (φ := points z pos) (N := ⊤) (A := ⊥) (gen one s₁) (fun n => (T.tight n).divide (z n) pos) (fun _ => rfl) fun _ => ⟨Class.top _, Class.bot _⟩
  simp only [points, Pi.top_apply, Pi.bot_apply, Pt.Holds.divide_value, Pt.Holds.divide_mass, inf_top_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at t₁
  obtain ⟨r₁, d₁⟩ := o₁.rational (a := fun _ => H / μ) fun i Λ => le_of_tendsto (t₁ i Λ.cast_nonneg) <| (low i Λ Λ.cast_nonneg).mono fun n h => by
    have := (T.pt n).mass_pos; have := (K.scaled u).unit_pos n
    rw [div_div, div_le_iff₀ (by positivity)]
    exact h.trans_eq (by field_simp)
  obtain ⟨N, A, eq, off⟩ := exists_off X fun n => (T.pt n).countable.union (z n).1
  obtain ⟨o, t₂⟩ := cost_tendsto_tiltedHeight_jets (φ := points z pos) (gen x s) (fun n => (T.tight n).divide (z n) pos) eq off
  obtain ⟨-, t₃⟩ := cost_tendsto_tiltedHeight_jets (φ := T.points) x.good.gen T.tight eq fun n => show On (T.pt n).sitesᶜ _ ∧ On (T.pt n).sitesᶜ _ from
    ⟨by sites [(off n).1], by sites [(off n).2]⟩
  refine (o.rational (a := fun i => (K.scaled u).deg (T.jets X) i / μ + (K.scaled u).deg ((points z pos).jets 1) i) fun i Λ => ?_).elim
    fun r d => ⟨⟨gen x s, r⟩, fun i => ⟨d₁ i, d i⟩⟩
  have l : (0 : ℝ) ≤ Λ := Λ.cast_nonneg
  grw [← x.rational_jets.tilt_le i Λ, ← r₁.tilt_le i Λ]
  refine Degree.le_of_small (fun ε => (K.scaled u).tilt (T.jets X) i Λ / μ + (K.scaled u).tilt ((points z pos).jets 1) i Λ + Λ * ε / μ) fun ε e =>
    le_of_tendsto_of_tendsto (t₂ i l) ((((t₃ i l).div_const μ).add (t₁ i l)).add_const _) ?_
  filter_upwards [s ε e, x.rational.over] with n s o
  rw [← eq] at s o
  have := (T.pt n).mass_pos; have := (K.scaled u).unit_pos n; have := (Sys.over_sys.1 o).2.2
  have le := cost_tiltedHeight_le_fatPoint_colength (K.S.V.height i) ((K.scaled u).mul_unit_nonneg_for_price l n) o (z n) s (off n).1 (off n).2
  change cost (K.S.V.height i) _ ((T.pt n).value _ _ ⊔ _) / (μ * (T.pt n).mass * _) / _ ≤
    cost (K.S.V.height i) _ ((T.pt n).value _ _) / ((T.pt n).mass * _) / _ / _ + cost (K.S.V.height i) _ _ / _ / _ + _
  grw [le]
  exact le_of_eq (by field_simp)

theorem exists_deg_le (O : Origin K) (B : Ball) (h : O.Small B) : ∃ C ≥ 0, ∀ {u} {T : MovingFatPoint₂ O B u} {X} {x : ℝ}, T.Line X → 1 ≤ x → (∀ k, (K.scaled u).deg X k ≤ x) →
    ∀ i, (K.scaled u).deg (T.jets X) i ≤ C * x ^ 2 := by
  have w := h.weight_pos
  refine ⟨(‖(K.S.cls (O.prod B.members)).1‖ + 2) ^ 3 / O.weight B, by positivity, fun {u T X x} h x1 l i => ?_⟩
  have lo := (Surf.nef_cls (S := K.S) (O.prod B.members)).fst_nonneg
  have one := h.deg_jets_le i
  have two := h.vol_le
  generalize (K.S.cls (O.prod B.members)).1 = d at *
  have hi (k) : d k ≤ ‖d‖ := (le_abs_self _).trans (norm_le_pi_norm d k)
  have vol : T.vol X ≤ ∏ _k : Fin 2, (‖d‖ + 2) * x := two.trans <| by
    gcongr with k
    exacts [fun k _ => by linarith [lo k, (K.scaled u).deg_nonneg X k], by nlinarith [hi k, l k, norm_nonneg d]]
  have := lo i
  grw [one, vol, Fin.prod_const, (hi i).trans (le_add_of_nonneg_right zero_le_two)]
  exact le_of_eq (by ring)

variable (O B u) in
def Grows (F : ℕ → Sys (Fun K.k)) (d C : ℝ) : Prop := ∀ (M : Submod O B u) {Q E b}, (K.scaled u).Line Q → (∀ i, (K.scaled u).deg Q i ≤ d) →
  (K.scaled u).Box E b → (∀ i, b i < 1) → ∀ᶠ T in fatPointFilter O B u, ∀ {v H} {m : ℕ}, 0 < m → Light T (M.Z T) v → Low T (M.Z T) H →
    LowAt T (M.Z T) M.S (Q * (E * F ^ m)) (H + C * (v * m + √m))

theorem eventually_grows (O : Origin K) : ∀ᶠ B in atTop, ∀ u (f : Fin 2 → _), Tendsto u (hyperfilter ℕ) atTop → (∀ k, (K.scaled u).Box (f k) (Pi.single k 1)) →
    ∀ d ≥ 0, ∃ C > 0, Grows O B u (f 0 * f 1) d C := by
  obtain ⟨M₀, -, blocks⟩ := exists_block O (ε := 1 / 2000) (by norm_num)
  filter_upwards [blocks, O.eventually_small] with B blocks small u f top box d d0
  choose w t Y G W y block e rigid using blocks K K.id u top
  choose s count boxes supplies using fun a => ((block a).mono (le_max_left M₀ 3)).exists_supplies box
  obtain ⟨C, C0, square⟩ := exists_deg_le O B small
  set P := (1000 * phaseConst (1 / 2000) (max M₀ 3)) ^ 3
  have P0 : 0 ≤ P := by unfold P phaseConst; positivity
  set D := C * (d + 2) ^ 2 + 2
  refine ⟨17 + (P + 1) * D, by positivity, fun M Q E b q dq bE lE => ?_⟩
  let 𝓛 := Submonoid.closure (insert E (⋃ a, insert (Y a ^ e a) (s a)))
  have line : ∀ X ∈ 𝓛, (K.scaled u).Line X := fun _ => Submonoid.closure_induction (by
    simp only [Set.forall_mem_insert, Set.mem_iUnion, forall_exists_index]
    exact ⟨bE.line, fun X a m => m.elim (· ▸ (y a).pow _) fun m => (boxes a X m).elim fun _ h => h.line⟩) .one fun _ _ _ _ => .mul
  have all (X) (x : (K.scaled u).Line X) := (fatPointFilter_line (O := O) (B := B) x).and (M.eventually_preserves (.line x))
  have countable : (𝓛 : Set (ℕ → Sys (Fun K.k))).Countable := by
    have := ((Set.countable_iUnion fun a => (count a).insert (Y a ^ e a)).insert E).to_subtype
    unfold 𝓛; rw [Submonoid.closure_eq_mrange]; exact Set.countable_range (ι := List _) _
  filter_upwards [M.holds, all 1 .one, (eventually_countable_ball countable).2 fun X m => all _ (q.mul (line X m)),
    eventually_all.2 fun a => fatPointFilter_line (y a)] with T z one all serves v H m m0 light low
  obtain ⟨μ, ⟨μ0, μ2⟩, lim⟩ := exists_mass one.1 (M.Z T)
  have μv : μ ≤ v := le_of_tendsto lim (light.mono fun n => (div_le_iff₀ (T.pt n).mass_pos).2)
  have v0 := μ0.trans μv
  obtain rfl | pos := μ0.eq_or_lt
  · obtain ⟨n, h⟩ := (low 0 0 le_rfl).exists
    have := nonneg_of_mul_nonneg_left ((cost_tiltedHeight_nonneg _ (by simp) _).trans h) (mul_pos (T.pt n).mass_pos ((K.scaled u).unit_pos n))
    have s := supplies 0 𝓛 fun _ m => Submonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨0, .inr m⟩))
    exact lowAt_of_tendsto_zero z (all _ (𝓛.mul_mem (Submonoid.subset_closure (.inl rfl)) (𝓛.pow_mem (𝓛.mul_mem (s.axis 0) (s.axis 1)) m))).1 (by positivity) lim
  have good (X) (m : X ∈ 𝓛) := good_points z pos lim low one.1 one.2 (all X m).1 (all X m).2
  set φ := points z pos
  obtain ⟨Q', ov, same⟩ : ∃ Q' : ℕ → Sys (Fun K.k), (∀ n, (Q' n).Over K.S.V.const K.S.V.field) ∧ ∀ᶠ n in hyperfilter ℕ, Q' n = Q n := by
    classical exact ⟨fun n => if (Q n).Over K.S.V.const K.S.V.field then Q n else 1, fun n => by dsimp only; split_ifs <;> simp [*], Eventually.mono q.over fun _ => (ite_eq_left ·)⟩
  choose N A U cU off oN oA eq using fun n => (Q' n).exists_off (φ.pt n).countable
  simp only [← eq] at ov same
  let ψ : Points (K.scaled u) := ⟨_, _, fun n => (φ.gives n).mul (cU n) (off n) (oN n) (oA n) (ov n)⟩
  have jets (X) : ∀ᶠ n in (K.scaled u).𝒰, φ.jets (Q * X) n = ψ.jets X n := same.mono fun n e => congr(φ.J n ($e.symm * X n))
  have ready : ψ.Ready 𝓛 f (1 / 2000) (max M₀ 3) := by
    refine ⟨by norm_num, by norm_num, le_max_right .., fun X m => ⟨fun ε p => ?_, (good X m).1.2.congr (jets X)⟩, fun a => ?_⟩
    · filter_upwards [(good X m).1.1 ε p, same, (line X m).over] with n g e o
      exact Pt.Gen.mul (cU n) (off n) (oN n) (oA n) (ov n) (e ▸ g) o
    have s := supplies a 𝓛 fun _ m => Submonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨a, .inr m⟩))
    have m : Y a ^ e a ∈ 𝓛 := Submonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨a, .inl rfl⟩))
    refine ⟨_, _, _, _, _, s, fun η p => ?_, m⟩
    replace p := exists_split p 3; obtain ⟨η, rfl, p⟩ := p
    filter_upwards [rigid a T (serves a) (min η (η * μ)) (by positivity), (good _ (𝓛.mul_mem m s.source)).1.1 η p, same, (line _ m).over] with n r g e o
    exact rigid_mul (rigid_divide (p := T.pt n) r o (z n) pos (min_le_left ..) (min_le_right ..)) o (by rwa [e, mul_assoc]) (cU n) (off n) (oN n) (oA n) (ov n)
  have within : Within (K.scaled u) 𝓛 f (fun _ => m) (E * (f 0 * f 1) ^ m) :=
    ⟨E, Submonoid.subset_closure (.inl rfl), b, fun _ => m, bE, lE, fun _ => le_rfl, by rw [mul_pow]⟩
  have bound {X x} (x1 : 1 ≤ x) (m : X ∈ 𝓛) (l : ∀ k, (K.scaled u).deg X k ≤ x + 1) (i) :
      (K.scaled u).deg (φ.jets (Q * X)) i ≤ (K.scaled u).deg (φ.jets 1) i + D / μ * x ^ 2 := by
    have := square (all X m).1 (x := (d + 2) * x) (by nlinarith) (fun k => by rw [Varieties.deg_mul q.rational (line X m).rational]; nlinarith [dq k, l k]) i
    grw [((good X m).2 i).2, this]
    have : 0 ≤ 2 * x ^ 2 / μ := by positivity
    linear_combination this
  intro N A eq off i Λ l
  have g := (good _ (ready.mem within)).1
  have g₁ := (good_points z pos lim low one.1 one.2 one.1 one.2).1
  have mono := (g₁.incl (Y := Q * 1) (by rw [one_mul]; exact (good 1 𝓛.one_mem).1) (by simpa using q.over)).deg_le g₁.2.over
    (by rw [one_mul]; exact (good 1 𝓛.one_mem).1.2) i
  have tails := ready.deg_le (K := D / μ) (i := i) ((one_le_div pos).2 (le_add_of_nonneg_of_le (by positivity) μ2)) (fun x x1 X w => by
    obtain ⟨b, h, l⟩ := w.box box
    rw [← Varieties.deg_congr (jets _), ← Varieties.deg_congr (jets _)]
    rw [one_mul] at mono
    linarith [bound x1 (ready.mem w) (h.even.deg_eq ▸ l) i]) (Nat.one_le_cast.2 m0) within
  rw [← Varieties.deg_congr (jets _), ← Varieties.deg_congr (jets _)] at tails
  grw [bound le_rfl 𝓛.one_mem (by simp), ((good 1 𝓛.one_mem).2 i).1] at tails
  have lt : (K.scaled u).tilt (φ.jets (Q * (E * (f 0 * f 1) ^ m))) i Λ < (H + (17 + (P + 1) * D) * (v * m + √m)) / μ := by
    have : 1 ≤ √m := Real.one_le_sqrt.2 (Nat.one_le_cast.2 m0)
    have D0 : 0 ≤ D := by positivity
    refine ((g.2.over.tilt_le_of_nat (g.2.tilt_le i) l).trans tails).trans_lt ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right μv m.cast_nonneg, show 0 ≤ (1 + (P + 1) * D) * (v * m) by positivity]
  filter_upwards [((cost_tendsto_tiltedHeight_jets g.1 (fun n => (T.tight n).divide (z n) pos) eq off).2 i l).eventually_le_const lt, g.over] with n h o
  rw [← eq] at o
  have := (T.pt n).mass_pos; have := (K.scaled u).unit_pos n; have := (Sys.over_sys.1 o).2.2
  change _ / (μ * (T.pt n).mass * _) / _ ≤ _ at h
  rw [div_div, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by field_simp)

end RankTwoForms.Diagonals
