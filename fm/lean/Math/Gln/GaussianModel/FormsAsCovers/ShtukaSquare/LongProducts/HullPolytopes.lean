import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.AbstractHulls
import Gln.GaussianModel.AllRanks.CountingFunctions.HullLimits

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass Grand.Count Filter Topology HullFunction

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {S J : Type} [CommMonoid S] {Λ : ℝ}

variable (k S J) in
structure Model where
  𝒰 : Ultrafilter J
  val : S →* J → Sys Ω
  systems (X) : Systems k 𝒰 (val X)
  lift : (J → Sys Ω) → S
  val_lift {X} : Systems k 𝒰 X → ∀ᶠ n in 𝒰, val (lift X) n = X n

variable (S J) in
structure Pad where
  sys : S
  κ : J → ℝ
  pos (n) : 0 < κ n

@[simps] def Pad.mul (T : Pad S J) (B : S) (u : ℕ+) : Pad S J := ⟨T.sys * B, fun n => u * T.κ n, fun n => mul_pos (by simp) (T.pos n)⟩

namespace Model
variable (𝓜 : Model k S J) (g : HullFunction S) (T : Pad S J) (X : S)

def read : ℝ → ℝ := hullIn k 𝓜.𝒰 (𝓜.val (T.sys * X)) T.κ

def Parts : Prop := ∀ ⦃Y : J → Sys Ω⦄ ⦃K σ c Λ⦄, (∀ᶠ n in 𝓜.𝒰, (σ ≠ 0 → 𝓜.val K n = Y n) ∧ (Y n).IsSub k (𝓜.val (T.sys * X) n) ∧ (Y n).rank ≤ σ * (𝓜.val (T.sys * X) n).rank ∧
  (𝓜.val (T.sys * X) n).size - (Y n).size ≤ c * T.κ n * (𝓜.val (T.sys * X) n).rank) → 0 ≤ σ → 0 ≤ Λ → g X Λ ≤ σ * g K Λ + c

structure Pads (𝒜 : Submonoid S) (l : Filter (Pad S J)) : Prop where
  neBot : l.NeBot
  tendsto (X : S) {Λ : ℝ} : 0 ≤ Λ → Tendsto (𝓜.read · X Λ) l (𝓝 (g X Λ))
  small (X : S) {Λ : ℝ} : 0 ≤ Λ → Tendsto (fun T => g (T.sys * X) Λ) l (𝓝 (g X Λ))
  parts {s : Set S} : s.Countable → s ⊆ 𝒜 → ∀ᶠ T in l, ∀ X ∈ s, 𝓜.Parts g T X

def Doubles (𝒜 : Submonoid S) (V : S) : Prop :=
  ∃ G ∈ 𝒜, g.HullLe₂ G V ∧ g.HullLe₂ (V * V) (V * G) ∧ ∀ᶠ n in 𝓜.𝒰, (𝓜.val G n).size ≤ 2 * (𝓜.val G n).rank

structure IsBase (A s : Set S) : Prop where
  trivial : g.HullLe₂ T.sys 1
  read {X : S} {Λ : ℝ} : X ∈ s → 0 ≤ Λ → 𝓜.read T X Λ = g X Λ
  parts {X : S} : X ∈ s → X ∈ A → 𝓜.Parts g T X

theorem tendsto_read (l : 0 ≤ Λ) : Tendsto (fun n => (𝓜.val (T.sys * X) n).hull k (Λ * T.κ n) / T.κ n) 𝓜.𝒰 (𝓝 (𝓜.read T X Λ)) :=
  tendsto_hullIn (𝓜.systems _) T.pos l

theorem read_mul (B u) (l : 0 ≤ Λ) : 𝓜.read (T.mul B u) X Λ = 𝓜.read T (X * B) (Λ * u) / u := by
  rw [read, read, Pad.mul_sys, mul_assoc, mul_comm B, mul_comm Λ]
  exact hullIn_unit (𝓜.systems _) T.pos (by simp) l

variable {𝓜 g T X} {𝒜 : Submonoid S} {l : Filter (Pad S J)} {V : S}

theorem _root_.FormsAsCovers.Blur.Long.tendsto_bind {α β : Type*} {l : Filter α} {m : α → Filter β} {f : β → ℝ} {v : α → ℝ} {x}
    (a : ∀ᶠ i in l, Tendsto f (m i) (𝓝 (v i))) (b : Tendsto v l (𝓝 x)) : Tendsto f (l.bind m) (𝓝 x) :=
  tendsto_nhds.2 fun _ o e => eventually_bind.2 (by filter_upwards [a, b (o.mem_nhds e)] with _ a e using a (o.mem_nhds e))

theorem _root_.FormsAsCovers.Blur.Long.neBot_bind {α β : Type*} {l : Filter α} {m : α → Filter β} [l.NeBot] [∀ i, (m i).NeBot] : (l.bind m).NeBot :=
  ⟨fun e => by simpa only [eventually_const] using eventually_bind.1 (show ∀ᶠ _ in l.bind m, False by simp [e])⟩

theorem Parts.le {Y : J → Sys Ω} {θ : J → ℝ} {σ c} (p : 𝓜.Parts g T X) (y : ∀ᶠ n in 𝓜.𝒰, (Y n).IsSub k (𝓜.val (T.sys * X) n) ∧
      (𝓜.val (T.sys * X) n).size - (Y n).size ≤ θ n * T.κ n * (𝓜.val (T.sys * X) n).rank)
    (share : Tendsto (fun n => (Y n).rank / (𝓜.val (T.sys * X) n).rank) 𝓜.𝒰 (𝓝 σ)) (corank : Tendsto θ 𝓜.𝒰 (𝓝 c)) (l : 0 ≤ Λ) : g X Λ ≤ σ * g (𝓜.lift Y) Λ + c := by
  have s := ge_of_tendsto' share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  refine le_of_forall_pos_le_add fun _ e => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (g (𝓜.lift Y) Λ + 1)
  replace y := (y.and (corank.eventually_le_const (lt_add_of_pos_right c e))).mono fun n h =>
    h.1.imp_right (le_trans · (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 (T.pos n).le) (Sys.rank_nonneg _)))
  obtain z | z := 𝓜.𝒰.em fun n => 0 < (Y n).rank
  · refine (p (Y := Y) (K := 𝓜.lift Y) (σ := σ + ε) (c := c + ε) ?_ (by positivity) l).trans (by linarith)
    filter_upwards [y, 𝓜.systems (T.sys * X), share.eventually_le_const (lt_add_of_pos_right σ e),
      𝓜.val_lift (X := Y) (by filter_upwards [y, 𝓜.systems (T.sys * X), z] with n y using y.1.over)] with n y o s v
    exact ⟨fun _ => v, y.1, (div_le_iff₀ o.pos).1 s, y.2⟩
  · refine (p (Y := Y) (K := 1) (σ := 0) (c := c + ε) ?_ le_rfl l).trans (by nlinarith [g.nonneg (𝓜.lift Y) l])
    filter_upwards [y, z] with n y z using ⟨by simp, y.1, by simpa using z, y.2⟩

theorem exists_rows (two : ∀ j : ℕ, 𝓜.Doubles g 𝒜 (V ^ j)) (j a : ℕ) :
    ∃ G ∈ 𝒜, g.HullLe₂ G (V ^ (j * 2 ^ a)) ∧ g.HullLe₂ (V ^ (j * 2 ^ a)) (V ^ j * G) ∧ ∀ᶠ n in 𝓜.𝒰, (𝓜.val G n).size ≤ 2 ^ a * (𝓜.val G n).rank := by
  induction a with
  | zero => exact ⟨1, one_mem _, .of_dvd (one_dvd _), .of_eq (by simp), by simp⟩
  | succ a e =>
    obtain ⟨G, m, lo, hi, s⟩ := e
    obtain ⟨G', m', lo', hi', s'⟩ := two (j * 2 ^ a)
    rw [pow_succ, ← mul_assoc, mul_two, pow_add]
    refine ⟨G * G', mul_mem m m', lo.mul lo', hi'.trans (mul_assoc _ G G' ▸ hi.mul_right G'), ?_⟩
    filter_upwards [s, s'] with n s s'
    simp only [map_mul, Pi.mul_apply, Sys.size_mul, Sys.rank_mul]
    exact (mul_le_mul s s' (size_nonneg _) ((size_nonneg _).trans s)).trans_eq (by ring)

theorem Pads.freeze (p : 𝓜.Pads g 𝒜 l) (a : g.Concave V) (v : V ∈ 𝒜) (two : ∀ j : ℕ, 𝓜.Doubles g 𝒜 (V ^ j)) :
    𝓜.Pads (g.freeze V) 𝒜 ((hyperfilter ℕ : Filter ℕ).bind fun j => l.map (·.mul (V ^ j) j.toPNat')) := by
  have := p.neBot
  have pos : ∀ᶠ j in hyperfilter ℕ, 0 < j := hyperfilter_le_atTop_nat (eventually_gt_atTop 0)
  refine ⟨neBot_bind, fun X Λ z => tendsto_bind (pos.mono fun j q => ?_) (g.tendsto_freeze V X z), fun X Λ z => ?_, fun {s} c sub => eventually_bind.2 (pos.mono fun j q => ?_)⟩
  · simpa [Function.comp_def, read_mul _ _ _ _ _ z, q] using (p.tendsto (X * V ^ j) (Λ := Λ * j) (by positivity)).div_const j
  · refine tendsto_order.2 ⟨fun c o => .of_forall fun _ => o.trans_le (HullFunction.dvd _ (dvd_mul_left ..) z), fun c o => eventually_bind.2 ?_⟩
    filter_upwards [pos, (g.tendsto_freeze V X z).eventually_lt_const o] with j q o
    refine eventually_map.2 ((((p.small _ (by positivity)).div_const _).eventually_lt_const o).mono fun T o => ?_)
    rw [← mul_assoc] at o
    exact ((a.freeze_le _ z q).trans_lt o).trans_le' (by simpa using (a.frozen.pow j).mul_left T.sys X z)
  choose G m lo hi size using exists_rows two j
  refine eventually_map.2 ((p.parts (Set.countable_iUnion fun a => c.image (· * V ^ j * G a))
    (Set.iUnion_subset fun a => Set.image_subset_iff.2 fun X x => mul_mem (mul_mem (sub x) (pow_mem v j)) (m a))).mono fun T parts X x Y K σ c Λ k s z => ?_)
  refine ge_of_tendsto (((g.tendsto_freeze V K z).const_mul σ).add_const c) (pos.mono fun i r => ?_)
  have big : i ≤ j * 2 ^ i := i.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ q)
  have anti := a.anti K le_rfl z r big
  simp only [zero, sub_zero, zero_add] at anti
  have z' : 0 ≤ Λ * (j * 2 ^ i : ℕ) := by positivity
  have := parts _ (Set.mem_iUnion.2 ⟨i, X, x, rfl⟩) (Y := Y * 𝓜.val (G i)) (K := K * G i) (c := c * (j * 2 ^ i : ℕ)) ?_ s z'
  · grw [a.freeze_le X z (r.trans_le big), ((hi i).mul_left X).le z', ← mul_assoc, this, ((lo i).mul_left K).le z', ← anti]
    exact le_of_eq (by field_simp)
  filter_upwards [k, size i, 𝓜.systems (G i)] with n ⟨same, sub, rank, corank⟩ size o
  rw [show T.sys * (X * V ^ j * G i) = (T.mul (V ^ j) j.toPNat').sys * X * G i by simp only [Pad.mul_sys]; ac_rfl]
  simp only [map_mul _ _ (G i), Pi.mul_apply, Sys.rank_mul, Sys.size_mul]
  refine ⟨fun z => by rw [same z], sub.mul_right o.source, by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right rank o.pos.le, ?_⟩
  rw [← sub_mul]
  exact (mul_le_mul corank size (size_nonneg _) ((sub_nonneg.2 sub.size_le).trans corank)).trans_eq (by simp [q]; ring)

theorem Pads.level (p : 𝓜.Pads g 𝒜 l) {F : ℕ → S} (a : ∀ i, g.Concave (F i)) (v : ∀ i, F i ∈ 𝒜) (two : ∀ i, ∀ j : ℕ, 𝓜.Doubles g 𝒜 (F i ^ j)) (d e) :
    ∃ l', 𝓜.Pads (g.level F d e) 𝒜 l' ∧ ∀ P : Pad S J → Prop, (∀ B ∈ Submonoid.closure (F '' .Ico e d), ∀ u, ∀ᶠ T in l, P (T.mul B u)) → ∀ᶠ T in l', P T := by
  refine level_induction (P := fun e g => ∃ l', 𝓜.Pads g 𝒜 l' ∧ ∀ P : Pad S J → Prop,
      (∀ B ∈ Submonoid.closure (F '' .Ico e d), ∀ u, ∀ᶠ T in l, P (T.mul B u)) → ∀ᶠ T in l', P T)
    (fun _ _ => ⟨l, p, fun P h => by simpa [Pad.mul] using h 1 (one_mem _) 1⟩) (fun e o h => ?_) e
  obtain ⟨l', p, h⟩ := h
  refine ⟨_, p.freeze (a e).level (v e) fun j => (two e j).imp fun _ h => ⟨h.1, h.2.1.level, h.2.2.1.level, h.2.2.2⟩,
    fun P q => eventually_bind.2 (.of_forall fun j => eventually_map.2 (h _ fun B m u => ?_))⟩
  simpa [Pad.mul, mul_assoc] using q (B * F e ^ j) (mul_mem (Submonoid.closure_mono (by gcongr; simp) m) (pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem F (Set.left_mem_Ico.2 o))) j)) (j.toPNat' * u)

variable (S) in
def lists : Filter (Set S) where
  sets := {U | ∃ s : Set S, s.Countable ∧ ∀ t, t.Countable → s ⊆ t → t ∈ U}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset h l := h.imp fun _ h => ⟨h.1, fun t c s => l (h.2 t c s)⟩
  inter_sets := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.union c', fun t c s => ⟨h t c (Set.union_subset_iff.1 s).1, h' t c (Set.union_subset_iff.1 s).2⟩⟩

instance : (lists S).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨s, c, h⟩ => ⟨s, h s c le_rfl⟩

omit [CommMonoid S] in
theorem eventually_lists {s : Set S} (c : s.Countable) : ∀ᶠ t in lists S, t.Countable ∧ s ⊆ t := ⟨s, c, fun _ => .intro⟩

theorem exists_pads {P : S → Prop} {A} (b : ∀ s : Set S, s.Countable → ∃ T, 𝓜.IsBase g T A s ∧ P T.sys) (fin : ∀ X ∈ 𝒜, X ∈ A) :
    ∃ l, 𝓜.Pads g 𝒜 l ∧ (∀ X, ∀ᶠ T in l, ∀ Λ ≥ 0, 𝓜.read T X Λ = g X Λ) ∧ ∀ᶠ T in l, g.HullLe₂ T.sys 1 ∧ P T.sys := by
  have : Nonempty (Pad S J) := ⟨1, 1, by simp⟩
  choose! T b p using b
  have e (X) := (eventually_lists (Set.countable_singleton X)).mono fun s h => And.intro (b s h.1) (h.2 rfl)
  exact ⟨(lists S).map T, ⟨inferInstance, fun X Λ l => tendsto_map' (tendsto_const_nhds.congr' ((e X).mono fun _ h => (h.1.read h.2 l).symm)),
    fun X Λ l => tendsto_map' (tendsto_const_nhds.congr' ((e X).mono fun _ h => (g.dvd (dvd_mul_left ..) l).antisymm (by simpa using h.1.trivial X l))),
    fun c a => eventually_map.2 ((eventually_lists c).mono fun t h X m => (b t h.1).parts (h.2 m) (fin X (a m)))⟩,
    fun X => eventually_map.2 ((e X).mono fun _ h _ => h.1.read h.2), eventually_map.2 ((eventually_lists Set.countable_empty).mono fun s h => ⟨(b s h.1).trivial, p s h.1⟩)⟩

end Model
end FormsAsCovers.Blur.Long
