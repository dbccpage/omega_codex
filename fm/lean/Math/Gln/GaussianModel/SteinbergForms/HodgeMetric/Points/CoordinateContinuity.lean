import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateConvergence
import Gln.GaussianModel.SteinbergForms.Local.GoodPoints
import Gln.GaussianModel.SteinbergForms.Theta.Types

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations hiding Unbounded
open GaussianFoundations.Galois RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta Local
open Maass (HasLim Scale IsRich)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka Roots)

variable {k K L : Lin} [Tensor k] [Tensor K] [Tensor L] {A Λ : Type}

abbrev single (l : Λ) {w : ℝ} (p : 0 < w) {m : ℕ} (q : Fin m → A × ℝ) (Y : Fin m → k.Sub Unit) : Test k Λ A :=
  ⟨1, fun _ => l, fun _ => w, fun _ => p, m, fun _ => 0, fun a => (q a).1, fun a => (q a).2, Y⟩

theorem count_single (l : Λ) {w : ℝ} (p : 0 < w) {m : ℕ} (q : Fin m → A × ℝ) (Y : Fin m → k.Sub Unit) (x : Λ → Family K A) (Z) :
    ((single l p q Y).config x).count Z = ((x l w).comap q).count Z :=
  ((Config.Apart.join_equiv (c := fun _ : Fin 1 => x l w) Subsingleton.pairwise) (fun a => (0, q a)) Z).symm.trans
    (Config.equiv_of_ker (c := (Config.join fun _ : Fin 1 => x l w).comap (0, ·)) (c' := x l w) rfl q Z)

def Steady (x : Family K A) : Prop := ∀ w > 0, ∀ a ν, Tendsto (fun η => exc ((x w).ker (a, ν - η)) ((x w).ker (a, ν))) (𝓝 0) (𝓝 0)

theorem steady_of_continuous_of_sameTests {j : SitedFieldEmbedding k K} {j' : SitedFieldEmbedding k L} [TopologicalSpace Λ] {X : Λ → Family L A} {x} (c : Family.Continuous j' X) (h : HaveSameType j' j X x) (l) :
    Steady (x l) := fun w p a ν => by
  have (μ : ℝ → ℝ) (d : Continuous μ) : Continuous fun η => rk ((x l w).ker (a, ν - η) ⊓ (x l w).ker (a, μ η)) := by
    refine ((c (single l p (m := 2) (fun _ => (a, ν)) fun _ => ⊥)).comp (f := fun η => (fun _ => (l, Real.log w), ![ν - η, μ η])) (by fun_prop)).congr fun η =>
      (h _).trans ((count_single l (Real.exp_pos (Real.log w)) (fun i => (a, ![ν - η, μ η] i)) (fun _ => (⊥ : k.Sub Unit)) x _).trans ?_)
    rw [Config.count_eq (by simp [Config.Off]), Real.exp_log p]; congr 1; ext; simp
  simpa [excess_eq_rank_sub_rank_inf₂] using ((this (ν - ·) (by fun_prop)).fun_sub (this (fun _ => ν) continuous_const)).tendsto 0

theorem Steady.of_scale {x : Family K A} {t} (h : Steady (x.scale t)) : Steady x := fun w p a ν => by
  simpa [Family.scale, Function.comp_def, mul_sub, mul_div_cancel₀] using
    (h (w / t.exp) (by positivity) a (ν / t.exp)).comp ((continuous_id.div_const t.exp).tendsto' 0 0 (by simp))

variable [SteinbergRankThree.Datum] {n : ℕ} {σ : Scale} {H Δ ι I J : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  {𝒮 : Sections σ A toH mat} [ValuedField K] [AdicField σ K] {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} {ε η : ℝ} {F : Filter J}

theorem test_le_count (T : Test k ι A) {g : I → ι → H} {U : I → ι → Tubes n} {M : ∀ m, 𝒮.Model Unit T (g m)}
    (G : ∀ᶠ C in atTop, ∀ D, ∀ᶠ m in 𝒱, (M m).Good () (U m) C D) (o : η ∈ Ioc 0 1) (p : 0 < ε) :
    ∃ N ∈ 𝓝 (1 : H), ∀ᶠ C in atTop, ∀ θ > 0, ∃ D, ∀ {g' : I → ι → H} {U' : I → ι → Tubes n} {x'}, (∀ l, 𝒮.Converges V (g' · l) (U' · l) (x' l)) →
      (∀ᶠ m in 𝒱, ∀ l, 𝒮.Readable (U' m l) C ∧ Sections.Covers toH mat N C D (g' m l) (U' m l) (g m l) (U m l)) →
        ∀ (Z : I → Fin T.m → K.Sub Unit) [∀ j, HasLim (K := fun _ => K) (Z · j)],
          ∀ᶠ m in 𝒱, (M m).test () η (Z m) θ ≤ 1 - (T.config x').count (fun j => V.lim (Z · j)) + ε := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨N, i, cmp⟩ := 𝒮.compare K T q
  refine ⟨N, i, G.mono fun C G θ θ0 => ?_⟩
  obtain ⟨Θ, a, l⟩ := ((cmp C).and (eventually_ge_atTop θ)).exists
  refine ⟨4 * Θ / (η - η / 2), fun {g' U' x'} h' cov Z _ => by_contra fun L => ?_⟩
  obtain ⟨M', G', e'⟩ := Sections.exists_count T h'
  obtain ⟨C', G', c, c0⟩ := (G'.and ((eventually_ge_atTop C).and (eventually_ge_atTop 0))).exists
  obtain ⟨Θ', b, l'⟩ := ((cmp C').and (eventually_ge_atTop Θ)).exists
  specialize e' 0 Z
  rw [lower_zero] at e'
  refine (lt_add_of_pos_right _ q).not_ge (le_trans (le_limTest_iff.2 fun s k => ⟨Θ', by linarith, ?_⟩) e'.ge)
  filter_upwards [Ultrafilter.eventually_not.2 L, G (4 * Θ / (η - η / 2)), G' (4 * Θ' / (η / 2 - 0)), cov] with m L G G' cov
  obtain ⟨Q, F⟩ := 𝒮.exists_model T (cov · |>.1) (g' m) (max (4 * Θ / (η - η / 2)) (4 * Θ' / (η / 2 - 0)))
  have u := (test_mono _ _ θ0 l).trans (a (by linarith [o.1]) (half_lt_self o.1) o.2 le_rfl (F.mono le_rfl (le_max_left ..)) G (cov · |>.2) (Z m))
  have v := (test_mono _ _ (θ0.trans_le l) l').trans (b (by simp) (half_pos o.1) (by linarith [o.2]) le_rfl G' (F.mono c (le_max_right ..))
    (fun l => (Shift.refl (cov l).1.anti c0).covers i) (Z m))
  unfold Sections.Model.test at u v L; linarith

variable (𝒮 𝒱 F) in
def Nears (g' : J → I → H) (U' : J → I → Tubes n) (g : I → H) (U : I → Tubes n) : Prop :=
  ∀ᶠ C in atTop, ∀ N ∈ 𝓝 1, ∀ D, ∀ᶠ i in F, ∀ᶠ m in 𝒱, 𝒮.Readable (U' i m) C ∧ Sections.Covers toH mat N C D (g' i m) (U' i m) (g m) (U m)

variable [u : Local.Unbounded 𝒱]

theorem Nears.approaches {g' U' g U x} {y : J → Family V.K A} (h : Nears 𝒮 𝒱 F g' U' g U) (a : 𝒮.Converges V g U x) (b : ∀ i, 𝒮.Converges V (g' i) (U' i) (y i))
    (c : Steady x) {w} (p : 0 < w) {m} (q : Option (Fin m) → A × ℝ) : Approaches F (fun i => (y i w).comap q) ((x w).comap q) := by
  intro Y B θ s ε δ θ0 δ0 f
  have : GaussianFoundations.Unbounded (𝒱 : Filter I) := u.1.elim fun _ t => ⟨_, tendsto_nat_floor_atTop.comp t⟩
  obtain ⟨η, small, o⟩ := ((((tendsto_finsetSum .univ fun a _ => c w p (q a).1 (q a).2).eventually_le_const (u := δ / 2) (by simpa)).filter_mono
    nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  let T : Test K Unit A := single () p (fun a => q (finSuccEquiv m a)) fun _ => ⊥
  obtain ⟨M, G, e⟩ := Sections.exists_count (g := fun m _ => g m) (U := fun m _ => U m) T fun _ => a
  obtain ⟨N, i, t⟩ := test_le_count (V := V) T G o (half_pos δ0)
  obtain ⟨C, t, h⟩ := (t.and h).exists
  choose Y' _ eY using fun a => V.exists_lim (Y a)
  obtain ⟨B, _, rfl⟩ := V.exists_lim B
  let W (i) (Z : K.Sub Unit) (a) := (finSuccEquiv m a).elim Z (Y' · i)
  have (Z : I → K.Sub Unit) [z : HasLim (K := fun _ => K) Z] (a) : HasLim (K := fun _ => K) fun i => W i (Z i) a := by
    simp only [W]; cases finSuccEquiv m a; exacts [z, by dsimp; infer_instance]
  have E (x : Unit → Family V.K A) (Z : I → K.Sub Unit) : (T.config x).count (fun a => V.lim fun i => W i (Z i) a) = ((x () w).comap q).countIn Y (V.lim Z) := by
    rw [count_single, Config.countIn, ← Config.count_comap _ (finSuccEquiv m) fun _ => .inr (Equiv.surjective ..)]
    congr 1; ext1 a; simp only [W]; cases finSuccEquiv m a; exacts [rfl, eY _]
  have k (Θ : ℕ) : ∃ Z : I → K.Sub Unit, HasLim (K := fun _ => K) Z ∧
      ∀ᶠ i in 𝒱, (M i).test () η (W i (Z i)) (Θ + 1) ≤ 1 - s + δ / 2 ∧ ε ≤ ValuedField.excMod (θ * 1) (B i) (Z i) := by
    obtain ⟨D, t⟩ := t (Θ + 1) (by positivity)
    obtain ⟨j, ⟨Z, l, r⟩, cov⟩ := (f.and_eventually (h N i D)).exists
    obtain ⟨Z, z, rfl⟩ := V.exists_lim Z
    exact ⟨Z, z, ((t (g' := fun m _ => g' j m) (U' := fun m _ => U' j m) (fun _ => b j) (cov.mono fun _ h _ => h) fun i => W i (Z i)).mono fun _ h =>
      h.trans (by grw [E, l])).and ((V.tendsto_excMod_lim (by simp) B Z θ0).eventually_const_le r)⟩
  choose Z z k using k
  choose S cS on using fun Θ => (z Θ).exists_on
  obtain ⟨j, d⟩ := exists_slow fun Θ => k Θ
  have : HasLim (K := fun _ => K) fun i => Z (j i) i := .of_on (countable_iUnion cS) fun i => On.mono (on (j i) i) (subset_iUnion ..)
  refine ⟨V.lim fun i => Z (j i) i, ?_, (ge_of_tendsto (V.tendsto_excMod_lim (by simp) B _ θ0) (d.2.mono fun _ h => (h _ le_rfl).2)).trans (ValuedField.reducedExcess_le_excess ..)⟩
  have l : limTest 𝒱 (fun m => (M m).mats () η) (fun i => W i (Z (j i) i)) ≤ 1 - s + δ / 2 := not_lt.1 fun l => by
    obtain ⟨r, l, l'⟩ := exists_between l
    obtain ⟨Θ, p, L⟩ := le_limTest_iff.1 le_rfl r l'
    obtain ⟨i, L, u, v⟩ := (L.and ((d.1.eventually_ge_atTop ⌈Θ⌉₊).and d.2)).exists
    exact l.not_ge (L.trans ((test_mono _ _ p (by linarith [Nat.ceil_le.1 u])).trans (v _ le_rfl).1))
  rw [← e, E] at l
  have : ((lower η (fun _ => x) () w).comap q).countIn Y (V.lim fun i => Z (j i) i) ≤ ((x w).comap q).countIn Y (V.lim fun i => Z (j i) i) + δ / 2 :=
    ((x w).below_sum (fun a => ((q a).1, (q a).2 - η)) q).mono small _
  linarith

variable [NeZero n] {g : I → H} {z : I → Shtuka Cl n} {g' : J → I → H} {z' : J → I → Shtuka Cl n}

variable (𝒱) in
def IsTame (z : I → Shtuka Cl n) : Prop := ∃ Y, Local.Tame Y ∧ ∀ᶠ m in 𝒱, z m ∈ Y

omit u in
theorem IsTame.exists_eq : IsTame 𝒱 z → ∃ z', Local.Tame (range z') ∧ z =ᶠ[𝒱] z' := fun ⟨Y, t, h⟩ => h.exists.elim fun i m => open Classical in
  ⟨fun j => if z j ∈ Y then z j else z i, t.mono (range_subset_iff.2 fun _ => by split <;> assumption), h.mono fun _ h => by simp [h]⟩

omit u in
theorem converges_congr {z' : I → Shtuka Cl n} (e : z =ᶠ[𝒱] z') (g b r) :
    𝒮.Converges V g (fun m => tube ((z m).translate b) r) = 𝒮.Converges V g fun m => tube ((z' m).translate b) r := funext fun _ => propext <|
  forall_congr' fun _ => exists₂_congr fun _ _ => and_congr_right' (and_congr_left' (forall_congr' fun _ => eventually_congr (e.mono fun _ e => by simp only [e])))

omit u in
theorem limit_congr {z' : I → Shtuka Cl n} (e : z =ᶠ[𝒱] z') (g b r) : 𝒮.limit V g (fun m => (z m).translate b) r = 𝒮.limit V g (fun m => (z' m).translate b) r := by
  unfold Sections.limit; rw [converges_congr e]

omit u in
theorem family_congr {z' : I → Shtuka Cl n} (e : z =ᶠ[𝒱] z') : 𝒮.family V g z = 𝒮.family V g z' := by
  funext l; simp only [Sections.family, limit_congr e]

theorem IsTame.converges (t : IsTame 𝒱 z) (g) (b : GL (Fin n) ℚ_[ℓ]) {r} (p : 0 < r) :
    𝒮.Converges V g (fun m => tube ((z m).translate b) r) (𝒮.limit V g (fun m => (z m).translate b) r) := by
  obtain ⟨z', t, e⟩ := t.exists_eq
  rw [limit_congr e, converges_congr e]; exact 𝒮.converges_limit V g (t.range_translate b) p

variable (𝒮 𝒱 F g z g' z') in
def Tends : Prop := ∀ (h : H) (b : GL (Fin n) ℚ_[ℓ]), ∀ r > 0,
  Nears 𝒮 𝒱 F (g' · · * h) (fun i m => tube ((z' i m).translate b) r) (g · * h) fun m => tube ((z m).translate b) r

theorem Tends.under [TopologicalSpace Λ] [Complete k] [IsRich k] [Complete L] {j : SitedFieldEmbedding k V.K} {j' : SitedFieldEmbedding k L} {X : Λ → Family L A} {e : Λ → ConfigurationLabel n H}
    (h : Tends 𝒮 𝒱 F g z g' z') (c : Family.Continuous j' X) (t : IsTame 𝒱 z) (t' : ∀ i, IsTame 𝒱 (z' i))
    (s : HaveSameType j' j X fun l => 𝒮.family V g z (e l)) (s' : ∀ i, HaveSameType j' j X fun l => 𝒮.family V (g' i) (z' i) (e l))
    {p : Pattern k A} {l d κ} (r : (p.map j').Regular (X l) d κ) :
    Under F ((p.map j).value (𝒮.family V g z (e l))) fun i => (p.map j).value (𝒮.family V (g' i) (z' i) (e l)) :=
  under_value (s.regular r) (fun i => (s' i).regular r) (fun _ q _ => (h (e l).1 (e l).2.1 _ (Real.exp_pos _)).approaches
    (t.converges _ _ (Real.exp_pos _)) (fun i => (t' i).converges _ _ (Real.exp_pos _))
    (steady_of_continuous_of_sameTests c s l).of_scale (mul_pos (Real.exp_pos _) (add_pos p.degree_pos q)) _) fun _ q _ _ o => .of_forall fun i => o.trans_eq <| by
      simp only [Config.countIn_top]; exact (s.symm.trans (s' i)).sameCounts l (add_pos p.degree_pos q) _ p.mark

omit u in
theorem tends_smul (t : Local.Tame (range z)) {δ} (d : ‖(mat δ).1.det‖ = 1) : Tends 𝒮 𝒱 F g z (fun _ m => toH δ * g m) fun _ m => (mat δ).1 • z m := fun h b r p => by
  have t := t.range_translate b
  filter_upwards [𝒮.readable_tame (t.range_smul (mat δ)) p, t.tube_smul (mat δ).det_ne_zero p] with C u v N i D
  refine .of_forall fun _ => .of_forall fun m => ?_
  rw [Shtuka.translate_smul]
  refine ⟨u _ ⟨m, rfl⟩, δ⁻¹, ⟨1, mem_of_mem_nhds i, by simp [mul_assoc]⟩, fun s o x k => ⟨_, by simpa [d] using v _ ⟨m, rfl⟩ s o.1 x k, by rw [map_inv, ← act_mul, Units.inv_mul, act_one]⟩⟩

omit u in
theorem tends_near [IsTopologicalGroup H] {Y : Set (Shtuka Cl n)} (t : Local.Tame Y) (h : ∀ N ∈ 𝓝 1, ∀ δ > 0, ∀ᶠ i in F, ∀ᶠ m in 𝒱,
    z m ∈ Y ∧ z' i m ∈ Y ∧ (g' i m)⁻¹ * g m ∈ N ∧ ‖(z m).entry - (z' i m).entry‖ < δ) : Tends 𝒮 𝒱 F g z g' z' := fun a b r p => by
  replace t := (Subtype.range_val.symm ▸ t : Local.Tame (range fun y : Y => y.1)).range_translate b
  filter_upwards [𝒮.readable_tame t p, t.shift p] with C u v N i D
  obtain ⟨δ, q, v⟩ := v D
  have : Tendsto (fun (x : Fin n → Fin n → Roots Cl) i j => ∑ k, b.1 k j • x i k) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp [Pi.zero_def])
  obtain ⟨δ', q, w⟩ := Metric.eventually_nhds_iff.1 (NormedAddGroup.tendsto_nhds_zero.1 this δ q)
  filter_upwards [h _ ((by fun_prop : Continuous (a⁻¹ * · * a)).tendsto' 1 1 (by simp) i) δ' q] with i h
  filter_upwards [h] with m ⟨x, y, k, d⟩
  exact ⟨u _ ⟨⟨_, y⟩, rfl⟩, 1, ⟨_, k, by simp [mul_assoc]⟩, by
    simpa using v _ ⟨⟨_, x⟩, rfl⟩ _ ⟨⟨_, y⟩, rfl⟩ (le_trans (le_of_eq (congrArg _ (by ext : 2; simp [Shtuka.entry_translate, smul_sub]))) (w ((dist_zero_right _).trans_lt d)).le)⟩

end SteinbergForms.Cover.Points
