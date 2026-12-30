import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Gluing

namespace RamanujanBound.Formal.Space

open TopologicalSpace Filter

variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) {U V W : Opens 𝔛.Z} {x y : 𝔛.Z} {n e : ℤ} {a b : ∀ U, 𝔛.O U}

structure IsFamily (n : ℤ) (b : ∀ U, 𝔛.O U) : Prop where
  mem {U : Opens 𝔛.Z} : 𝔛.IsChart U → b U ∈ 𝔛.deg U n
  res {U V : Opens 𝔛.Z} (l : V ≤ U) : 𝔛.IsChart U → 𝔛.IsChart V → 𝔛.res l (b U) - b V ∈ 𝔛.ideal V

noncomputable def value (x : 𝔛.Z) : (∀ U, 𝔛.O U) →ₐ[k] k := (𝔛.ev (𝔛.mem_chart x)).comp (Pi.evalAlgHom k _ _)

def support (b : ∀ U, 𝔛.O U) : Opens 𝔛.Z := .interior {x | 𝔛.value x b ≠ 0}

namespace IsFamily

variable {𝔛}

theorem zero : 𝔛.IsFamily n 0 := ⟨fun _ => zero_mem _, by simp⟩

theorem one : 𝔛.IsFamily 0 1 := ⟨fun _ => SetLike.one_mem_graded _, by simp⟩

theorem add (f : 𝔛.IsFamily n a) (g : 𝔛.IsFamily n b) : 𝔛.IsFamily n (a + b) :=
  ⟨fun c => add_mem (f.mem c) (g.mem c), fun l c c' => by simpa [add_sub_add_comm] using add_mem (f.res l c c') (g.res l c c')⟩

theorem smul (f : 𝔛.IsFamily n a) (s : k) : 𝔛.IsFamily n (s • a) :=
  ⟨fun c => Submodule.smul_mem _ s (f.mem c), fun l c c' => by simpa [smul_sub] using Submodule.smul_of_tower_mem _ s (f.res l c c')⟩

theorem mul (f : 𝔛.IsFamily e a) (g : 𝔛.IsFamily n b) : 𝔛.IsFamily (e + n) (a * b) :=
  ⟨fun c => Chart.mul_mem (f.mem c) (g.mem c), fun l c c' => by simpa using Ideal.mul_sub_mul_mem _ (f.res l c c') (g.res l c c')⟩

theorem pow (f : 𝔛.IsFamily e a) (m : ℕ) : 𝔛.IsFamily (m * e) (a ^ m) :=
  ⟨fun c => Chart.pow_mem (f.mem c) m, fun l c c' => by simpa using Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ m) (f.res l c c')⟩

theorem series (f : 𝔛.IsFamily n b) [Fact p.Prime] [CharP k p] [IsAlgClosed k] (c : 𝔛.IsChart U) (c' : 𝔛.IsChart V) (u : x ∈ U) (v : x ∈ V) :
    𝔛.series u (b U) - 𝔛.series v (b V) ∈ 𝔛.idealAt x := by
  obtain ⟨W, l, c₀, w⟩ := 𝔛.exists_chart (U := U ⊓ V) ⟨u, v⟩
  simpa [𝔛.map_ideal_series c₀] using
    Ideal.mem_map_of_mem (𝔛.series w) (sub_mem (f.res (l.trans inf_le_left) c c₀) (f.res (l.trans inf_le_right) c' c₀))

theorem ev (f : 𝔛.IsFamily n b) (c : 𝔛.IsChart U) (h : x ∈ U) : 𝔛.ev h (b U) = 𝔛.value x b := by
  obtain ⟨W, l, c₀, w⟩ := 𝔛.exists_chart (U := U ⊓ 𝔛.chart x) ⟨h, 𝔛.mem_chart x⟩
  simpa [sub_eq_zero, value] using
    𝔛.ev_eq_zero c₀ w (sub_mem (f.res (l.trans inf_le_left) c c₀) (f.res (l.trans inf_le_right) (𝔛.isChart_chart x) c₀))

theorem regular {n : ℕ} (f : 𝔛.IsFamily n b) : 𝔛.Regular n fun x => 𝔛.value x b :=
  fun x => ⟨_, 𝔛.mem_chart x, _, f.mem (𝔛.isChart_chart x), fun _ => f.ev (𝔛.isChart_chart x)⟩

theorem mem_support (f : 𝔛.IsFamily n b) : x ∈ 𝔛.support b ↔ 𝔛.value x b ≠ 0 := by
  have (y : 𝔛.Z) := 𝔛.mem_basic (x := y) (f.mem (𝔛.isChart_chart x))
  simp only [f.ev (𝔛.isChart_chart x)] at this
  exact ⟨interior_subset (X := 𝔛.Z) (a := x), fun ne => mem_interior.2 ⟨_, fun y h => ((this y).1 h).2, (𝔛.basic _).2, (this x).2 ⟨𝔛.mem_chart x, ne⟩⟩⟩

theorem isBasic (f : 𝔛.IsFamily n b) (c : 𝔛.IsChart U) : 𝔛.IsBasic (b U) (U ⊓ 𝔛.support b) := fun x => by simp [f.ev c, f.mem_support]

theorem isChart_inf (f : 𝔛.IsFamily n b) (c : 𝔛.IsChart U) : 𝔛.IsChart (U ⊓ 𝔛.support b) := 𝔛.isChart_of_isBasic c (f.mem c) (f.isBasic c)

theorem support_mul (f : 𝔛.IsFamily e a) (g : 𝔛.IsFamily n b) : 𝔛.support (a * b) = 𝔛.support a ⊓ 𝔛.support b :=
  SetLike.ext fun x => by simp [f.mem_support, g.mem_support, (f.mul g).mem_support]

theorem support_pow (f : 𝔛.IsFamily e a) {m : ℕ} (h : m ≠ 0) : 𝔛.support (a ^ m) = 𝔛.support a :=
  SetLike.ext fun x => by simp [f.mem_support, (f.pow m).mem_support, h]

end IsFamily

variable [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem exists_family {ι : Type*} {U : ι → Opens 𝔛.Z} (cov : ∀ x, ∃ i, x ∈ U i) {f : ∀ i, 𝔛.O (U i)} (m : ∀ i, f i ∈ 𝔛.deg _ n)
    (h : ∀ i j x (u : x ∈ U i) (v : x ∈ U j), 𝔛.series u (f i) - 𝔛.series v (f j) ∈ 𝔛.idealAt x) : ∃ b, 𝔛.IsFamily n b ∧
    ∀ V, 𝔛.IsChart V → ∀ i x (v : x ∈ V) (u : x ∈ U i), 𝔛.series v (b V) - 𝔛.series u (f i) ∈ 𝔛.idealAt x := by
  choose j u using cov
  choose! b hb e using fun V (c : 𝔛.IsChart V) => 𝔛.exists_of_isGermMod (N := 1) (F := fun x => 𝔛.series (u x) (f (j x))) c fun x _ =>
    let ⟨G, g, e⟩ := 𝔛.exists_isGerm (m (j x))
    ⟨G, g x (u x), ((U _).2.eventually_mem (u x)).mono fun y v => Chart.mem_pow_one.2 (e y v ▸ h _ _ y v (u y))⟩
  refine ⟨b, ⟨hb _, fun {U V} l c c' => Chart.mem_pow_one.1 ?_⟩, fun V c i x v w => ?_⟩
  · exact (𝔛.mem_ideal_pow c' (sub_mem (𝔛.res_mem l (hb _ c)) (hb _ c'))).2 fun x v => by simpa using sub_mem (e _ c x (l v)) (e _ c' x v)
  · simpa using add_mem (Chart.mem_pow_one.1 (e V c x v)) (h _ i x (u x) w)

theorem eventually_family {n : ℕ} {f : 𝔛.Z → k} (h : 𝔛.Regular n f) :
    ∀ᶠ j : ℕ in atTop, ∃ b, 𝔛.IsFamily (p ^ j * n : ℕ) b ∧ ∀ x, 𝔛.value x b = f x ^ p ^ j := by
  choose U u g m e using h
  obtain ⟨s, cov⟩ := 𝔛.exists_finset U u
  have (i j : s) : ∀ᶠ N : ℕ in atTop, ∀ x ∈ U i ⊓ U j, ∀ (u : x ∈ U i) (v : x ∈ U j),
      𝔛.series u (g i ^ p ^ N) - 𝔛.series v (g j ^ p ^ N) ∈ 𝔛.idealAt x := 𝔛.eventually_forall_mem fun x w => by
    obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart w
    obtain ⟨M, h⟩ := 𝔛.exists_pow_mem c (sub_mem (𝔛.res_mem (l.trans inf_le_left) (m i)) (𝔛.res_mem (l.trans inf_le_right) (m j))) (by simp [e])
    refine ⟨V, v, (eventually_ge_atTop M).mono fun N le y v _ _ => ?_⟩
    obtain ⟨F, hF⟩ := Chart.exists_frobenius_pow k p 𝔛.Series N
    simpa [𝔛.map_ideal_series c, hF] using Ideal.mem_map_of_mem (𝔛.series v) (Ideal.pow_mem_of_pow_mem _ h (le.trans (Nat.lt_pow_self hp.out.one_lt).le))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with N h
  obtain ⟨b, hb, E⟩ := 𝔛.exists_family cov (fun i => Chart.pow_mem (m i) (p ^ N)) fun i j x u v => h i j x ⟨u, v⟩ u v
  refine ⟨b, hb, fun x => (cov x).elim fun i u => ?_⟩
  simpa [e, sub_eq_zero, value] using Chart.mem_maximalIdeal.1 (𝔛.idealAt_le x (E _ (𝔛.isChart_chart x) i x (𝔛.mem_chart x) u))

theorem exists_support (h : x ∈ U) : ∃ (e : ℕ) (b : _), 0 < e ∧ 𝔛.IsFamily e b ∧ 𝔛.IsChart (𝔛.support b) ∧ x ∈ 𝔛.support b ∧ 𝔛.support b ≤ U := by
  obtain ⟨n, pos, f, r, V, l, c, v, e⟩ := 𝔛.ample h
  obtain ⟨j, b, hb, E⟩ := (𝔛.eventually_family r).exists
  obtain rfl : V = 𝔛.support b := SetLike.ext fun y => by simp [e, hb.mem_support, E, hp.out.ne_zero]
  exact ⟨_, b, Nat.mul_pos (pow_pos hp.out.pos j) pos, hb, c, v, l⟩

theorem exists_cover {P : Opens 𝔛.Z → Prop} (h : ∀ x, ∃ U, x ∈ U ∧ P U) : ∃ (e m : ℕ) (b : Fin m → ∀ U, 𝔛.O U), 0 < e ∧
    (∀ i, 𝔛.IsFamily e (b i)) ∧ (∀ i, 𝔛.IsChart (𝔛.support (b i))) ∧ (∀ i, ∃ U, P U ∧ 𝔛.support (b i) ≤ U) ∧
      ∀ x, ∃ i, x ∈ 𝔛.support (b i) := by
  choose U u h using h
  choose e b pos f c v l using fun x => 𝔛.exists_support (u x)
  obtain ⟨s, cov⟩ := 𝔛.exists_finset _ v
  let z (i) := (s.equivFin.symm i).1
  have pos : 0 < ∏ i, e (z i) := Finset.prod_pos fun _ _ => pos _
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => e (z i)) (Finset.mem_univ i)
  have E (i) := (f (z i)).support_pow (right_ne_zero_of_mul (hm i ▸ pos.ne'))
  refine ⟨_, _, fun i => b (z i) ^ m i, pos, fun i => by rw [hm i, mul_comm]; exact (f _).pow _, ?_⟩
  simp only [E]
  exact ⟨fun _ => c _, fun _ => ⟨_, h _, l _⟩, fun x => s.equivFin.symm.surjective.exists.1 (cov x)⟩

theorem eventually_extend (f : 𝔛.IsFamily e b) (c : 𝔛.IsChart (𝔛.support b)) {g : 𝔛.O (𝔛.support b)} (hg : g ∈ 𝔛.deg _ n) :
    ∀ᶠ m : ℕ in atTop, ∃ a, 𝔛.IsFamily (m * e + n) a ∧ b _ ^ m * g - a _ ∈ 𝔛.ideal _ := by
  obtain ⟨s, cov⟩ := 𝔛.exists_finset _ 𝔛.mem_chart
  have C := 𝔛.isChart_chart
  obtain ⟨m, h⟩ := (eventually_all.2 fun i : s =>
    𝔛.eventually_fraction (C i) inf_le_left (f.mem (C i)) (f.isBasic (C i)) (𝔛.res_mem inf_le_right hg) 1).exists
  choose a ha h using h
  let q (x) := Ideal.Quotient.mk (𝔛.idealAt x)
  have Q (x φ) : φ ∈ 𝔛.idealAt x ↔ q x φ = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨B, hB⟩ : ∃ B : ∀ x, _ ⧸ 𝔛.idealAt x, ∀ {U}, 𝔛.IsChart U → ∀ x (u : x ∈ U), q x (𝔛.series u (b U)) = B x :=
    ⟨_, fun c x u => Ideal.Quotient.eq.2 (f.series c (C x) u (𝔛.mem_chart x))⟩
  have A (i : s) (x) (u : x ∈ 𝔛.chart i) (v : x ∈ 𝔛.support b) : q x (𝔛.series u (a i)) = B x ^ m * q x (𝔛.series v g) := .symm <| by
    have w : x ∈ 𝔛.chart i ⊓ 𝔛.support b := ⟨u, v⟩
    simpa [Q, sub_eq_zero, hB (C _)] using 𝔛.series_mem_pow (f.isChart_inf (C i)) w (h i)
  have (i j : s) : ∀ᶠ N : ℕ in atTop, ∀ x (u : x ∈ 𝔛.chart i) (v : x ∈ 𝔛.chart j),
      𝔛.series u (b _ ^ N * a i) - 𝔛.series v (b _ ^ N * a j) ∈ 𝔛.idealAt x := by
    obtain ⟨F, hF, eF⟩ := 𝔛.exists_isGerm (sub_mem (𝔛.res_mem inf_le_left (ha i)) (𝔛.res_mem inf_le_right (ha j)))
    have hb := 𝔛.res_mem (inf_le_left (b := 𝔛.chart j)) (f.mem (C i))
    refine (𝔛.eventually_pow_mul (N := 1) (F := F) hb (fun x u => ⟨F, hF x u, by simp⟩) fun x w => ?_).mono fun N h x u v => ?_
    · obtain ⟨u, ne⟩ := (𝔛.mem_basic hb).1 w
      simp [eF x u, Q, A _ x _ (f.mem_support.2 (by simpa [f.ev (C _)] using ne))]
    · have w : x ∈ 𝔛.chart i ⊓ 𝔛.chart j := ⟨u, v⟩
      simpa [Q, hB (C _), eF x w, mul_sub] using h x w
  rw [← map_add_atTop_eq_nat m, eventually_map]
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with N h
  obtain ⟨a', ha', E⟩ := 𝔛.exists_family (n := (N + m : ℕ) * e + n) cov (fun i => Chart.mul_mem (Chart.pow_mem (f.mem (C i)) N) (ha i)) h
  refine ⟨a', ha', Chart.mem_pow_one.1 ((𝔛.mem_ideal_pow c (sub_mem (Chart.mul_mem (Chart.pow_mem (f.mem c) _) hg) (ha'.mem c))).2 fun x v => ?_)⟩
  obtain ⟨i, u⟩ := cov x
  have : q x _ = q x _ := Ideal.Quotient.eq.2 (E _ c i x v u)
  simp [Q, this, hB c, hB (C _), A i x u v, pow_add, mul_assoc]

end RamanujanBound.Formal.Space
