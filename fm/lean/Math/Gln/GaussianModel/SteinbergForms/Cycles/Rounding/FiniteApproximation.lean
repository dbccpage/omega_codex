import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.LowPartBound

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Theory Filter Topology Matrix
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {E F G H : Cx 𝔅} {K : Theory 𝔅} {Φ : System 𝔅} {m ε t u : ℝ} {n : ℕ}

def Cx.Born (F : Cx 𝔅) (t : ℝ) : Prop := ∀ i s, -t ≤ 𝔅.width (F.line i) s

theorem Cx.Born.mono (h : F.Born t) (l : t ≤ u) : F.Born u := fun i s => by linarith [h i s]

def Theory.Passes (K : Theory 𝔅) (n : ℕ) : Prop := ∀ (t : ℝ) (w : σ → ℝ), (∀ a, w a ∈ Set.Icc 0 t) →
  ∃ s : Sec 𝔅 t 1, Nil s n K ∧ ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.rank f s ≤ (K.twist 0 w).ρ f

theorem Theory.Passes.dim (h : K.Passes n) : K.Dim n := fun t w l => (h t w l).imp fun _ k => ⟨k.1, fun K _ => k.2 K _⟩

theorem Theory.Passes.tensor (h : K.Passes n) (Z) : (K.tensor Z).Passes n := fun t w l => (h t w l).imp fun _ k => ⟨k.1.tensor Z, k.2⟩

def Theory.Cells (K : Theory 𝔅) : Prop := ∀ j t F, ∀ ε > 0, ∃ p : Part F, (∀ i > j, ∀ u ≥ t, (K.tw i u).h p.X ≤ 0) ∧ (K.tw j t).ρ (toMappingCone p.b) ≤ ε ∧
  (F.Born t → p.X.Born t ∧ ∀ i, p.X.deg i = j)

theorem Theory.Cells.spanned [𝔅.Perfect] (h : K.Cells) : K.Spanned [] := fun j t F ε z => (h j t F ε z).imp fun p k => by
  refine ⟨subset_core (S := {p}) (by simp) ?_ rfl, k.2.1⟩
  rintro _ ⟨_, ⟨⟩, i, a, u, b, rfl⟩ _ rfl ε z
  exact ⟨_, rfl, 𝟙 _, by simp, (k.1 i a u b).trans z.le⟩

theorem Theory.Dim.eventually_exists_step_comp_le (d : K.Dim n) (k : ℕ) (z : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ Φ : System 𝔅, (∀ r > 0, ∀ l : ℤ, -n ≤ l → l < k → Φ.Bound (K.tw r l) θ) →
    ∀ i, ∃ j f, Φ.Step i j f ∧ ∀ {G} (g : _ ⟶ G), K.ρ g ≤ θ → (K.tw 0 k).ρ (f ≫ g) ≤ ε := by
  obtain ⟨N, C, s, o⟩ := d.exists_onto zero_le_one
  induction k generalizing ε with
  | zero => filter_upwards [Ioc_mem_nhdsGT z] with θ l Φ _ i using ⟨i, _, Φ.id i, fun g u => by simpa using u.trans l.2⟩
  | succ k h =>
    obtain ⟨δ, z, u⟩ := exists_pos_mul_lt z (N + C + 1 : ℝ)
    filter_upwards [h z, Ioc_mem_nhdsGT z] with θ h l Φ b i
    obtain ⟨j, f, x, o⟩ := o k Φ δ (fun r p q => by simpa using (b r (by omega) (k - r) (by omega) (by omega)).mono l.2) i δ z
    obtain ⟨j, f', y, h⟩ := h Φ (fun r p l q _ => b r p l q (by omega)) j
    exact ⟨j, _, Φ.comp x y, fun g e => by grw [Nat.cast_succ, Category.assoc, o, rank_le_source, h g e]; linarith⟩

theorem System.Bound.exists_full [o : Nonempty Φ.I] (h : Φ.Bound K m) (z : 0 < ε) :
    ∃ i, ∀ j f, Φ.Step i j f → ∃ k g, Φ.Step j k g ∧ K.ρ g ≤ K.ρ (f ≫ g) + ε := by
  by_contra! no
  have (r : ℕ) : Φ.Bound K (m - r * (ε / 2)) := by
    induction r with
    | zero => simpa
    | succ r h =>
      intro i δ y
      obtain ⟨j, f, s, u⟩ := no i
      obtain ⟨k, g, t, l⟩ := h j δ y
      exact ⟨k, _, Φ.comp s t, by push_cast; linarith [u k g t]⟩
  obtain ⟨r, l⟩ := exists_nat_gt ((m + 1) / (ε / 2))
  obtain ⟨_, f, -, u⟩ := this r o.some 1 one_pos
  rw [div_lt_iff₀ (half_pos z)] at l; linarith [K.nonneg f]

abbrev System.quot (Φ : System 𝔅) {i} (p : Part (Φ.obj i)) : System 𝔅 where
  I := Σ j, {f // Φ.Step i j f}
  obj x := cone (p.b ≫ x.2.1)
  Step x y h := ∃ g, Φ.Step x.1 y.1 g ∧ ∃ e : x.2.1 ≫ g = y.2.1, h = coneMap (𝟙 _) g (by simp [e])
  id _ := ⟨_, Φ.id _, by simp, by ext1; simp⟩
  comp := by rintro _ _ _ _ _ ⟨f, s, a, rfl⟩ ⟨g, t, b, rfl⟩; exact ⟨_, Φ.comp s t, by simp [← a, ← b], by ext1; blocks []⟩

theorem Part.attach_le (p : Part F) (e : Part (cone p.b)) (K : Theory 𝔅) (f : F ⟶ G) (g : G ⟶ H) {a b} (x : p.b ≫ f = a) (y : p.b ≫ f ≫ g = b) :
    K.ρ (coneMap (f := (p.attach e).b ≫ f) (g := (p.attach e).b ≫ f ≫ g) (𝟙 _) g (by simp)) ≤ (K.tw 1 0).h e.X +
      K.ρ (coneMap (f := a) (g := b) (𝟙 _) g (by simp [← x, y]) ≫ toMappingCone (e.b ≫ coneMap (𝟙 _) (f ≫ g) (by simp [y]))) := by
  subst x y
  obtain ⟨x, -, y, -, r⟩ := exists_rows (mat_maps e.b)
  let l {G} (f : F ⟶ G) : Like (cone (e.b ≫ coneMap (g := p.b ≫ f) (𝟙 _) f (by simp))) (cone ((p.attach e).b ≫ f)) :=
    { e := Equiv.sumAssoc .., line := by simp, deg := by simp, d := by rintro ((i | i) | i) ((j | j) | j) <;> blocks [r] }
  let c : cone (p.b ≫ f) ⟶ cone (p.b ≫ f ≫ g) := coneMap (𝟙 _) g (by simp)
  rw [K.like (l f) (l (f ≫ g)) (f := coneMap (𝟙 _) c (by ext1; blocks [r, c])) (by rintro ((i | i) | i) ((j | j) | j) <;> simp [l, c, one_apply])]
  refine (congrArg K.ρ (Category.id_comp _)).ge.trans ((K.ghost (exact_glue _) ..).trans (add_le_add ?_ (congrArg K.ρ (by ext1; blocks [c])).le))
  exact (K.le_target _).trans (K.ρ_shiftMap (𝟙 e.X) 1).le

theorem Theory.Cells.approximate (c : K.Cells) (d : K.Dim n) (top : ℤ) (τ : ℝ) (l T : ℕ) (z : 0 < ε) : ∃ θ > 0, ∀ (Φ : System 𝔅) [Nonempty Φ.I],
    (∀ j (k : ℕ), ∃ m, Φ.Bound (K.tw j (τ - k)) m) → (∀ j > top, ∀ k ≤ T + l * n, Φ.Bound (K.tw j (τ - k)) θ) →
      ∃ (i : _) (p : Part (Φ.obj i)), (∀ j > top - l, ∀ k ≤ T, (Φ.quot p).Bound (K.tw j (τ - k)) ε) ∧
        ((∀ i, (Φ.obj i).Born (τ - (T + l * n : ℕ))) → p.X.Born (τ - T) ∧ ∀ a, p.X.deg a ≤ top) := by
  have quot {Φ : System 𝔅} {i} (p : Part (Φ.obj i)) {K m} (h : Φ.Bound K m) : (Φ.quot p).Bound K (K.h (p.X.shift 1) + m) := fun ⟨j, f, s⟩ ε z => by
    obtain ⟨k, g, t, l⟩ := h j ε z
    refine ⟨⟨k, _, Φ.comp s t⟩, _, ⟨g, t, rfl, rfl⟩, (congrArg K.ρ (Category.id_comp _)).ge.trans ((K.ghost (exact_glue _) ..).trans ?_)⟩
    rw [add_assoc]; exact add_le_add (K.le_target _) ((K.le_of_comp (𝟙 _) (toMappingCone _) (by ext1; blocks [])).trans l)
  induction l generalizing T ε with
  | zero =>
    refine ⟨ε, z, fun Φ ⟨i⟩ _ h => ⟨i, .zero, fun j a k b => (quot _ (h j (by omega) k (by omega))).mono ?_, by simp [Cx.Born]⟩⟩
    rw [Theory.h, show 𝟙 _ = 0 by ext i; exact i.elim]; simp
  | succ l h =>
    obtain ⟨δ, ⟨y, u⟩, late⟩ := (Eventually.and (Ioc_mem_nhdsGT z) ((Set.finite_Iic T).eventually_all.2 fun k _ => (d.tw (top - l) (τ - T)).eventually_exists_step_comp_le k z)).exists
    refine (h (T + n) y).imp fun θ h => h.imp_right fun h Φ _ fin b => ?_
    rw [show T + n + l * n = T + (l + 1) * n by ring] at h
    obtain ⟨i, p, b, born⟩ := h Φ fin b
    have : Nonempty (Φ.quot p).I := ⟨i, _, Φ.id i⟩
    obtain ⟨⟨i, f, s⟩, full⟩ := (quot p (fin (top - l) T).choose_spec).exists_full (half_pos y)
    obtain ⟨e, low, span, new⟩ := c (top - l) (τ - T) (cone (p.b ≫ f)) _ (half_pos y)
    refine ⟨i, (p.map f).attach e, fun j v k w ⟨i₁, g, t⟩ κ o => ?_, fun h => ?_⟩
    · suffices ∃ i₂ h, Φ.Step i₁ i₂ h ∧ (K.tw j (τ - k)).ρ (coneMap (f := p.b ≫ f ≫ g) (g := p.b ≫ (f ≫ g) ≫ h) (𝟙 _) h (by simp) ≫
          toMappingCone (e.b ≫ coneMap (𝟙 _) (g ≫ h) (by simp))) ≤ ε + κ from
        have ⟨i₂, h, r, x⟩ := this
        ⟨⟨i₂, _, Φ.comp t r⟩, _, ⟨h, r, rfl, rfl⟩, ((p.map f).attach_le e _ g h (by simp) (by simp)).trans
          (add_le_of_nonpos_of_le (by simpa using low (j + 1) (by omega) (τ - k) (by gcongr)) x)⟩
      obtain v | rfl : top - l < j ∨ j = top - l := by omega
      · obtain ⟨⟨i₂, f', _⟩, _, ⟨h, r, E, rfl⟩, x⟩ := b j v k (by omega) ⟨_, _, Φ.comp s t⟩ κ o
        change Φ.obj i₁ ⟶ Φ.obj i₂ at h; obtain rfl : (f ≫ g) ≫ h = f' := E
        exact ⟨i₂, h, r, (le_left ..).trans (x.trans (by linarith))⟩
      obtain ⟨x, a, r, late⟩ := late (T - k) (by simp) (Φ.quot p) (fun r a m c e => by
        obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = T - q := ⟨(T - m).toNat, by omega⟩
        simpa using b (top - l + r) (by omega) q (by omega)) ⟨_, _, Φ.comp s t⟩
      obtain ⟨⟨i₂, f', _⟩, a', r', full⟩ := full x _ ((Φ.quot p).comp (i := ⟨i, f, s⟩) (j := ⟨_, _, Φ.comp s t⟩) ⟨g, t, rfl, rfl⟩ r)
      obtain ⟨h, r, E, x⟩ := (Φ.quot p).comp r r'
      change Φ.obj i₁ ⟶ Φ.obj i₂ at h; obtain rfl : (f ≫ g) ≫ h = f' := E
      refine ⟨i₂, h, r, ?_⟩
      let c : cone (p.b ≫ f) ⟶ cone (p.b ≫ f ≫ g) := coneMap (𝟙 _) g (by simp)
      have A := (K.tw (top - l) (τ - T)).ghost (exact_cokernel₂ e.b) (𝟙 _) ((c ≫ a) ≫ a')
      have X : (e.b ≫ c ≫ a) ≫ a' = e.b ≫ coneMap (𝟙 _) (g ≫ h) (by simp) := by simp only [Category.assoc, x]; congr 1; ext1; blocks [c]
      have B := (K.tw (top - l) (τ - T)).cokernel (c := toMappingCone (e.b ≫ coneMap (g := p.b ≫ (f ≫ g) ≫ h) (𝟙 _) (g ≫ h) (by simp))) ((congrArg (Exact · _) X).mpr (exact_cokernel₂ _))
      have := late (a' ≫ toMappingCone (e.b ≫ coneMap (𝟙 _) (g ≫ h) (by simp))) (by simp only [Category.assoc, Category.id_comp] at A B full; linarith)
      rw [reassoc_of% x, tw_tw, add_zero, Nat.cast_sub w, show τ - T + (T - k) = τ - k by ring] at this
      exact this.trans (by linarith)
    · obtain ⟨a, b⟩ := born h
      replace a : p.X.Born (τ - T) := a.mono (by gcongr; omega)
      obtain ⟨c, d⟩ := new (Sum.rec ((h i).mono (by gcongr; omega)) a)
      exact ⟨Sum.rec a c, Sum.rec b fun i => (d i).trans_le (by omega)⟩

theorem System.Bound.finite {S : Set (Part E)} {i : S} {p : Part ((system S).obj i)} (h : ((system S).quot p).Bound (K.tw (-1) 0) ε) :
    ((system S).Bound K m → K.h p.X ≤ m + ε) ∧ ((cones S).Bound (K.tw (-1) 0) m → (K.tw (-1) 0).h (cone (p.b ≫ i.1.b)) ≤ 2 * (m + ε)) := by
  have ker {j : S} {f} (s : f ≫ j.1.b = i.1.b) : K.h p.X ≤ K.ρ (p.b ≫ f) + ε := le_of_forall_pos_le_add fun δ z => by
    obtain ⟨_, _, ⟨g, -, e, rfl⟩, l⟩ := h ⟨j, f, s⟩ δ z
    rw [add_assoc]; exact (K.le_coneMap ..).trans (add_le_add le_rfl l)
  refine ⟨fun b => le_of_forall_pos_le_add fun δ z => ?_, fun b => le_of_forall_pos_le_add fun δ z => ?_⟩
  · obtain ⟨j, f, s, l⟩ := b i δ z
    linarith [ker s, K.le_right p.b f]
  replace z : 0 < δ / 3 := by positivity
  obtain ⟨q, f, s, l⟩ := b.kernel i z
  obtain ⟨j, _, ⟨g, e, rfl⟩, u⟩ := b i _ z
  obtain ⟨⟨k, f', r⟩, _, ⟨a, t, o, rfl⟩, v⟩ := h ⟨j, g, e.trans (by simp)⟩ _ z
  change j.1.X ⟶ k.1.X at a; obtain rfl : g ≫ a = f' := o
  grw [← rho_comp_cok_le_rho_coneMap] at u v
  have A := K.frobenius p.b f q.1.b
  have B := (K.tw (-1) 0).ghost (exact_cokernel₂ j.1.b) (𝟙 _) (toMappingCone (p.b ≫ i.1.b))
  have C := (K.tw (-1) 0).ghost (exact_cokernel₂ (p.b ≫ g ≫ a)) a (k.1.b ≫ toMappingCone (p.b ≫ i.1.b))
  dsimp only at r t v; rw [Category.id_comp] at u
  rw [reassoc_of% t, of_null (f := (p.b ≫ g ≫ a) ≫ _) _ (by simpa [reassoc_of% (Category.assoc ..).symm.trans r] using (exact_cokernel₂ (p.b ≫ i.1.b)).null)] at C
  rw [s] at A; rw [Category.id_comp, Category.id_comp] at B
  rw [h_cone]; simp only [tw_tw, neg_add_cancel, add_zero, tw_zero]; linarith [ker s, (K.tw (-1) 0).exact (exact_cokernel₂ (p.b ≫ i.1.b))]

theorem Theory.Cells.finite (c : K.Cells) (d : K.Dim n) (top : ℤ) (τ : ℝ) (l T : ℕ) (z : 0 < ε) : ∃ θ > 0, ∀ {E} (S : Set (Part E)), S.Nonempty →
    (∀ j (k : ℕ), ∃ m, (system S).Bound (K.tw j (τ - k)) m) → (∀ j > top, ∀ k ≤ T + (l + 2) * n, (system S).Bound (K.tw j (τ - k)) θ) →
      ∃ p : Part E, (∀ j ≥ top - l, ∀ k ≤ T, ∀ m, ((system S).Bound (K.tw j (τ - k)) m → (K.tw j (τ - k)).h p.X ≤ m + ε) ∧
        ((cones S).Bound (K.tw j (τ - k)) m → (K.tw j (τ - k)).h (cone p.b) ≤ 2 * (m + ε))) ∧
          ((∀ q ∈ S, q.X.Born (τ - (T + (l + 2) * n : ℕ))) → p.X.Born (τ - T) ∧ ∀ a, p.X.deg a ≤ top) :=
  (c.approximate d top τ (l + 2) T z).imp fun _ h => h.imp_right fun h _ S s a b => by
    have := s.to_subtype
    obtain ⟨i, p, h, born⟩ := h (system S) a b
    refine ⟨p.map i.1.b, fun j u k v m => ⟨(System.Bound.finite (by simpa using h (j + -1) (by omega) k v)).1, ?_⟩, fun h => born fun i => h _ i.2⟩
    simpa using (System.Bound.finite (K := K.tw (j + 1) (τ - k)) (m := m) (by simpa using h j (by omega) k v)).2

end SteinbergForms.Round
